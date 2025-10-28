/*
 *  yosys -- Yosys Open SYnthesis Suite
 *
 *  Copyright (C) 2025  Shenzhen Pango Microsystems Co., Ltd. <marketing@pangomicro.com>
 *
 *  Permission to use, copy, modify, and/or distribute this software for any
 *  purpose with or without fee is hereby granted, provided that the above
 *  copyright notice and this permission notice appear in all copies.
 *
 *  THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
 *  WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
 *  MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
 *  ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
 *  WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
 *  ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
 *  OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
 *
 */

/*
Area flow based lut-mapper.
Implement of "Heuristics for Area Minimization in LUT-Based FPGA Technology Mapping".
*/

#include "kernel/celltypes.h"
#include "kernel/consteval.h"
#include "kernel/modtools.h"
#include "kernel/sigtools.h"
#include "kernel/yosys.h"
#include "pangoCells.h"
#include <queue>
#include <ranges>
#include <string.h>
#include <filesystem>
USING_YOSYS_NAMESPACE
using namespace std;
PRIVATE_NAMESPACE_BEGIN

// -----------------------
// global variables delare here

size_t MAX_CUT_SIZE_PRE_CELL = 300;
size_t MAX_INTERATIONS = 3;
size_t LUT_SIZE = 6;
size_t MAX_BLOSSOM_SIZE = 10;
size_t BIN_NUM = 1;
size_t GEN_BIN_LIMIT = 5000;
dict<SigBit, pool<SigBit>> best_bit2cut;
size_t cur_interation = 0;
// using sigmap to get a unique name of each signal
SigMap sigmap;

// fast get reader or driver by sigbit
dict<SigBit, Cell *> bit2driver;
dict<SigBit, vector<Cell *>> bit2reader;
dict<Cell *, vector<SigBit>> cell2bits; // the first bit is output bits

dict<Cell *, int> cell2OptDepth;
dict<SigBit, int> bit2height;
dict<SigBit, int> bit2depth;
dict<SigBit, float> bit2af;
dict<SigBit, size_t> bit2fanout_est;
dict<Cell *, dict<pool<SigBit>, pool<Cell *>>> cell2cuts; // cell -> dict<cut, cone>
dict<SigBit, pool<SigBit>> bit2cut;
pool<Cell *> s_for_check; // For BWD Skipping
dict<SigBit, size_t> bit2fanout_bwd; // For BWD
vector<Cell *> gates; // TOPO sorted gates
pool<SigBit> allSigBits;
pool<Cell*> cand1Cells;
pool<Cell*> cand2Cells;
vector<pool<Cell*>> candsForEachDepth; // store Cell in same depth
vector<pair<Cell*, Cell*>> cellPairsToMerge; // collect pair to merge in each depth
int max_depth = 0;
bool using_internel_lut_type = false;
//-------------------------------
// functions declare here
bool MapperMain(Module *module);
bool MapperInit(Module *module);
// void SetPangoCellTypes(CellTypes *);
bool CheckCellWidth(Module *module);
bool GetPrimeInputOuput(Module *module, pool<SigBit> &inputs, pool<SigBit> &outputs);
bool GenerateCuts(Module *module);
bool TraverseBWD(const pool<SigBit> &);
bool TraverseFWD(const pool<SigBit> &);
bool ConeToLUTs(Module *module);
float GetEstimatedFanout(SigBit bit);
void removeRedundantInputs();
Cell* addDualLut(Module *module, const vector<SigBit> &cut1, const vector<SigBit> &cut2, const vector<SigBit> &v_merged_cut,
				const RTLIL::SigBit &sig_z5, const RTLIL::SigBit &sig_z, size_t cut1_unique_size);
void inputSizeDrivenCollectCellsToMerge();
void nodePairToDualLUTs(Module *module);
void depthDrivenCollectCellsToMerge();
pool<Cell *> GetReaders(Cell *cell, RTLIL::IdString port = RTLIL::IdString());

bool IsNOT(Cell *cell)
{
	if (cell->type != ID($not) && cell->type != ID($_NOT_))
		return false;
	return true;
}
bool IsAND(Cell *cell)
{
	if (cell->type != ID($and) && cell->type != ID($_AND_))
		return false;
	return true;
}
bool IsOR(Cell *cell)
{
	if (cell->type != ID($or) && cell->type != ID($_OR_))
		return false;
	return true;
}
bool IsXOR(Cell *cell)
{
	if (cell->type != ID($xor) && cell->type != ID($_XOR_))
		return false;
	return true;
}
bool IsMUX(Cell *cell)
{
	if (cell->type != ID($mux) && cell->type != ID($_MUX_))
		return false;
	return true;
}

int IsGTP_LUT(Cell *cell)
{
	const char *type_str = cell->type.c_str();
	if (0 == strncmp(type_str, "\\GTP_LUT", 8)) {
		if (strlen(cell->type.c_str()) == 8 + 1) {
			int size = type_str[8] - '1';
			if ((size < 0 || size > 6)) {
				return 0;
			}
			return size;
		}
	}
	return 0;
}
bool IsGTP_LUT6D(Cell *cell)
{
	if (cell->type != ID(GTP_LUT6D))
		return false;
	return true;
}
bool IsGTP(Cell *cell) { return cell->type.begins_with("\\GTP_"); }
bool IsCombinationalGate(Cell *cell) { return IsAND(cell) || IsOR(cell) || IsNOT(cell) || IsMUX(cell) || IsXOR(cell); }
bool IsCombinationalCell(Cell *cell)
{
	return IsAND(cell) || IsOR(cell) || IsNOT(cell) || IsMUX(cell) || IsXOR(cell) || IsGTP_LUT(cell) || IsGTP_LUT6D(cell);
}

// only return this first sigbit connect to cell
inline SigBit GetCellOutput(Cell *cell)
{
	log_assert(cell && cell2bits.count(cell));
	auto &bits = cell2bits[cell];
	return bits[0];
}
inline void GetCellInputsSet(Cell *cell, pool<SigBit> &inputs)
{
	log_assert(cell && inputs.empty() && cell2bits.count(cell));
	auto &bits = cell2bits[cell];
	int offset = 1;
	// not support GTP_LUT6D now
	// if(cell is dual output)
	// offset=2
	for (auto it = bits.begin() + offset; it != bits.end(); ++it) {
		inputs.insert(*it);
	}
}
void GetCellInputsVector(Cell *cell, vector<SigBit> &inputs)
{
	log_assert(cell && inputs.empty() && cell2bits.count(cell));
	auto &bits = cell2bits[cell];
	int offset = 1;
	// not support GTP_LUT6D now
	// if(cell is dual output)
	// offset=2
	for (auto it = bits.begin() + offset; it != bits.end(); ++it) {
		inputs.push_back(*it);
	}
}

pool<Cell *> GetReaders(Cell *cell, RTLIL::IdString port)
{
	pool<Cell *> ret;
	log_assert(cell && !port.empty() && cell->connections().count(port));
	SigSpec sig = cell->getPort(port);
	sig = sigmap(sig);
	for (int i = 0; i < sig.size(); i++) {
		SigBit bit = sig[i];
		vector<Cell *> readers = bit2reader[bit];
		for (size_t i = 0; i < readers.size(); i++) {
			ret.insert(readers[i]);
		}
	}
	return ret;
}

// Primie input and output not means the netlist input/output.
// It is the input of first gate which have no GTP driver,
// or the output which have not combinational gate reader.
bool GetPrimeInputOuput(Module *module, pool<SigBit> &inputs, pool<SigBit> &outputs)
{
	for (auto &cell_iter : module->cells_) {
		Cell *cell = cell_iter.second;
		if (!cell || !IsCombinationalGate(cell)) // only connsider the prime input and output connect to the combinational gate
		{
			continue;
		}
		for (auto &conn : cell->connections()) {
			IdString portname = conn.first;
			RTLIL::SigSpec sig = sigmap(conn.second);
			if (yosys_celltypes.cell_output(cell->type, portname)) {
				pool<Cell *> readers = GetReaders(cell, portname);
				for (Cell *reader : readers) {
					if (!IsCombinationalGate(reader)) {
						outputs.insert(sig[0]);
						break;
					}
				}
				if (readers.size() < 1) {
					outputs.insert(sig[0]);
				}
			} else {
				for (int i = 0; i < sig.size(); i++) {
					SigBit bit = sig[i];
					Cell *drv = bit2driver.count(bit) ? bit2driver[bit] : nullptr;
					if (!drv || !IsCombinationalGate(drv)) {
						inputs.insert(bit);
						break;
					}
				}
			}
		}
	}
	return true;
}

// return all combinational gates in module
void GetGates(Module *module, pool<Cell *> &_gates)
{
	_gates.clear();
	for (auto &cell_iter : module->cells_) {
		Cell *cell = cell_iter.second;
		if (IsCombinationalGate(cell)) {
			_gates.insert(cell);
		}
	}
}

void GetTopoSortedGates(Module *module)
{
	gates.clear();
	pool<SigBit> prime_inputs;
	pool<SigBit> prime_outputs;
	GetPrimeInputOuput(module, prime_inputs, prime_outputs);
	dict<Cell *, size_t> indegree;
	pool<Cell *> visited;
	queue<Cell *> zero_indegree_nodes;
	for (auto &it : cell2bits) {
		Cell *cell = it.first;
		log_assert(it.second.size() > 0);
		indegree[cell] = it.second.size() - 1; // the first is output bit
		if (!IsCombinationalGate(cell)) {
			continue;
		}
		vector<SigBit> inputs;
		GetCellInputsVector(cell, inputs);
		for (auto b : inputs) {
			Cell *drv = bit2driver[b];
			if (!drv || !IsCombinationalGate(drv)) {
				indegree[cell]--;
			}
		}
		if (indegree[cell] == 0) {
			zero_indegree_nodes.push(cell);
		}
	}
	// BFS
	while (!zero_indegree_nodes.empty()) {
		Cell *current = zero_indegree_nodes.front();
		zero_indegree_nodes.pop();
		if (!IsCombinationalGate(current) || visited.find(current) != visited.end()) {
			continue;
		}
		gates.push_back(current);
		visited.insert(current);
		auto rds = GetReaders(current, ID(Y)); // combination gate output pin are Y
		for (Cell *neighbor : rds) {
			if (!IsCombinationalGate(current)) {
				continue;
			}
			if (visited.count(neighbor)) {
				log_error("toposort found loop, cell %s reader %s\n", current->name.c_str(), neighbor->name.c_str());
			}
			if (--indegree[neighbor] == 0) // update indegree
			{
				zero_indegree_nodes.push(neighbor);
			}
		}
	}
}

void DebugInfo() {
	size_t totalCands = 0;
	for(int i = 0; i < max_depth; i++) {
		size_t numCands = candsForEachDepth[i].size();
		totalCands += numCands;
		log("depth %d has %ld cands\n", i, numCands);
	}
	log("total merged cands num: %ld\n", totalCands);
}

void logMaxDepth() {
	log("Max Depth: %d\n", max_depth);
}

bool MapperMain(Module *module)
{
	CheckCellWidth(module);
	GetTopoSortedGates(module);
	GenerateCuts(module);
	
	pool<SigBit> prime_inputs;
	pool<SigBit> prime_outputs;
	GetPrimeInputOuput(module, prime_inputs, prime_outputs);
	log_debug("found %ld prime input and %ld prime output\n", prime_inputs.size(), prime_outputs.size());
	// init fanout, oedges(v)
	for (auto &p : bit2reader) {
		bit2fanout_est[p.first] = p.second.size();
	}
	
	for (cur_interation = 0; cur_interation < MAX_INTERATIONS; cur_interation++) {
		bit2cut.clear();
		TraverseFWD(prime_inputs);
		TraverseBWD(prime_outputs);
		log("iteration = %ld  cut_num = %ld\n", cur_interation, bit2cut.size());
		if (best_bit2cut.size() == 0 || bit2cut.size() < best_bit2cut.size()) {
			best_bit2cut = bit2cut;
		}

		if (cur_interation == 0) {
			function<void(Cell *, int)> MarkODepth = [&](Cell *cell, int ODepth) {
				if (!cell || !IsCombinationalGate(cell)) {
					return;
				}
				if (cell2OptDepth.count(cell) && cell2OptDepth[cell] >= ODepth) {
					return;
				}
				cell2OptDepth[cell] = ODepth;
				pool<SigBit> inputs;
				GetCellInputsSet(cell, inputs);
				for (auto bit : inputs) {
					Cell *drv = bit2driver.count(bit) ? bit2driver[bit] : nullptr;
					if (!drv) {
						continue;
					}
					MarkODepth(drv, ODepth);
				}
			};
			// the first interation depth is the optimal mapping depth
			for (auto it = gates.rbegin(); it != gates.rend(); ++it) {
				Cell *cell = *it;
				SigBit bit = GetCellOutput(cell);
				Cell *drv = bit2driver.count(bit) ? bit2driver[bit] : nullptr;
				if (!drv || !prime_outputs.count(bit)) {
					continue;
				}
				MarkODepth(drv, bit2depth[bit]);
			}
		}
	}
	log_debug("Map cut to GTP_LUT\n");
	log("Best cut num: %ld\n", best_bit2cut.size());
	DebugInfo();
	removeRedundantInputs();
	depthDrivenCollectCellsToMerge();
	inputSizeDrivenCollectCellsToMerge();
	nodePairToDualLUTs(module);
	ConeToLUTs(module);
	for (auto c : module->cells_) {
		if (IsCombinationalGate(c.second)) {
			module->remove(c.second);
		}
	}
	return true;
}

// -----------------------
bool MapperInit(Module *module)
{
	log_debug("Pango init\n");
	SetPangoCellTypes(&yosys_celltypes);

	best_bit2cut.clear();
	cur_interation = 0;
	bit2driver.clear();
	bit2reader.clear();
	cell2bits.clear();

	cell2OptDepth.clear();
	bit2height.clear();
	bit2depth.clear();
	bit2af.clear();
	bit2fanout_est.clear();
	cell2cuts.clear();
	gates.clear();
	bit2cut.clear();
	cand1Cells.clear();
	cand2Cells.clear();
	max_depth = 0;
	candsForEachDepth.clear();
	cellPairsToMerge.clear();
	sigmap.set(module);
	return true;
}

// generate all cut rooted on cell output
// save it to cell2cuts
bool GenerateCuts(Cell *cell)
{
	if (!IsCombinationalGate(cell)) {
		return false;
	}
	dict<pool<SigBit>, pool<Cell *>> &cuts = cell2cuts[cell];

	pool<SigBit> default_cut;
	GetCellInputsSet(cell, default_cut);
	pool<Cell *> cone;
	cone.insert(cell);
	cuts[default_cut] = cone;

	vector<pool<SigBit>> tmp_cuts;
	tmp_cuts.push_back(default_cut);
	for (size_t i = 0; i < MAX_CUT_SIZE_PRE_CELL && i < tmp_cuts.size(); ++i) {
		pool<SigBit> cut = tmp_cuts[i];
		if (cut.size() > LUT_SIZE) {
			continue;
		}
		for (SigBit &cur_bit : cut) {
			pool<SigBit> ncut = cut;
			Cell *drv = bit2driver.count(cur_bit) ? bit2driver[cur_bit] : nullptr;
			if (!drv || !IsCombinationalGate(drv)) {
				continue;
			}
			ncut.erase(cur_bit);
			pool<SigBit> tinputs;
			GetCellInputsSet(drv, tinputs);
			ncut.insert(tinputs.begin(), tinputs.end());

			if (ncut.size() > LUT_SIZE) {
				continue;
			}
			if (cuts.count(ncut)) {
				continue;
			}
			cuts.insert(ncut);
			tmp_cuts.push_back(ncut);
			pool<Cell *> ncone = cuts[cut];
			ncone.insert(drv);
			cuts[ncut] = ncone;
		}
	}
	// log("cell %s has %ld cuts\n", cell->name.c_str(), cuts.size());
	// log("cell %s has %ld cuts DO cands \n", cell->name.c_str(), cuts_DOcands.size());
	return true;
}

bool GenerateCuts(Module *module)
{
	pool<Cell *> cells;
	GetGates(module, cells); // generate cuts for all combinational gates
	for (Cell *cell : cells) {
		GenerateCuts(cell);
	}
	return true;
}

bool GetBestCut(Cell *cell, pool<SigBit> &cut_selected)
{
	cut_selected.clear();
	// depth-oriented cut selection
	const dict<pool<SigBit>, pool<Cell *>> &cuts = cell2cuts[cell];
	if (cuts.size() == 1) {
		cut_selected = cuts.begin()->first;
		return cut_selected.size() > 0;
	}
	int selected_depth = 1e9;
	float selected_af = 1e9;
	log_assert(cuts.size() > 0);

	float min_af = 1e9;
	pool<SigBit> min_af_cut;
	for (auto cutpair : cuts) {
		pool<SigBit> cur_cut = cutpair.first;
		int cur_depth = -1e9;
		float cur_af = 0;
		for (auto &bit : cur_cut) {
			cur_depth = max(bit2depth[bit], cur_depth);
			cur_af += bit2af[bit];
		}

		if (cur_af < min_af) {
			min_af = cur_af;
			min_af_cut = cur_cut;
		}

		if (0 == cur_interation) {
			if (cur_depth == selected_depth && cur_af < selected_af) {
				cut_selected = cur_cut;
				selected_depth = cur_depth;
				selected_af = cur_af;
			} else if (cur_depth < selected_depth) {
				cut_selected = cur_cut;
				selected_depth = cur_depth;
				selected_af = cur_af;
			}
		} else {
			SigBit outbit = GetCellOutput(cell);
			if (cur_depth > cell2OptDepth[cell] - bit2height[outbit]) {
				continue;
			}
			if (cur_af < selected_af) {
				cut_selected = cur_cut;
				selected_depth = cur_depth;
				selected_af = cur_af;
			}
		}
	}
	if (cut_selected.size() == 0) {
		// choose noting
		// log_warning("cell %s not selected any cut at interation %ld\n", cell->name.c_str(), cur_interation);
		cut_selected = min_af_cut;
	}
	return cut_selected.size() > 0;
}

float GetEstimatedFanout(SigBit bit)
{
	float alpha = 2.5;
	size_t fanout_est = bit2fanout_est[bit];
	size_t fanout = bit2reader[bit].size();
	float est = (fanout_est + alpha * fanout) / (1 + alpha);
	return est;
}

bool UpdateCutDepthAf(const pool<SigBit> &cut_selected, SigBit outbit)
{
	int depth = 0;
	float af = 1.0f;
	for (auto &bit : cut_selected) {
		af += bit2af[bit];
		depth = max(depth, bit2depth[bit]);
	}

	float fanout_est = GetEstimatedFanout(outbit);
	bit2depth[outbit] = depth + 1;
	bit2af[outbit] = af / fanout_est;
	if (max_depth < depth + 1) {
		max_depth = depth + 1;
	}
	return true;
}

bool TraverseFWD(const pool<SigBit> &prime_inputs)
{
	for (SigBit pi : prime_inputs) {
		bit2depth[pi] = 0;
		bit2af[pi] = 0.0;
	}

	for (size_t i = 0; i < gates.size(); i++) {
		pool<SigBit> cut_selected;
		if (!GetBestCut(gates[i], cut_selected)) {
			log_error(" not selected cut %s\n", gates[i]->name.c_str());
		}
		SigBit outbit = GetCellOutput(gates[i]);
		bit2cut[outbit] = cut_selected;
		UpdateCutDepthAf(cut_selected, outbit);
	}
	logMaxDepth();
	return true;
}

bool TraverseBWD(const pool<SigBit> &prime_outputs)
{
	dict<SigBit, pool<SigBit>> map_result;
	bit2fanout_bwd.clear();
	s_for_check.clear();
	candsForEachDepth.clear();
	candsForEachDepth.resize(max_depth);
	for (SigBit po : prime_outputs) {
		bit2height[po] = 0;
		if (bit2driver.count(po)) {
			Cell *drv_cell = bit2driver[po];
			if (IsCombinationalGate(drv_cell)) {
				if (s_for_check.count(drv_cell) == 0 && cur_interation == 2) {
					if(bit2cut[po].size() < LUT_SIZE) {
						candsForEachDepth[bit2depth[po]-1].insert(drv_cell);
					}
				}
				s_for_check.insert(drv_cell);
			}
		}
		bit2fanout_bwd[po] = 0;
	}

	for (auto it = gates.rbegin(); it != gates.rend(); ++it) {
		Cell *cell = *it;
		log_assert(IsCombinationalGate(cell));
		SigBit outbit = GetCellOutput(cell);
		if (!s_for_check.count(cell)) {
			continue;
		}
		int cone_h = bit2height[outbit];
		pool<SigBit> cut_selected = bit2cut[outbit];
		if (!map_result.count(outbit)) {
			map_result[outbit] = cut_selected;
		} else {
			log_error("found cycle at %s\n", log_signal(outbit));
			continue;
		}
		pool<Cell *> cone = cell2cuts[cell][cut_selected];
		for (Cell *cell : cone) {
			SigBit tmpbit = GetCellOutput(cell);
			bit2height[tmpbit] = max(bit2height[tmpbit], cone_h);
		}
		for (auto &bit : cut_selected) {
			bit2fanout_bwd[bit]++;
			bit2height[bit] = max(bit2height[bit], cone_h + 1);
			if (bit2driver.count(bit)) {
				Cell *drv_cell = bit2driver[bit];
				if (IsCombinationalGate(drv_cell)) {
					if (s_for_check.count(drv_cell) == 0 && cur_interation == 2) {
						if(bit2cut[bit].size() < LUT_SIZE) {
							candsForEachDepth[bit2depth[bit]-1].insert(drv_cell);
						}	
					}
					s_for_check.insert(drv_cell);
				}
			}
		}
	}
	// log("bit2est num before update: %ld\n", bit2fanout_est.size());
	for (auto &pp : bit2fanout_est) {
		SigBit bit = pp.first;
		// size_t fo = pp.second;
		if (bit2fanout_bwd.count(bit)) {
			bit2fanout_est[bit] = bit2fanout_bwd[bit];
		} else {
			bit2fanout_est[bit] = 0; // this bit is not in any cut, maybe is a internal bit
		}
		for (auto reader : bit2reader[bit]) {
			bit2fanout_est[bit] += IsGTP(reader);
		}
	}
	// only save the cut selected(select outBit) in this traversal
	bit2cut.clear();
	for (auto &p : map_result) {
		bit2cut[p.first] = p.second;
	}
	return true;
}

void removeRedundantInputs() {
	// for each cut, remove redundant inputs
	//
	RTLIL::Const(cut_init_bools);
	for(auto& pair : best_bit2cut) {
		// SigBit outBit = pair.first;
		pool<SigBit>& cut = pair.second;
		vector<SigBit> depend_inputs;
		// get Init
		
		// get depend inputs
		for(SigBit inBit : cut) {}1
		
	}
	
}

void depthDrivenCollectCellsToMerge() {
	cellPairsToMerge.clear();
	// only consider cells in same depth
	log("==== Now start to collect same depth cands ==== \n");
	for (int depth = 0; depth < max_depth; depth++) {
		pool<Cell*> &cellsAtDepth = candsForEachDepth[depth];
		size_t numCands = cellsAtDepth.size();
		if(numCands < 2) {
			continue;
		}
		vector<Cell*> cellVec(cellsAtDepth.begin(), cellsAtDepth.end());
		pool<Cell*> merged; // record merged cells
		// if(numCands <= MAX_BLOSSOM_SIZE) {
		// 	for(size_t i = 0; i < numCands; i++) {
		// 		for(size_t j = i + 1; j < numCands; j++) {
		// 			Cell* cellA = cellVec[i];
		// 			Cell* cellB = cellVec[j];
		// 			if(merged.count(cellA) || merged.count(cellB)) {
		// 				continue;
		// 			}
		// 			pool<SigBit> cutA = best_bit2cut[GetCellOutput(cellA)];
		// 			pool<SigBit> cutB = best_bit2cut[GetCellOutput(cellB)];
		// 			pool<SigBit> mergedCut = cutA;
		// 			for(SigBit bit : cutB) {
		// 				mergedCut.insert(bit);
		// 			}
		// 			if(mergedCut.size() == cutA.size() + cutB.size()) {
		// 				// no shared inputs, skip
		// 				continue;
		// 			}
		// 			if(mergedCut.size() < LUT_SIZE) {
		// 				// TODO: perform blossom algorithm here
		// 				// for now, just greedy merge
		// 				cellPairsToMerge.push_back(make_pair(cellA, cellB));
		// 				merged.insert(cellA);
		// 				merged.insert(cellB);
		// 				cellsAtDepth.erase(cellA);
		// 				cellsAtDepth.erase(cellB);
		// 			}
		// 		}
		// 	}
		// } else
		// need to prune
		{
			// sort(cellVec.begin(), cellVec.end(), [](Cell* a, Cell* b){
			// 	return bit2af[GetCellOutput(a)] > bit2af[GetCellOutput(b)];
			// });
			// 分桶遍历
			if(cellVec.size() <= GEN_BIN_LIMIT) {
				BIN_NUM = 1;
			}
			else {
				BIN_NUM = min(size_t(10), cellVec.size() / GEN_BIN_LIMIT);
			}
			vector<vector<Cell*>> bins(BIN_NUM);
			for(size_t i = 0; i < numCands; i++) {
				size_t binIdx = (i * BIN_NUM) / numCands;
				if(binIdx >= BIN_NUM) {
					binIdx = BIN_NUM - 1;
				}
				bins[binIdx].push_back(cellVec[i]);
			}
			// greedy merge in each bin
			for(size_t b = 0; b < BIN_NUM; b++) {
				auto &binCells = bins[b];
				size_t binSize = binCells.size();
				for(size_t i = 0; i < binSize; i++) {
					for(size_t j = i + 1; j < binSize; j++) {
						Cell* cellA = binCells[i];
						Cell* cellB = binCells[j];
						if(merged.count(cellA) || merged.count(cellB)) {
							continue;
						}
						pool<SigBit> cutA = best_bit2cut[GetCellOutput(cellA)];
						pool<SigBit> cutB = best_bit2cut[GetCellOutput(cellB)];
						pool<SigBit> mergedCut = cutA;
						for(SigBit bit : cutB) {
							mergedCut.insert(bit);
						}
						if(mergedCut.size() >= cutA.size() + cutB.size()) {
							// no shared inputs, skip
							continue;
						}
						if(mergedCut.size() < LUT_SIZE) {
							cellPairsToMerge.push_back(make_pair(cellA, cellB));
							merged.insert(cellA);
							merged.insert(cellB);
							cellsAtDepth.erase(cellA);
							cellsAtDepth.erase(cellB);
							break;
						}
					}
				}
			}
		}
	}
	log("total cell pairs to merge: %ld\n", cellPairsToMerge.size());
	log("==== After remove Merged Cands in Same depth ==== \n");
	DebugInfo();
}

// evaluate SigBit out is true or false base on inputs(bit_map)
State StateEval(dict<SigBit, State> &bit_map, SigBit out)
{
	if (bit_map.count(out)) {
		return bit_map[out];
	}
	Cell *cell = bit2driver[out];
	if (!cell) {
		return State::Sx;
	}

	vector<SigBit> bits = cell2bits[cell];
	if (IsAND(cell)) {
		SigBit tout = bits[0];
		for (size_t i = 1; i < bits.size(); i++) {
			State tmp = StateEval(bit_map, bits[i]);
			if (tmp == State::S0) {
				bit_map[tout] = State::S0;
				return State::S0;
			} else if (tmp == State::S1) {
				continue;
			} else {
				// log_error("Cannot evaluate %s \n", log_signal(tout));
				bit_map[tout] = State::Sx;
				return State::Sx;
			}
		}
		return State::S1;
	} else if (IsOR(cell)) {
		SigBit tout = bits[0];
		for (size_t i = 1; i < bits.size(); i++) {
			State tmp = StateEval(bit_map, bits[i]);
			if (tmp == State::S1) {
				bit_map[tout] = State::S1;
				return State::S1;
			} else if (tmp == State::S0) {
				continue;
			} else {
				// log_error("Cannot evaluate %s \n", log_signal(tout));
				bit_map[tout] = State::Sx;
				return State::Sx;
			}
		}
		return State::S0;
	} else if (IsNOT(cell)) {
		SigBit tout = bits[0];
		State tmp = StateEval(bit_map, bits[1]);
		if (tmp == State::S0) {
			bit_map[tout] = State::S1;
			return State::S1;
		} else if (tmp == State::S1) {
			bit_map[tout] = State::S0;
			return State::S0;
		} else {
			// log_error("Cannot evaluate %s \n", log_signal(tout));
			return State::Sx;
		}
	} else if (IsMUX(cell)) {
		SigBit tout = bits[0];
		SigSpec sig = cell->getPort(ID(S));
		sig = sigmap(sig);
		log_assert(sig.size());
		SigBit sel_bit = sig[0];
		sig = cell->getPort(ID(A));
		sig = sigmap(sig);
		log_assert(sig.size());
		SigBit i0_bit = sig[0];
		sig = cell->getPort(ID(B));
		sig = sigmap(sig);
		log_assert(sig.size());
		SigBit i1_bit = sig[0];
		State sel_state = StateEval(bit_map, sel_bit);
		if (sel_state == State::S0) {
			State tmp = StateEval(bit_map, i0_bit);
			bit_map[tout] = tmp;
			return tmp;
		} else if (sel_state == State::S1) {
			State tmp = StateEval(bit_map, i1_bit);
			bit_map[tout] = tmp;
			return tmp;
		} else {
			// log_error("Cannot evaluate %s \n", log_signal(tout));
			return State::Sx;
		}
	} else if (IsXOR(cell)) {
		SigBit tout = bits[0];
		State tmp0 = StateEval(bit_map, bits[1]);
		State tmp1 = StateEval(bit_map, bits[2]);
		if (tmp0 == State::Sx || tmp1 == State::Sx) {
			log_error("Cannot evaluate %s \n", log_signal(tout));
			bit_map[tout] = State::Sx;
			return State::Sx;
		} else if (tmp0 == tmp1) {
			bit_map[tout] = State::S0;
			return State::S0;
		} else {
			bit_map[tout] = State::S1;
			return State::S1;
		}
	} else {
		// log_error("unhandled cell %s \n", cell->type.c_str());
		return State::Sx;
	}
	return State::Sx;
}

vector<bool> GetCutInit(const vector<SigBit> &cut, SigBit out)
{
	log_assert(cut.size() <= LUT_SIZE && cut.size() >= 1);
	size_t bits_num = size_t(1 << cut.size());
	vector<bool> cut_init(bits_num, false);
	for (size_t i = 0; i < bits_num; i++) {
		dict<SigBit, State> bit_map;
		for (size_t n = 0; n < cut.size(); n++)
			bit_map[cut[n]] = ((i >> n) & 1) ? State::S1 : State::S0;

		State value = StateEval(bit_map, out);
		if (value == State::Sx) {
			log_error("Cannot evaluate %s \n", log_signal(out));
		}
		cut_init[i] = value == State::S1;
	}
	return cut_init;
}

RTLIL::Cell *addLut(Module *module, const pool<SigBit> &cut, const RTLIL::SigBit &sig_z)
{
	// log_assert(cut.size() <= LUT_SIZE);
	if(cut.size() < 1) {
		return nullptr;
		// log_error("Cannot add LUT for output %s with cut size %ld\n", log_signal(sig_z), cut.size());
	}
	vector<SigBit> vcut;
	for (auto bit : cut) {
		vcut.push_back(bit);
	}
	vector<bool> cut_init_bools = GetCutInit(vcut, sig_z);
	Cell *drv = bit2driver[sig_z];
	log_assert(drv);
	IdString name = drv->name;
	string new_name = string(name.c_str()) + "_lut";
	Cell *cell = nullptr;
	if (using_internel_lut_type) {
		// instantiate $lut, need call techmap pass
		cell = module->addCell(IdString(new_name), ID($lut));
		cell->parameters[ID::WIDTH] = RTLIL::Const(vcut.size());
		cell->parameters[ID::LUT] = RTLIL::Const(cut_init_bools);

		cell->setPort(ID(A), vcut);
		cell->setPort(ID(Y), sig_z);
		cell->set_src_attribute(drv->get_src_attribute());
	} else {
		IdString types[] = {ID(GTP_LUT1), ID(GTP_LUT2), ID(GTP_LUT3), ID(GTP_LUT4), ID(GTP_LUT5), ID(GTP_LUT6)};
		cell = module->addCell(RTLIL::IdString(new_name), types[vcut.size() - 1]);
		cell->parameters[ID::INIT] = RTLIL::Const(cut_init_bools);
		for (size_t i = 0; i < vcut.size(); ++i) {
			string pin_name = "\\I" + to_string(i);
			cell->setPort(RTLIL::IdString(pin_name), vcut[i]);
		}
		cell->setPort(ID(Z), sig_z);
		cell->set_src_attribute(drv->get_src_attribute());
	}
	return cell;
}
// map selected cut in bit2cut to GTP_LUT
bool ConeToLUTs(Module *module)
{
	static size_t vf_count = 0;
	for (auto &p : best_bit2cut) {
		vf_count++;
		SigBit out = p.first;
		pool<SigBit> cut = p.second;
		addLut(module, cut, out);
		// log_assert(lut);
	}
	return true;
}

vector<bool> GetDualCutInit(const vector<SigBit> &v_cut1,
                            const vector<SigBit> &v_cut2,
                            SigBit out1, SigBit out2,
						    size_t cut1_unique_size) 
{

    vector<bool> cut_init(64, false);
    for (size_t i = 0; i < 64; i++) {
		if (i < 32) {
			dict<SigBit, State> bit_map1;
			for (size_t n = 0; n < v_cut1.size(); n++) {
				bit_map1[v_cut1[n]] = ((i >> n) & 1) ? State::S1 : State::S0;
			}
			State val = StateEval(bit_map1, out1); // Z5 的逻辑
			if (val == State::Sx) {
				// log_error("Cannot evaluate one of the LUT outputs");
				vector<bool> fail(1, false);
				return fail;
			}
			cut_init[i] = val == State::S1;
		}
		else{
			dict<SigBit, State> bit_map2;
			for (size_t n = 0; n < v_cut2.size(); n++) {
				// keyPoint: 根据unique1.size = offet算出cut2对应的真值输入!
				bit_map2[v_cut2[n]] = ((i >> (n+cut1_unique_size)) & 1) ? State::S1 : State::S0;
			}
			State val = StateEval(bit_map2, out2); // Z 的逻辑
			if (val == State::Sx) {
				// log_error("Cannot evaluate one of the LUT outputs");
				vector<bool> fail(1, false);
				return fail;
			}
			cut_init[i] = val == State::S1;
		}
    }

    return cut_init;
}

void logCutInfo(const vector<SigBit> &cut1, const vector<SigBit> &cut2, const vector<SigBit> &v_merged_cut,
				const RTLIL::SigBit &sig_z5, const RTLIL::SigBit &sig_z, size_t cut1_unique_size) {
	log("Cut1 Size: %ld, Cut2 Size: %ld, Merged Cut Size: %ld, Cut1_unique_size: %ld\n", cut1.size(), cut2.size(), v_merged_cut.size(), cut1_unique_size);
	
	if(bit2driver.count(sig_z5) == 0) {
		log("No driver for Z5!\n");
		return;
	}
	else {
		Cell* drv1 = bit2driver[sig_z5];
		log("Cut1 Driver Cell: ");
		log_cell(drv1);
	}
	log("\n");
	// log cone nodes
	pool<Cell*> cone1 = cell2cuts[bit2driver[sig_z5]][best_bit2cut[sig_z5]];
	log("Cone Cells for Z5(Cut1): \n");
	for(auto c : cone1) {
		log_cell(c);
	}
	log(" ========================= \n");

	// log Cell type
	if(bit2driver.count(sig_z) == 0) {
		log("No driver for Z!\n");
		return;
	}
	else {
		Cell* drv2 = bit2driver[sig_z];
		log("Cut2 Driver Cell: ");
		log_cell(drv2);
	}
	// log cone nodes
	pool<Cell*> cone2 = cell2cuts[bit2driver[sig_z]][best_bit2cut[sig_z]];
	log("Cone Cells for Z(Cut2): \n");
	for(auto c : cone2) {
		log_cell(c);
	}
	log("\n");
	set<SigBit> s1(cut1.begin(), cut1.end());
	set<SigBit> s2(cut2.begin(), cut2.end());
	vector<SigBit> common;
	for (auto &b : s1)
		if (s2.count(b)) common.push_back(b);

	log("Common Inputs (%ld): ", common.size());
	for (auto b : common)
		log("%s ", log_signal(b));
	log("\n");

}

Cell* addDualLut(Module *module, const vector<SigBit> &cut1, const vector<SigBit> &cut2, const vector<SigBit> &v_merged_cut,
				const RTLIL::SigBit &sig_z5, const RTLIL::SigBit &sig_z, size_t cut1_unique_size) {

	vector<bool> cut_init_bools = GetDualCutInit(cut1, cut2, sig_z5, sig_z, cut1_unique_size);
	if(cut_init_bools.size() == 1 && cut_init_bools[0] == false) {
		// log_error("Failed to evaluate dual LUT init\n");
		return nullptr;
	}
	Cell *drv = bit2driver[sig_z5];
	log_assert(drv);
	IdString name = drv->name;
	string new_name = string(name.c_str()) + "_lut";
	// if(name == "\\cell_893160") {
	// 	// log("Cut1 Size: %ld, Cut2 Size: %ld, Merged Cut Size: %ld, Cut1_unique_size: %ld\n", cut1.size(), cut2.size(), v_merged_cut.size(), cut1_unique_size);
	// 	log("Cut1 Inputs: ");
	// 	for(auto b : cut1) {
	// 		log("%s ", log_signal(b));
	// 	}
	// 	log("\n");
	// 	log("Cut2 Inputs: ");
	// 	for(auto b : cut2) {
	// 		log("%s ", log_signal(b));
	// 	}
	// 	log("\n");
	// 	log("Merged Cut Inputs: ");
	// 	for(auto b : v_merged_cut) {
	// 		log("%s ", log_signal(b));
	// 	}
	// 	log("\n");
	// 	log("Output Z5: %s, Output Z: %s\n", log_signal(sig_z5), log_signal(sig_z));
	// 	log("INIT: \n");
	// 	for(size_t i = 0; i < cut_init_bools.size(); i++) {
	// 		log("%d ", cut_init_bools[i] ? 1 : 0);
	// 	}
	// 	log("========== Detailed INFO ============");
	// 	logCutInfo(cut1, cut2, v_merged_cut, sig_z5, sig_z, cut1_unique_size);

	// }
	// if(name == "\\cell_758939") {
	// 	// log("Cut1 Size: %ld, Cut2 Size: %ld, Merged Cut Size: %ld, Cut1_unique_size: %ld\n", cut1.size(), cut2.size(), v_merged_cut.size(), cut1_unique_size);
	// 	logCutInfo(cut1, cut2, v_merged_cut, sig_z5, sig_z, cut1_unique_size);
	// }
	// if(name == "\\cell_673893") {
	// 	// log("Cut1 Size: %ld, Cut2 Size: %ld, Merged Cut Size: %ld, Cut1_unique_size: %ld\n", cut1.size(), cut2.size(), v_merged_cut.size(), cut1_unique_size);
	// 	logCutInfo(cut1, cut2, v_merged_cut, sig_z5, sig_z, cut1_unique_size);
	// }
	// if(name == "\\cell_657295") {
	// 	// log("Cut1 Size: %ld, Cut2 Size: %ld, Merged Cut Size: %ld, Cut1_unique_size: %ld\n", cut1.size(), cut2.size(), v_merged_cut.size(), cut1_unique_size);
	// 	logCutInfo(cut1, cut2, v_merged_cut, sig_z5, sig_z, cut1_unique_size);
	// }
	Cell *cell = nullptr;
	if (using_internel_lut_type) {
		// TODO: instantiate $lut, need call techmap pass
	} else {
		IdString type = ID(GTP_LUT6D);
		cell = module->addCell(RTLIL::IdString(new_name), type);
		cell->parameters[ID::INIT] = RTLIL::Const(cut_init_bools);
		for (size_t i = 0; i < LUT_SIZE; ++i) {
			string pin_name = "\\I" + to_string(i);
			if(i > v_merged_cut.size() -1) {
				RTLIL::SigBit one_bit(RTLIL::State::S1);
				cell->setPort(RTLIL::IdString(pin_name), one_bit);
			}
			else{
				cell->setPort(RTLIL::IdString(pin_name), v_merged_cut[i]);
			}
			
		}
		cell->setPort(ID(Z5), sig_z5);
		cell->setPort(ID(Z), sig_z);
		// cell->set_src_attribute(drv->get_src_attribute());
	}
	
	return cell;
}

void inputSizeDrivenCollectCellsToMerge() {
	vector<pool<Cell*>> candCellsForEachInputSize(LUT_SIZE); // safe upper bound
	int totalCands = 0;
	for (int depth = 0; depth < max_depth; depth++) {
		pool<Cell*> &cellsAtDepth = candsForEachDepth[depth];
		for (Cell* cell : cellsAtDepth) {
			SigBit outbit = GetCellOutput(cell);
			pool<SigBit> cut = best_bit2cut[outbit];
			size_t cut_size = cut.size();
			if (cut_size == 0 || cut_size > LUT_SIZE)
				continue;
			candCellsForEachInputSize[cut_size - 1].insert(cell);
			totalCands++;
		}
	}

	log("==== Now start to collect input size driven cands ==== \n");
	int cnt = 0;
	vector<Cell*> cellVec(totalCands, nullptr);
	for(pool<Cell*>& cut_set : candCellsForEachInputSize) {
		for(Cell* cell : cut_set) {
			cellVec[cnt++] = cell;
		}
	}
	std::reverse(cellVec.begin(), cellVec.end());
	cnt = 0;
	if(cellVec.size() > 2) {
		size_t numCands = cellVec.size();
		pool<Cell*> merged; // record merged cells
		if(numCands > GEN_BIN_LIMIT) {
			BIN_NUM = min(size_t(10), numCands / GEN_BIN_LIMIT);
		}
		else {
			BIN_NUM = 1;
		}
		vector<vector<Cell*>> bins(BIN_NUM);
		for (size_t i = 0; i < numCands; i++) {
			size_t binIdx = (i * BIN_NUM) / numCands;
			if (binIdx >= BIN_NUM) {
				binIdx = BIN_NUM - 1;
			}
			bins[binIdx].push_back(cellVec[i]);
		}
		// greedy merge in each bin
		for(size_t b = 0; b < BIN_NUM; b++) {
			auto &binCells = bins[b];
			size_t binSize = binCells.size();
			for(size_t i = 0; i < binSize; i++) {
				for(size_t j = i + 1; j < binSize; j++) {
					Cell* cellA = binCells[i];
					Cell* cellB = binCells[j];
					if(merged.count(cellA) || merged.count(cellB)) {
						continue;
					}
					SigBit outA = GetCellOutput(cellA);
					SigBit outB = GetCellOutput(cellB);
					pool<SigBit> cutA = best_bit2cut[outA];
					pool<SigBit> cutB = best_bit2cut[outB];
					pool<SigBit> mergedCut = cutA;
					for(SigBit bit : cutB) {
						mergedCut.insert(bit);
					}
					if(mergedCut.size() == cutA.size() + cutB.size()) {
						// no shared inputs, skip
						continue;
					}
					if(mergedCut.size() < LUT_SIZE) {
						cellPairsToMerge.push_back(make_pair(cellA, cellB));
						merged.insert(cellA);
						merged.insert(cellB);
						int depthA = bit2depth[outA];
						int depthB = bit2depth[outB];
						candsForEachDepth[depthA].erase(cellA);
						candsForEachDepth[depthB].erase(cellB);
						cnt++;
						break;
					}
				}
			}
		}
	}
	log("!!! total cell pairs to merge(input size driven): %d\n", cnt);
	DebugInfo();
}

void nodePairToDualLUTs(Module *module) {
	for(auto& pair : cellPairsToMerge) {
		Cell* targetCell = pair.first;
		Cell* otherCell = pair.second;
		SigBit outbit1 = GetCellOutput(targetCell);
		SigBit outbit2 = GetCellOutput(otherCell);
		pool<SigBit> cut1 = best_bit2cut[outbit1];
		pool<SigBit> cut2 = best_bit2cut[outbit2];
		pool<SigBit> sharedInputs;
        pool<SigBit> cand1UniqueInputs;
        for (SigBit b : cut1) {
            if (cut2.count(b)) {
                sharedInputs.insert(b);
            } else {
                cand1UniqueInputs.insert(b);
            }
        }
        pool<SigBit> cand2UniqueInputs;
        for (SigBit b : cut2) {
            if (!sharedInputs.count(b)) {
                cand2UniqueInputs.insert(b);
            }
        }
		if(sharedInputs.size() == 0 || cand2UniqueInputs.size() == 0) {
			continue;
		}

        vector<SigBit> merged_cut;
		vector<SigBit> v_cut1;
		vector<SigBit> v_cut2;
        for (SigBit bn : cand1UniqueInputs) {
            merged_cut.push_back(bn);
			v_cut1.push_back(bn);
        }
        for (SigBit bn : sharedInputs) {
            merged_cut.push_back(bn);
			v_cut1.push_back(bn);
			v_cut2.push_back(bn);
        }
        for (SigBit bn : cand2UniqueInputs) {
            merged_cut.push_back(bn);
			v_cut2.push_back(bn);
        }
		// I_dual = LUT_SIZE -1
        if (merged_cut.size() < LUT_SIZE) {
            Cell* mergedCell = addDualLut(module, v_cut1, v_cut2, merged_cut, outbit1, outbit2, cand1UniqueInputs.size());
            if(mergedCell == nullptr) {
				// log_error("Failed to add dual LUT cell\n");
				continue;
			}
			best_bit2cut.erase(outbit1);
            best_bit2cut.erase(outbit2);
        }
	}
}

bool CheckCellWidth(Module *module)
{
	log_debug("check cell width in module\n");
	for (Cell *cell : module->cells()) {
		if (IsMUX(cell)) {

		} else if (IsAND(cell) || IsOR(cell) || IsXOR(cell)) {

		} else if (IsNOT(cell) || IsGTP(cell)) {

		} else if (cell) {
			log_error("find unsupported cell %s (%s).\n", cell->name.c_str(), cell->type.c_str());
		}
	}

	log_debug("Init driver/reader dict\n");
	for (auto &cell_iter : module->cells_) {
		Cell *cell = cell_iter.second;
		if (!yosys_celltypes.cell_known(cell->type)) {
			log_warning("cell %s (%s) is not a know type.\n", cell->name.c_str(), cell->type.c_str());
			continue;
		}

		vector<SigBit> all_bits;
		vector<SigBit> input_bits;
		for (auto &conn : cell->connections()) {
			IdString portname = conn.first;
			// (use sigmap to get a uniqe signal name)
			RTLIL::SigSpec sig = sigmap(conn.second);
			if (yosys_celltypes.cell_output(cell->type, portname)) {
				if (sig.size() == 0) {
					continue;
				}
				if (IsCombinationalCell(cell) && !sig.is_bit()) {
					log_error("cell %s %s  sig %s is not a bit=%d\n", cell->name.c_str(), cell->type.c_str(),
						  sig.as_string().c_str(), sig.size());
				}
				for (int i = 0; i < sig.size(); i++) {
					bit2driver[sig[i]] = cell;
					all_bits.push_back(sig[i]);
					allSigBits.insert(sig[i]);
				}
			} else if (yosys_celltypes.cell_input(cell->type, portname)) {
				for (int i = 0; i < sig.size(); i++) {
					bit2reader[sig[i]].push_back(cell);
					input_bits.push_back(sig[i]);
					allSigBits.insert(sig[i]);
				}
			}
		}
		if (all_bits.size() < 1 && cell->type != ID(GTP_GRS)) {
			log_warning(" cell %s(%s) have not any output.\n", cell->name.c_str(), cell->type.c_str());
		}
		for (auto bit : input_bits) {
			all_bits.push_back(bit);
		}
		cell2bits[cell] = all_bits;
	}
	return true;
}

struct MapperPass : public Pass {
	MapperPass() : Pass("mapper", "synthesis for Pango FPGA. Mapper main function.") {}
	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    mapper [options] [selection]\n");
	}
	bool write_out_black_list;
	void clear_flags() override { write_out_black_list = false; }
	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		log_header(design, "Start MapperPass\n");

		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++) {
			if (args[argidx] == "-ilut") {
				using_internel_lut_type = true;
				continue;
			}
			if (args[argidx] == "-interation" && argidx + 1 < args.size()) {
				MAX_INTERATIONS = max(atoi(args[++argidx].c_str()), 3);
				continue;
			}
			break;
		}
		extra_args(args, argidx, design);

		Module *module = design->top_module();
		if (module == nullptr)
			log_cmd_error("No top module found.\n");

		log_header(design, "Continuing MapperPass pass.\n");
		MapperInit(module);
		MapperMain(module);
		log_pop();
	}
} MapperPass;

struct SynthPangoPass : public ScriptPass {
	SynthPangoPass() : ScriptPass("synth_pango", "synthesis script pass for Pango FPGA. Map gate to GTP_LUT.") {}
	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    synth_pango [options] [selection]\n");
		log("-input <file>\n");
		log("    Specify the absolute path of input verilog file.The mapped result would be save in the input file's folder!\n");
		log("Example: synth_pango -input /root/desktop/design_1.v\n");
	}

	string input_verilog_file;
	string output_verilog_file;
	string top_module_name;
	std::string filename;
	void clear_flags() override
	{
		using_internel_lut_type = false;
		output_verilog_file = "";
		top_module_name = "";
	}
	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		string run_from = "begin";
		string run_to = "score";
		clear_flags();

		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++) {
			// if (args[argidx] == "-top" && argidx + 1 < args.size()) {
			// 	top_module_name = args[++argidx];
			// 	continue;
			// }
			if (args[argidx] == "-input" && argidx + 1 < args.size()) {
				input_verilog_file = args[++argidx];
				filename = std::filesystem::path(input_verilog_file).filename().string();
				continue;
			}
			// if (args[argidx] == "-interation" && argidx + 1 < args.size()) {
			// 	MAX_INTERATIONS = max(atoi(args[++argidx].c_str()), 3);
			// 	continue;
			// }
			// if (args[argidx] == "-run" && argidx + 1 < args.size()) {
			// 	size_t pos = args[argidx + 1].find(':');
			// 	if (pos == std::string::npos)
			// 		break;
			// 	run_from = args[++argidx].substr(0, pos);
			// 	run_to = args[argidx].substr(pos + 1);
			// 	continue;
			// }
			break;
		}

		extra_args(args, argidx, design);
		if (!design->full_selection())
			log_cmd_error("This command only operates on fully selected designs!\n");

		log_header(design, "Start synth_pango\n");
		log_push();

		run_script(design, run_from, run_to);

		log_pop();
	}
	void script() override
	{
		run(stringf("read_verilog -icells %s", input_verilog_file.c_str()));
		Module *module = active_design->top_module();
		if (top_module_name.size() == 0) {
			if (module == nullptr)
				log_cmd_error("No top module found.\n");
			top_module_name = module->name.c_str();
		}
		run(stringf("hierarchy -top %s", top_module_name.c_str()));
		run(stringf("flatten"));
		run(stringf("mapper"));
		std::filesystem::path path(input_verilog_file);
    	std::string output_path = (path.parent_path() / (path.stem().string() + "_syn" + path.extension().string())).string();
		run(stringf("write_verilog -noexpr -noattr %s", output_path.c_str()));
		log("Mapping completed, output file saved to: %s\n", output_path.c_str());
	}
} SynthPangoPass;
PRIVATE_NAMESPACE_END
