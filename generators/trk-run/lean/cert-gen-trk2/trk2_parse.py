#!/usr/bin/env python3
"""trk2_parse.py -- lane leantrk2. Read the leaves out of the trkcert run's GENERATED Lean files
(lean/cert-gen-trk/run/s<k>/s<k>_<j>.lean, frozen; read only), so every pass of cert-gen-trk2
uses exactly the box literals, routes and proposed chunk sums the run's kernel checks.

A leaf is returned as a dict:
  id     'r<root>_i<idx>'
  st     1 (G > 0) or 3 (Gram-infeasible)
  n      4 / 8 / 16 (st 1), 0 (st 3)
  route  'true' / 'false' (st 1), 'false' (st 3)
  box    the box literal text exactly as in the run file ('⟨⟨lo, hi⟩, [...]⟩')
  Ss, Qs lists of Int literal texts (st 1), [] (st 3)
  stmts  {theorem name: statement text} of every theorem the run file proves for that leaf
Strict: any line of the file that is not one of the expected shapes raises.
"""
import re

HEAD = ["import SausageLean.Cert.TrkLeaf", "set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000", "open Sausage.Cert.Trk",
        "namespace Sausage.Cert.Trk.Run", "end Sausage.Cert.Trk.Run",
        # the vertex-form run files (lane leanperf, 2026-10-09) add this one import and are otherwise
        # byte-identical: its priority Decidable instances make `decide +kernel` evaluate the proved-
        # equal chunkCheckV, so every theorem line, and so every leaf parsed here, is unchanged
        "import SausageLean.Cert.LeanperfTrkV"]
RE_DEF = re.compile(r"^def (r\d+_i\d+)_box : Box := (⟨.*⟩)$")
RE_CHUNK = re.compile(r"^theorem (r\d+_i\d+)_c(\d+) : (chunkCheck 48 (\d+) verts(\d+) "
                      r"\(\(cells(\d+)\.drop (\d+)\)\.take (\d+)\) (r\d+_i\d+)_box (true|false) "
                      r"\(Tv 48\) \((-?\d+)\) \((-?\d+)\) = true) := by decide \+kernel$")
RE_FINAL = re.compile(r"^theorem (r\d+_i\d+)_final : (leafFinal 48 (\d+) verts(\d+) (r\d+_i\d+)_box "
                      r"(true|false) \(Tv 48\) \[([-\d, ]*)\] \[([-\d, ]*)\] = true) := by decide \+kernel$")
RE_GRAM = re.compile(r"^theorem (r\d+_i\d+)_gram : (gramInfeasible 48 (⟨.*⟩) = true) := by decide \+kernel$")


def parse_file(path):
    leaves, order = {}, []

    def get(lid):
        if lid not in leaves:
            leaves[lid] = {"id": lid, "st": None, "n": 0, "route": "false", "box": None,
                           "Ss": [], "Qs": [], "chunks": {}, "stmts": {}}
            order.append(lid)
        return leaves[lid]
    for raw in open(path, encoding="utf-8"):
        line = raw.rstrip("\n")
        if not line or line in HEAD or line.startswith("/--"):
            continue
        m = RE_DEF.match(line)
        if m:
            L = get(m.group(1)); assert L["box"] is None; L["box"] = m.group(2); continue
        m = RE_CHUNK.match(line)
        if m:
            lid, c, stmt, n, nv, nc, drop, take, bid, route, S, Q = m.groups()
            assert lid == bid and n == nv == nc and int(drop) == 128 * int(c), line[:80]
            L = get(lid); L["st"] = 1; L["n"] = int(n); L["route"] = route
            L["chunks"][int(c)] = (S, Q, int(take)); L["stmts"]["%s_c%s" % (lid, c)] = stmt
            continue
        m = RE_FINAL.match(line)
        if m:
            lid, stmt, ncell, nv, bid, route, Ss, Qs = m.groups()
            assert lid == bid
            L = get(lid); L["st"] = 1; L["n"] = int(nv); L["route"] = route
            assert int(ncell) == L["n"] ** 3
            L["Ss"] = [x.strip() for x in Ss.split(",")]
            L["Qs"] = [x.strip() for x in Qs.split(",")]
            L["stmts"][lid + "_final"] = stmt
            continue
        m = RE_GRAM.match(line)
        if m:
            lid, stmt, box = m.groups()
            L = get(lid); L["st"] = 3; L["box"] = box; L["stmts"][lid + "_gram"] = stmt
            continue
        raise ValueError("%s: unexpected line: %s" % (path, line[:120]))
    out = []
    for lid in order:
        L = leaves[lid]
        assert L["box"] is not None and L["st"] in (1, 3), lid
        if L["st"] == 1:
            n = L["n"]; k = (n ** 3 + 127) // 128
            assert sorted(L["chunks"]) == list(range(k)), lid
            assert len(L["Ss"]) == len(L["Qs"]) == k, lid
            for c in range(k):
                S, Q, take = L["chunks"][c]
                assert S == L["Ss"][c] and Q == L["Qs"][c], (lid, c)
                assert take == min(128, n ** 3 - 128 * c), (lid, c)
        out.append(L)
    return out
