#!/usr/bin/env python3
r"""mcleanh4_dp2rows.py -- helper `mcleanh4` of lane `mclean`.  NOT AN ENGINE.  The rule-7 ruler
IN KIND for the floor rows at gamma_dec: the SAME rows as mcleanh4_rows.py's gdec floor rows,
recomputed on the SECOND implementation (dp2, here as mcleanh4_dp2floor.py = dp2_engine.py plus an
ext_floor array), which differs from mcfloor1e_dp_v2 in the cap measure (incomplete beta at 40
digits vs the sin^n recursion at 30), the exact segment, and the start node (u_0 enclosed, its
EXACT gap charged -- so its value is the D7-corrected quantity by construction).

Rows (gdec = radians(41.4096); gh = gdec/2 as a float; floors from chain/mcleanh4_floor_gdec.npz,
rho_0 = 3/4; SUB-d floor from subcert1_qdfloor.npz):
  SUBM  (d, m) of the SUB-m list, L 2.00, cap none, obtuse 'true', hole NONE, lever b ON, FW ON nsub 64,
        nx 1200, nU 2400, floor Glo_{Q_m};
  NXR   (6,5) at nx 4800, nU 19200, the same otherwise;
  R1    (5,4), (6,4), (7,4): L 2.00, capped (the original's truthy "none"), obtuse 'committed', hole
        NONE, b ON, FW ON, nx 1200, nU 2400, floor Glo_{Q_3} + sigma_lo on x <= 55 deg, one ulp down;
  M5    (5,5): L 2.00, cap none, obtuse committed and true, floor as R1 on x <= 46 deg;
  SUBD  (6,7), (6,8), (7,8): hole t(2), obtuse 'true', lever b OFF, FW ON, floor subcert1_qdfloor.npz
        (on the 41.4096*pi/180 grid).
TESTED INEQUALITY, IN WORDS: dp2's verdict -- Z*_lo minus slop_cert IS GREATER THAN OR EQUAL TO
T_hi(d) -> CLEARS; a BIG program is REFUSED-INFEASIBLE (dp2's own guard).  The comparison with
mcleanh4_rows.json (the old engine's value at the same row) is threshold-free: the difference is
printed, not judged; dp2_REPORT sec 5.1 measured the two engines to agree within 2e-5 at 1107/1110 rows.
"""
import hashlib
import json
import math
import os
import shutil
import sys
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
SCR = ("/tmp/claude-1000/-home-rory-Documents-GitHub-sandbox-2026-math/"
       "f51f30ff-ccfd-4237-aac1-5ebd8b4e387f/scratchpad/mcleanh4/dp2_cache")
SRC_CACHE = ("/tmp/claude-1000/-home-rory-Documents-GitHub-sandbox-2026-math/"
             "a823bb53-6640-4bef-988d-f52e6a12b375/scratchpad/dp2_cache")
os.environ["DP2_CACHE"] = SCR                    # private cache; dp2's captab files COPIED in
import mcleanh4_dp2floor as D                    # own-namespace copy of dp2_engine.py

GD = math.radians(41.4096)
SUBD_GAMMA = 41.4096 * (math.pi / 180.0)
SUBM_PAIRS = [(6, 6), (7, 5), (7, 6), (7, 7), (8, 4), (8, 5), (8, 6), (9, 4), (9, 5), (9, 6),
              (10, 4), (10, 5), (11, 4), (12, 4), (13, 4)]
IMPORTS = ("mcleanh4_dp2rows.py", "mcleanh4_dp2floor.py")


def content_hash():
    h = hashlib.sha256()
    for fn in IMPORTS:
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def floor_arr(j):
    if j["fam"] == "SUBD":
        Z = np.load(os.path.join(HERE, "subcert1_qdfloor.npz"))
        return (Z["xg"], Z["glo_d%d" % j["d"]])
    z = np.load(os.path.join(HERE, "mcleanh4_floor_gdec.npz"))
    if float(z["gam"]) != GD:
        raise ValueError("gdec npz gamma mismatch; REFUSING")
    if j["fam"] in ("SUBM", "NXR"):
        if j["nx"] == 1200:
            return (z["xg"], z["glo_d%d_m%d" % (j["d"], j["m"])])
        return (z["xg_nx4800"], z["glo_d%d_m%d_nx4800" % (j["d"], j["m"])])
    q = z["glo_d%d_m3" % j["d"]] if j["m"] == 4 else z["glo_d%d_m4" % j["d"]]
    xg = z["xg"]
    F = np.where(xg <= math.radians(j["x0"]) + 1e-15, q + z["siglo_d%d" % j["d"]], 0.0)
    if not np.all(np.isfinite(F)):
        raise ValueError("non-finite R1 floor inside x0; REFUSING")
    return (xg, np.clip(np.nextafter(F, -np.inf), 0.0, 1.0))


def run(j):
    gam = SUBD_GAMMA if j["fam"] == "SUBD" else GD
    r = D.row(j["d"], j["m"], L=j["L"], capped=j["cap"], hole=(j["fam"] == "SUBD"), nx=j["nx"],
              nU=j["nU"], lever_b=(j["fam"] != "SUBD"), fw=True, fw_nsub=64, obtuse=j["obt"],
              gh=gam / 2.0, ext_floor=floor_arr(j))
    keep = ("z", "slop_cert", "slop_oldform", "ratio", "ratio_oldform", "verdict", "margin", "T_hi",
            "gap0", "dU", "q1_omitted_term", "j0", "jstart", "u0_lo", "u0_hi", "fw_conflict", "gh")
    out = dict(j)
    out.update({k: r[k] for k in keep})
    return out


def main():
    os.makedirs(SCR, exist_ok=True)
    for d in range(5, 14):
        fn = "dp2_captab_d%d_n200001_dps40.npz" % d
        if not os.path.exists(os.path.join(SCR, fn)) and os.path.exists(os.path.join(SRC_CACHE, fn)):
            shutil.copy(os.path.join(SRC_CACHE, fn), os.path.join(SCR, fn))
    J = [dict(fam="NXR", d=6, m=5, L=2.00, cap=False, obt="true", nx=4800, nU=19200, x0=None)]
    J += [dict(fam="SUBM", d=d, m=m, L=2.00, cap=False, obt="true", nx=1200, nU=2400, x0=None)
          for d, m in SUBM_PAIRS]
    J += [dict(fam="R1", d=d, m=4, L=2.00, cap=True, obt="committed", nx=1200, nU=2400, x0=55.0)
          for d in (5, 6, 7)]
    J += [dict(fam="M5", d=5, m=5, L=2.00, cap=False, obt=o, nx=1200, nU=2400, x0=46.0)
          for o in ("committed", "true")]
    J += [dict(fam="SUBD", d=d, m=m, L=2.00, cap=False, obt="true", nx=1200, nU=2400, x0=None)
          for d, m in ((6, 7), (6, 8), (7, 8))]
    CH = content_hash()
    out = open(os.path.join(HERE, "mcleanh4_dp2rows.txt"), "w")

    def say(s=""):
        print(s, flush=True)
        out.write(s + "\n")
        out.flush()

    say("# generator chain/mcleanh4_dp2rows.py   CONTENT-HASH %s   (sha256[:16] over %s); dp2 copy's own "
        "content_hash() = %s; floors: chain/mcleanh4_floor_gdec.npz, subcert1_qdfloor.npz"
        % (CH, " + ".join(IMPORTS), D.content_hash()))
    say("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). Report: chain/mcleanh4_REPORT.md.")
    say("# No wall-clock or environment datum in this file (rule 5).  HELD: see docstring; gamma_dec = %.17g, "
        "SUB-d gamma = %.17g; ceil_mode 'up' (the old lineage's convention); tab n 200001." % (GD, SUBD_GAMMA))
    ok, lines = D.orientation_gate(6)
    for ln in lines:
        say("   gate: " + ln)
    say("   dp2 orientation gate: %s" % ("FIRES (pass)" if ok else "DID NOT FIRE -- ABORT"))
    if not ok:
        sys.exit("ABORT")
    with Pool(8) as p:
        res = p.map(run, J, chunksize=1)
    old = json.load(open(os.path.join(HERE, "mcleanh4_rows.json")))["rows"]
    pr = json.load(open(os.path.join(HERE, "mcleanh4_price.json")))["rows"]

    def find(rows, r, keyname):
        for o in rows:
            capo = o["cap"]
            capr = r["cap"] if r["fam"] != "R1" else "none"
            if (o["fam"], o["g"], o["d"], o["m"], o["L"], capo, o["obt"]) == \
                    (r["fam"], "gdec", r["d"], r["m"], r["L"], capr, r["obt"]) and o["floor"] != "none":
                return o[keyname]
        return None
    say("")
    say("   %-4s %2s %2s %-9s | %-12s %-12s | %-12s %-12s | %-10s %-10s | %-9s %s"
        % ("fam", "d", "m", "obt", "dp2 ratio", "dp2 oldform", "old engine", "old corr.", "dp2-old", "dp2-corr",
           "dp2 q1om", "verdict / j0 jstart gap0/dU fwconf"))
    worst = 0.0
    for r in res:
        vo = find(old, r, "margin")
        vc = find(pr, r, "corrected")
        dd = (r["ratio"] - vo) if vo is not None else float("nan")
        dc = (r["ratio"] - vc) if vc is not None else float("nan")
        if vo is not None:
            worst = max(worst, abs(dd))
        say("   %-4s %2d %2d %-9s | %.9f  %.9f  | %-12s %-12s | %+.3e %+.3e | %.2e  %s / %d %d %.6f %d"
            % (r["fam"], r["d"], r["m"], r["obt"], r["ratio"], r["ratio_oldform"],
               "%.9f" % vo if vo is not None else "-", "%.9f" % vc if vc is not None else "-", dd, dc,
               r["q1_omitted_term"], r["verdict"], r["j0"], r["jstart"], r["gap0"] / r["dU"], r["fw_conflict"]))
    say("")
    say("   max |dp2 - old engine| over the %d rows = %.3e T (threshold-free; dp2_REPORT sec 5.1's measured "
        "agreement grade is 2e-5)" % (len(res), worst))
    with open(os.path.join(HERE, "mcleanh4_dp2rows.json"), "w") as f:
        json.dump(dict(content_hash=CH, rows=res), f, indent=0, default=float)
    say("SCOPE: %d rows at gamma_dec, listed above; nothing else." % len(res))
    say("# TERMINAL RECORD: done")
    out.close()


if __name__ == "__main__":
    main()
