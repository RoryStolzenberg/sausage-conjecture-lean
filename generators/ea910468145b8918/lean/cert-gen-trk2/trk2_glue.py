#!/usr/bin/env python3
"""trk2_glue.py -- lane leantrk2. The LeafCert literal of a parsed run leaf, and the term proving
`LeafCert.Holds` from the run's own theorems (by name) plus a `leafSane` proof. This is the glue
leanscope's assembly instantiates; `trk2_exactness_test.py` checks it on real leaves with the
run's statements as HYPOTHESES (text copied verbatim from the run file), which tests that the run
proves exactly `Holds`'s conjuncts without re-running the kernel checks.
"""


def leaf_literal(L):
    if L["st"] == 3:
        return "(⟨%s, 3, 0, false, [], []⟩ : Sausage.Trk.LeafCert)" % L["box"]
    # a G > 0 leaf's box is the run file's `def <id>_box` (the namespace must be open)
    return "(⟨%s_box, 1, %d, %s, [%s], [%s]⟩ : Sausage.Trk.LeafCert)" % (
        L["id"], L["n"], L["route"], ", ".join(L["Ss"]), ", ".join(L["Qs"]))


def holds_term(L, ref, sane):
    """`ref(name)` renders a reference to the run theorem `name`; `sane` is the leafSane proof."""
    lid = L["id"]
    if L["st"] == 3:
        return "Or.inl ⟨rfl, %s⟩" % ref(lid + "_gram")
    n = L["n"]; k = (n ** 3 + 127) // 128
    nsel = {4: "Or.inl rfl", 8: "Or.inr (Or.inl rfl)", 16: "Or.inr (Or.inr rfl)"}[n]
    chunks = ", ".join(ref("%s_c%d" % (lid, c)) for c in range(k))
    chunk_fn = ("fun i hi => by\n      change i < %d at hi\n      interval_cases i\n      exacts [%s]"
                % (k, chunks))
    return "Or.inr ⟨rfl, %s, rfl, rfl, %s,\n    %s,\n    %s⟩" % (nsel, sane, chunk_fn,
                                                             ref(lid + "_final"))
