"""Shared helpers of lane p55tab's generators (research; not a build target).

Dyadic encoding at scale 2^P, the x-grid of the rate checker `rate4Lo`, and Lean literal
formatting.  Imported by p55tab_probe.py and the table generator."""
import math, hashlib, os
from fractions import Fraction

P = 48
T = 1 << P
D = 5
K = 16.0 / 15.0
XM = math.acos((8.0 / 15.0) ** 0.2)          # x_-: cos^5 x_- = 8/15 = K/2


def dn(x):
    """largest dyadic (scale 2^P) <= x"""
    return math.floor(Fraction(x) * T)


def up(x):
    return math.ceil(Fraction(x) * T)


def grid(nx, eps=2.0 ** -40):
    """decreasing cosines from 2^P (x = 0) to 0 (x = pi/2): nx cells uniform in x, plus
    breakpoints at x_- and pi/2 - x_- (each +-eps in cos) so the form changes sit at cell ends."""
    cs = {T, 0}
    for k in range(1, nx):
        cs.add(round(math.cos(k * math.pi / (2 * nx)) * T))
    for xb in (XM, math.pi / 2 - XM):
        c = math.cos(xb)
        cs.add(dn(c - eps)); cs.add(up(c + eps))
    return sorted(cs, reverse=True)


def content_hash(paths):
    h = hashlib.sha256()
    for f in paths:
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def opt(v):
    return "none" if v is None else f"(some ({v}))"
