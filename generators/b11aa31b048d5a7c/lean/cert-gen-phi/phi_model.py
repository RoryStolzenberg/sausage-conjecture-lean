#!/usr/bin/env python3
"""STATUS: LIVE -- lane leanphi, 2026-10-12. Float (mpmath) model of Phi_d, imported by
gen_phi_alld.py to plan the panel grids of the lem:phi-cert certificates.

Phi_d(R) = A(R) - I(R), A(R) = (sqrt2^d - T_d) C^c_d(R - pi/4), and (lem:phi-closed, the closed
form Cert1D/PhiClosed.lean proves as phi_integral_eq)
  I(R) = sqrt2^d C^c_d(R - pi/4) - C^c_d(R - pi/2) - J3n(d, max(0, R - pi/2), R - pi/4, pi - R) / N_d,
with C_d(x) = Jsin(d-2, 0, x) / N_d, N_d = Jsin(d-2, 0, pi), K_d = Jsin(d, 0, pi), T_d = 2/K_d.
The checker certifies a panel [a, b] when its lower bound of A(a) - I(b) is > 0; this model
computes that quantity exactly (to 50 digits), so a grid planned on it is the checker's grid
up to the checker's rounding.

Rulers this model reproduces (python3 -u phi_model.py check): the arb records
chain/d5close_phi_arb.txt and chain/gradelift_phiwide_arb.txt (Phi_5, Phi_6, Phi_7 at 85.5637 deg,
Phi_5 at 90 deg, R_max(m*_d) at d = 5, 6, 7), and K_d against the Gamma-function value
sqrt(pi) Gamma((d+1)/2) / Gamma(d/2 + 1) (a different formula for kappa_d / kappa_{d-1}).
"""
import sys
import mpmath as mp

mp.mp.dps = 50
PI = mp.pi
G0 = mp.acos(mp.mpf(3) / 4)
T2 = (2 / mp.sqrt(3) - 1) / 2
RSTAR = mp.acos(T2)

MSTAR = {5: 36, 6: 39, 7: 39, 8: 37, 9: 35, 10: 34, 11: 32, 12: 31, 13: 29, 14: 28, 15: 28,
         16: 27, 17: 26, 18: 26, 19: 26, 20: 25, 21: 25, 22: 25}


def mstar(d):
    """tab:mstar, as Kernel.mstar states it."""
    return d + 1 if d >= 23 else MSTAR[d]


def Jsin(n, a, b):
    """int_a^b sin^n, by the reduction formula (the recursion of Cert1D.Jsin)."""
    if n % 2 == 0:
        J, m = b - a, 0
    else:
        J, m = mp.cos(a) - mp.cos(b), 1
    while m < n:
        J = (mp.sin(a) ** (m + 1) * mp.cos(a) - mp.sin(b) ** (m + 1) * mp.cos(b)) / (m + 2) \
            + mp.mpf(m + 1) / (m + 2) * J
        m += 2
    return J


class Dim:
    def __init__(self, d):
        self.d = d
        self.N = Jsin(d - 2, 0, PI)
        self.K = Jsin(d, 0, PI)
        self.T = 2 / self.K
        self.s2d = mp.sqrt(2) ** d

    def C(self, x):
        """C_d(x) = int_0^x sin^(d-2) / N_d by the regularized incomplete beta function,
        (1/2) I_{sin^2 x}((d-1)/2, 1/2) on [0, pi/2] and 1 - C_d(pi - x) above (the forward
        Jsin recursion loses ~ -log10 C_d(x) digits at small x, i.e. all of them at d ~ 129)."""
        if x <= 0:
            return mp.mpf(0)
        if x >= PI:
            return mp.mpf(1)
        if x > PI / 2:
            return 1 - self.C(PI - x)
        return mp.betainc(mp.mpf(self.d - 1) / 2, mp.mpf(1) / 2, 0, mp.sin(x) ** 2,
                          regularized=True) / 2

    def Cc(self, x):
        return self.C(max(mp.mpf(0), min(PI, x)))

    def A(self, R):
        return (self.s2d - self.T) * self.Cc(R - PI / 4)

    def I(self, R):
        a, b, dl = max(mp.mpf(0), R - PI / 2), R - PI / 4, PI - R
        n = self.d
        j3 = ((mp.sin(b) / mp.sin(b + dl)) ** (n - 1) - (mp.sin(a) / mp.sin(a + dl)) ** (n - 1)) \
            / ((n - 1) * mp.sin(dl))
        return self.s2d * self.Cc(R - PI / 4) - self.Cc(R - PI / 2) - j3 / self.N

    def Phi(self, R):
        return self.A(R) - self.I(R)

    def panel_lb(self, a, b):
        """The checker's quantity on [a, b], exactly: A(a) - I(b)."""
        return self.A(a) - self.I(b)

    def Cinv(self, s):
        lo, hi = mp.mpf(0), PI
        for _ in range(200):
            mid = (lo + hi) / 2
            if self.C(mid) <= s:
                lo = mid
            else:
                hi = mid
        return lo

    def Rmax(self, m):
        return PI + G0 / 2 - self.Cinv(m * self.C(G0 / 2))


def K_gamma(d):
    return mp.sqrt(PI) * mp.gamma(mp.mpf(d + 1) / 2) / mp.gamma(mp.mpf(d) / 2 + 1)


def check():
    rows = [(5, '85.5637', '0.0598161927'), (5, '90', '0.0786408'),
            (6, '85.5637', '0.0635876053'), (7, '85.5637', '0.0633744316')]
    for d, deg, ref in rows:
        print(f"Phi_{d}({deg} deg) = {mp.nstr(Dim(d).Phi(mp.radians(mp.mpf(deg))), 10)}  record {ref}")
    for d, m, ref in [(5, 36, '146.665762522'), (6, 39, '155.558405714'), (7, 39, '161.175186556')]:
        print(f"R_max({d}, {m}) = {mp.nstr(mp.degrees(Dim(d).Rmax(m)), 12)} deg  record {ref}")
    worst = max(abs(Dim(d).K / K_gamma(d) - 1) for d in range(3, 130))
    print(f"max_d |K_d(Jsin) / K_d(Gamma) - 1| over d in [3, 129] = {mp.nstr(worst, 3)}")
    with mp.workdps(400):
        dev = 0
        for d in (8, 41, 129):
            D = Dim(d)
            for x in (mp.mpf('0.2'), G0 / 2, PI / 4, mp.mpf(1), mp.mpf(2), mp.mpf(3)):
                dev = max(dev, abs(Jsin(d - 2, 0, x) / D.N / D.C(x) - 1))
    print(f"max |C_d(Jsin recursion, 400 digits) / C_d(betainc) - 1| at d = 8, 41, 129 = {mp.nstr(dev, 3)}")
    print(f"R_max(130) at d = 129 = {mp.nstr(Dim(129).Rmax(130), 10)} (leanhande: R_max(131) at d = 130 = 3.127011)")


if __name__ == '__main__':
    if sys.argv[1:] == ['check']:
        check()
