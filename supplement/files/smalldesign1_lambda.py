#!/usr/bin/env python3
"""chain/smalldesign1_lambda.py -- LANE SMALLDESIGN.  A HARNESS, NOT AN ENGINE.

The two universal functions of the separable pair bound (smalldesign1_SMALLDESIGN.md sec 2):
    s_d(r)      = int_1^{sqrt2} d v^{d-1} [ sigma_cap(b(v)) - sigma_cap(a_r(v)) ] dv,
                  b(v) = arcsin(1/v), a_r(v) = arccos(min(1, r/(2v)))
                = E[ phi_r(x)^d ; x < 90deg ] - 1/2   for ONE claimant at norm r,
                  and s_d(2) = T(d)/2 - 1/2  (n3corner1 sec 3.3, E_cap = T/2);
    Lambda_d(g) = int_1^{sqrt2} d v^{d-1} lens_d(b(v), g) dv,
                  lens_d(b, g) = sigma( cap(eta_1, b) cap cap(eta_2, b) ), angle(eta_1, eta_2) = g,
                  computed in the rank-2 projection: sigma{|P u| >= s} = (1 - s^2)^{(d-2)/2}.
Bound (Theorem PB of the design):  E_pos >= (1 - theta) + sum_j s_d(r_j) - sum_{i<j} Lambda_d(gamma_ij).
Everything here is float quadrature (scipy), printed with its own convergence check.
"""
import math
import sys
import numpy as np
from scipy import integrate, special

SQRT2 = math.sqrt(2.0)


def T_of(d):
    return 2.0 * math.gamma(d / 2.0 + 1.0) / (math.sqrt(math.pi) * math.gamma((d + 1) / 2.0))


def sigma_cap(rho, d):
    """Normalised measure of a cap of angular radius rho on S^{d-1}."""
    if rho <= 0.0:
        return 0.0
    if rho >= math.pi:
        return 1.0
    # P(<u,e1> >= cos rho), <u,e1> ~ density (1-a^2)^{(d-3)/2} / B(1/2,(d-1)/2)
    c = math.cos(rho)
    x = (1.0 - c) / 2.0  # a >= c  <=>  (1+a)/2 >= (1+c)/2 ; use symmetric beta CDF
    return special.betainc((d - 1) / 2.0, (d - 1) / 2.0, x)


def lens(b, g, d, n=400):
    """sigma(cap(e1,b) cap cap(eta2,b)), eta2 at angle g from e1, via the rank-2 projection."""
    cb = math.cos(b)
    if cb <= 0.0:
        raise ValueError("b must be < 90 deg")
    t1, t2 = 0.0, g
    # psi range where both cosines exceed cb: psi in (-b, b) and (g-b, g+b)
    lo, hi = max(-b, g - b), min(b, g + b)
    if hi <= lo:
        return 0.0
    psi = np.linspace(lo, hi, n)
    c1, c2 = np.cos(psi - t1), np.cos(psi - t2)
    mn = np.minimum(c1, c2)
    s = cb / mn
    f = np.where(s < 1.0, (1.0 - np.minimum(s, 1.0) ** 2) ** ((d - 2) / 2.0), 0.0)
    return float(np.trapezoid(f, psi)) / (2.0 * math.pi)


def Lambda(g, d, nv=200):
    v = np.linspace(1.0, SQRT2, nv)
    f = np.array([d * vi ** (d - 1) * lens(math.asin(1.0 / vi), g, d) for vi in v])
    return float(np.trapezoid(f, v))


def s_of(r, d, nv=200):
    v = np.linspace(1.0, SQRT2, nv)
    f = np.array([d * vi ** (d - 1) * (sigma_cap(math.asin(1.0 / vi), d) - sigma_cap(math.acos(min(1.0, r / (2.0 * vi))), d)) for vi in v])
    return float(np.trapezoid(f, v))


if __name__ == "__main__":
    ds = [5, 6, 7, 9, 11, 13]
    print("# s_d(2) vs T(d)/2 - 1/2 (ruler on the layer cake at one claimant), and s_d(r) at r = 2.1, 2.5, 2sqrt2")
    for d in ds:
        print(f"d={d:2d}  T={T_of(d):.6f}  s(2)={s_of(2.0, d):.6f}  T/2-1/2={T_of(d)/2-0.5:.6f}  s(2.1)={s_of(2.1, d):.5f}  s(2.5)={s_of(2.5, d):.5f}  s(2.828)={s_of(2 * SQRT2, d):.5f}")
    print("# Lambda_d(gamma) on a grid of gamma (deg); budget_flat(m) = (m-2)(T-1)/2")
    gs = [41.4096, 45, 50, 55, 60, 70, 80, 90, 100, 110, 120, 130, 138.59, 150, 165, 180]
    print("gamma  " + " ".join(f"{g:8.2f}" for g in gs))
    for d in ds:
        row = [Lambda(math.radians(g), d) for g in gs]
        print(f"d={d:2d}   " + " ".join(f"{x:8.5f}" for x in row) + f"   | (T-1)/2 = {(T_of(d)-1)/2:.5f}")
    print("# convergence check of Lambda_5(41.41deg): nv=100/200/400, lens n=200/400/800")
    for nv, n in [(100, 200), (200, 400), (400, 800)]:
        v = np.linspace(1.0, SQRT2, nv)
        f = np.array([5 * vi ** 4 * lens(math.asin(1.0 / vi), math.radians(41.4096), 5, n=n) for vi in v])
        print(f"  nv={nv} n={n}: {float(np.trapezoid(f, v)):.6f}")
