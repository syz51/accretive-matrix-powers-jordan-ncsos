#!/usr/bin/env python3
"""Independent 60-digit FLINT/Arb and exact SymPy verification suite.

Cross-checks every numerical constant, algebraic identity, sharpness witness,
full 13x13 complex dual pseudo-moment Gram matrix, dimension-drop benchmark,
and indefinite nilpotent counterexample in:
  *Accretive Matrix Powers, Nilpotent Real-Part Barriers, and Jordan-Split
   Noncommutative Sum-of-Squares Inequalities*.
"""

from __future__ import annotations

import flint
import sympy as sp

flint.ctx.dps = 60


def check_1_nilpotent_and_shifted_quartic() -> None:
    print("=== Check 1: Nilpotent Real-Part Barrier & Shifted Quartic Bypass ===")
    # 1a. Nilpotent upper-ones sharpness for r = 1..8
    for r in range(1, 9):
        U = sp.Matrix(r, r, lambda i, j: 1 if i < j else 0)
        assert U**r == sp.zeros(r)
        H = sp.eye(r) + U + U.T
        assert H == sp.ones(r, r)
        v = sp.ones(r, 1)
        assert H * v == r * v
    print("  [PASS] All-r nilpotent upper-ones sharpness verified for r = 1..8")

    # 1b. Shifted quartic zero-slack sharpness (A = diag(3, -1/2), B = sqrt(3/2) sigma_x, c = 1/2)
    A_sq = sp.Matrix([[3, 0], [0, sp.Rational(-1, 2)]])
    B_sq = sp.Matrix([[0, sp.sqrt(sp.Rational(3, 2))], [sp.sqrt(sp.Rational(3, 2)), 0]])
    V_sq = A_sq + sp.I * B_sq
    frob2 = sp.simplify(((V_sq**2).H * (V_sq**2)).trace())
    rhs_sq = (3**4 + sp.Rational(-1, 2)**4) - 2 * sp.Rational(1, 2)**2 * (3**2)
    assert sp.simplify(frob2 - sp.Rational(1225, 16)) == 0
    assert sp.simplify(frob2 - rhs_sq) == 0
    print(f"  [PASS] Shifted quartic zero-slack sharpness: ||V^2||_F^2 = {frob2}")


def check_2_sextic_and_full_13x13_dual() -> None:
    print("=== Check 2: Sextic Bounds, Exact c_3^*, and Full 13x13 Complex Dual ===")
    # 2a. Exact sextic c_3^* = (73 - 13 sqrt(13))/54 and 2x2 attainment
    c3_star_sym = (73 - 13 * sp.sqrt(13)) / 54
    x_star_sym = (sp.sqrt(13) - 1) / 6
    A2 = sp.Matrix([[1, 0], [0, 0]])
    B2 = sp.Matrix([[0, sp.sqrt(x_star_sym)], [sp.sqrt(x_star_sym), 0]])
    V3 = (A2 + sp.I * B2) ** 3
    frob3 = sp.simplify((V3.H * V3).trace())
    assert sp.simplify(frob3 - c3_star_sym) == 0

    c3_arb = (flint.arb(73) - flint.arb(13) * flint.arb(13).sqrt()) / 54
    c3_unsplit_arb = flint.arb(23) / 48
    assert c3_unsplit_arb < c3_arb
    gap_pct = (c3_arb - c3_unsplit_arb) / c3_arb * 100
    assert abs(gap_pct - flint.arb("0.967678")) < flint.arb("1e-4")
    print(f"  [PASS] Exact sextic c_3^* = {c3_arb.str(20)} (23/48 unsplit gap = {gap_pct.str(6)}%)")

    # 2b. Full 13-word weight-6 basis in (R, B) (w(R) = 1, w(B) = 2)
    even_B = ["RRRRRR", "RRBB", "RBRB", "RBBR", "BRRB", "BRBR", "BBRR"]
    odd_B = ["RRRRB", "RRRBR", "RRBRR", "RBRRR", "BRRRR", "BBB"]
    words6 = even_B + odd_B
    assert len(words6) == 13

    def cyc_rev_canon(w: str) -> str:
        n = len(w)
        forms = [w[i:] + w[:i] for i in range(n)] + [w[::-1][i:] + w[::-1][:i] for i in range(n)]
        return min(forms)

    L_map = {
        cyc_rev_canon("RRRRRRRRRRRR"): sp.Integer(1),
        cyc_rev_canon("RRRRRRRRBB"): sp.Rational(5, 12),
        cyc_rev_canon("RRRRBBBB"): sp.Rational(5, 24),
        cyc_rev_canon("RRBBRRBB"): sp.Rational(25, 144),
        cyc_rev_canon("BBBBBB"): sp.Rational(5, 24),
        cyc_rev_canon("RRRBBRBB"): sp.Rational(25, 144),
    }

    def L(w: str) -> sp.Rational:
        if w.count("B") % 2 == 1:
            return sp.Integer(0)
        return L_map.get(cyc_rev_canon(w), sp.Integer(0))

    # Objective value L((R^2 - iB)^3 (R^2 + iB)^3) = 23/48
    obj = (
        L("RRRRRRRRRRRR")
        - 2 * L("RRRRRRRRBB")
        + 2 * L("RRRRRRBRRB")
        + 3 * L("RRRRBRRRRB")
        + 3 * L("RRBBRRBB")
        - 2 * L("RRRRBBBB")
        + 2 * L("RRBBBRRB")
        + L("BBBBBB")
    )
    assert obj == sp.Rational(23, 48)

    # Full 13x13 real-symmetric Gram matrix (splits into 7x7 even-B and 6x6 odd-B)
    M13 = sp.Matrix(13, 13, lambda i, j: L(words6[i][::-1] + words6[j]))
    assert M13 == M13.T
    assert M13[:7, 7:] == sp.zeros(7, 6)
    assert M13[7:, :7] == sp.zeros(6, 7)

    # Exact 6-square Hermitian identity over ALL C^13
    xr = sp.symbols("x0:13", real=True)
    xi = sp.symbols("y0:13", real=True)
    v = [xr[k] + sp.I * xi[k] for k in range(13)]
    vc = [xr[k] - sp.I * xi[k] for k in range(13)]
    quad = sum(vc[i] * v[j] * M13[i, j] for i in range(13) for j in range(13) if M13[i, j] != 0)

    def nsq(z: sp.Expr) -> sp.Expr:
        return sp.re(z) ** 2 + sp.im(z) ** 2

    sos6 = (
        nsq(v[0] + sp.Rational(5, 12) * (v[1] + v[3] + v[6]))
        + sp.Rational(5, 144) * nsq(v[1])
        + sp.Rational(25, 144) * nsq(v[4])
        + sp.Rational(5, 144) * nsq(v[6])
        + sp.Rational(5, 12) * nsq(v[7] + sp.Rational(1, 2) * v[12])
        + sp.Rational(5, 12) * nsq(v[11] + sp.Rational(1, 2) * v[12])
    )
    assert sp.expand(quad - sos6) == 0

    # Verify all eigenvalues of M13 are >= 0 in exact SymPy
    assert all(ev >= 0 for ev in M13[:7, :7].eigenvals())
    assert all(ev >= 0 for ev in M13[7:, 7:].eigenvals())
    print("  [PASS] Full 13x13 dual Gram matrix (t_{R^3 B^2 R B^2} = 25/144) verified exact PSD over C^13")

    # 2c. Sanity check: confirm that zeroing t_{R^3 B^2 R B^2} makes M_13 indefinite (lambda_min ~ -0.1603 < 0)
    L_zero = dict(L_map)
    del L_zero[cyc_rev_canon("RRRBBRBB")]
    # Restrict to the 4x4 active even-B subblock {RRRRRR, RRBB, RBBR, BBRR} (indices 0, 1, 3, 6)
    sub_idx = [0, 1, 3, 6]
    M4_zero = sp.Matrix(
        4,
        4,
        lambda a, b: L_zero.get(cyc_rev_canon(words6[sub_idx[a]][::-1] + words6[sub_idx[b]]), sp.Integer(0)),
    )
    # Explicit witness vector u = (1, -1, -2, -1)^T has u^T M4_zero u = -7/8 < 0
    u_wit = sp.Matrix([1, -1, -2, -1])
    assert (u_wit.T * M4_zero * u_wit)[0, 0] == sp.Rational(-7, 8)
    M4_zero_arb = flint.arb_mat(4, 4)
    for i in range(4):
        for j in range(4):
            q = M4_zero[i, j]
            M4_zero_arb[i, j] = flint.arb(int(q.p)) / flint.arb(int(q.q))
    eigs_zero = [e.real for e in flint.acb_mat(M4_zero_arb).eig()]
    min_eig_zero = min(eigs_zero, key=lambda x: float(x.mid()))
    assert min_eig_zero < flint.arb("-0.16")
    print(f"  [PASS] Confirmed necessity of t_{{R^3 B^2 R B^2}} = 25/144 (zeroing gives lambda_min = {min_eig_zero.str(8)} < 0)")


def check_3_octic_decic_and_indefinite() -> None:
    print("=== Check 3: Octic & Decic Bounds, n = 3 < 2 Separation, Indefinite Counterexamples ===")
    # 3a. Exact 2x2 rank-1 octic minimum c_4^*(2)
    x = sp.Symbol("x", real=True)
    p2 = 2 * x**4 + 4 * x**2 - 4 * x + 1
    roots = sp.nroots(sp.diff(p2, x), n=60)
    real_root = [r for r in roots if abs(sp.im(r)) < 1e-40][0]
    c4_2 = sp.re(p2.subs(x, real_root))
    assert c4_2 > sp.Rational(877, 10000)

    # 3b. 3x3 rank-1 tridiagonal octic witness at x = 416/1000, y = 73/1000
    xw, yw = sp.Rational(416, 1000), sp.Rational(73, 1000)
    f3_w = 2 * (xw + yw) ** 4 - 4 * xw * yw * (xw + yw) + 4 * xw**2 - 4 * xw + 1
    assert sp.Rational(831, 10000) < f3_w < sp.Rational(832, 10000)
    f3_w_arb = flint.arb(int(f3_w.p)) / flint.arb(int(f3_w.q))
    octic_gap_pct = (f3_w_arb - flint.arb(831) / 10000) / f3_w_arb * 100
    assert abs(octic_gap_pct - flint.arb("0.098456")) < flint.arb("1e-4")

    # Verify Hessian positivity at the 2x2 rank-1 stationary point (lam = 0, b1 = b2 = 0)
    lam, b1, b2, r = sp.symbols("lam b1 b2 r", real=True)
    A_g = sp.Matrix([[1, 0], [0, lam]])
    B_g = sp.Matrix([[b1, r], [r, b2]])
    V_g = (A_g + sp.I * B_g) ** 4
    num_g = sp.expand(sp.re((V_g.H * V_g).trace()))
    assert sp.simplify(num_g.subs({lam: 0, b1: 0, b2: 0}) - p2.subs(x, r**2)) == 0
    num_lam0 = sp.expand(num_g.subs(lam, 0))
    H_b = sp.hessian(num_lam0, (b1, b2)).subs({b1: 0, b2: 0, r: sp.sqrt(real_root)})
    assert sp.re(sp.N(H_b[0, 0], 50)) > 0 and sp.re(sp.N(H_b.det(), 50)) > 0
    print(
        f"  [PASS] Octic: c_4^*(2) = {sp.N(c4_2, 16)} > 877/10000 > 832/10000 > "
        f"f_3(0.416,0.073) = {f3_w_arb.str(12)} > 831/10000 (gap = {octic_gap_pct.str(6)}%)"
    )

    # 3c. Decic n = 3 rank-1 tridiagonal upper witness (x = 381/1000, y = 3/25) vs proved 69/10000
    x5, y5 = sp.Rational(381, 1000), sp.Rational(3, 25)
    A_d5 = sp.diag(1, 0, 0)
    B_d5 = sp.Matrix([[0, sp.sqrt(x5), 0], [sp.sqrt(x5), 0, sp.sqrt(y5)], [0, sp.sqrt(y5), 0]])
    V5_w = (A_d5 + sp.I * B_d5) ** 5
    r5_w = sp.simplify((V5_w.H * V5_w).trace())
    assert r5_w == sp.Rational(3769150423001, 500000000000000)
    r5_w_arb = flint.arb(int(r5_w.p)) / flint.arb(int(r5_w.q))
    decic_gap_pct = (r5_w_arb - flint.arb(69) / 10000) / r5_w_arb * 100
    assert abs(decic_gap_pct - flint.arb("8.4674")) < flint.arb("1e-2")
    print(f"  [PASS] Decic n=3 upper witness: ratio = {r5_w_arb.str(12)} vs 69/10000 (gap = {decic_gap_pct.str(5)}%)")

    # 3d. Indefinite nilpotent U_3 and U_4 counterexamples
    U3 = sp.Matrix([[0, 1, 1], [0, 0, 1], [0, 0, 0]])
    A_u3 = sp.Rational(1, 2) * (U3 + U3.T)
    assert U3**3 == sp.zeros(3) and sp.simplify((A_u3**6).trace() - sp.Rational(33, 32)) == 0
    U4 = sp.Matrix([[0, 1, 1, 1], [0, 0, 1, 1], [0, 0, 0, 1], [0, 0, 0, 0]])
    A_u4 = sp.Rational(1, 2) * (U4 + U4.T)
    assert U4**4 == sp.zeros(4) and (A_u4**4)[0, 0] == sp.Rational(21, 16)
    tr_A8 = sp.simplify((A_u4**8).trace())
    assert tr_A8 == sp.Rational(1641, 64)
    print(f"  [PASS] Indefinite nilpotent counterexamples: U_3 -> Re tr(A^6) = 33/32; U_4 -> Re tr(A^8) = {tr_A8}")


def main() -> None:
    check_1_nilpotent_and_shifted_quartic()
    check_2_sextic_and_full_13x13_dual()
    check_3_octic_decic_and_indefinite()
    print("\nALL FLINT/ARB (60-DIGIT) AND EXACT SYMPY CHECKS PASSED.")


if __name__ == "__main__":
    main()
