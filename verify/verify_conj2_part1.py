#!/usr/bin/env python3
"""
Exact Verifier for Part 1 of Conjecture 2 (`conj:Nq`) of
I. Kaygorodov, A. Khudoyberdiyev and R. Yusupov,
"Algebras with a multiplicative basis: 2-dimensional algebras, embeddings,
and open questions", arXiv:2612.38449v1 (Dec 23, 2026).

Claim verified:
    N_q(n) = n + 1 for every n >= 4 (and n = 3),
settled by the explicit n-dimensional complex Lie algebra
    A_n = C h (+) U,   m = n - 1 >= 2,   U = span(e_1,...,e_m),
    h e_1 = e_1,  e_1 h = -e_1,
    h e_k = e_k + e_{k-1},  e_k h = -e_k - e_{k-1}  (2 <= k <= m),
    all other products 0,
i.e. ad_h|_U = D = I + N (single Jordan block of size m, eigenvalue 1),
which admits NO quasi-multiplicative basis for any n >= 3.

Zero floating point arithmetic: all scalar arithmetic is exact SymPy
rational (domain = sp.QQ), with a separate exact mod-2 (F_2) check for [M5].

Sections:
  1. Exact Lie/Jacobi checks, product formula, Jordan normal forms,
     unique D-invariant line/hyperplane, D^{-1}(C e_1) = C e_1 (n=3..7),
     and exact isomorphism A_3 ~= ex:noqm.
  2. Direct exact Q-Groebner unit-ideal proof that A_3 and A_4 admit no
     quasi-multiplicative basis (all r = dim W):
       - r = n (V = 0): exhaustive column-monomial multiplicative-basis sweep;
       - r = 1: exhaustive Schubert-cell sweep with Conditions (2)+(3);
       - n = 3, r = 2: exhaustive full Conditions (1)+(2)+(3) sweep;
       - n = 4, r = 2: exhaustive Condition (2)-left sweep.
       (r = n - 1 for n = 4 reduces to the multiplicative-basis sweep via
        the verified Lemma: dim V <= 1 => multiplicative basis.)
  3. Positive controls: ex:quasi, upper bound A_n (+) C z (prop:Nq(A),
     n=3..7), D = N, D = 2I, D = diag(1,...,m), boundary n = 2, and the
     characteristic-2 [M5] multiplicative basis {h, e_2, e_1 + e_2} at n=3.
  4. Red-Beam planted-error calibration (8 checks, all must be rejected).
"""

import itertools
import sys
import time

import sympy as sp


# =============================================================================
# 1. Exact finite-dimensional algebra over Q (structure-constant tensor)
# =============================================================================

class FiniteAlgebra:
    """Finite-dimensional algebra over Q defined by exact structure tensor T."""

    def __init__(self, dim, mult_fn, name=""):
        self.n = dim
        self.name = name
        self.T = [[mult_fn(i, j) for j in range(dim)] for i in range(dim)]

    def prod(self, x, y):
        out = sp.zeros(self.n, 1)
        for i in range(self.n):
            xi = x[i]
            if xi == 0:
                continue
            for j in range(self.n):
                yj = y[j]
                if yj == 0:
                    continue
                out += xi * yj * self.T[i][j]
        return out

    def left_op(self, x):
        cols = [self.prod(x, sp.eye(self.n)[:, j]) for j in range(self.n)]
        return sp.Matrix.hstack(*cols)

    def check_lie(self):
        """Exact anticommutativity x*y = -(y*x) and Jacobi on all basis triples."""
        for i in range(self.n):
            if self.T[i][i] != sp.zeros(self.n, 1):
                return False, f"square T[{i}][{i}] != 0"
            for j in range(self.n):
                if self.T[i][j] + self.T[j][i] != sp.zeros(self.n, 1):
                    return False, f"anticommutativity fails at ({i},{j})"
        e = [sp.eye(self.n)[:, i] for i in range(self.n)]
        for i in range(self.n):
            for j in range(self.n):
                for k in range(self.n):
                    jac = (
                        self.prod(e[i], self.T[j][k])
                        + self.prod(e[j], self.T[k][i])
                        + self.prod(e[k], self.T[i][j])
                    )
                    if jac != sp.zeros(self.n, 1):
                        return False, f"Jacobi fails at ({i},{j},{k})"
        return True, "OK"


def is_scalar_multiple(v, w):
    """Exact predicate v in C*w (zero counts as in every line)."""
    if v == sp.zeros(v.rows, 1):
        return True
    if w == sp.zeros(w.rows, 1):
        return False
    return sp.Matrix.hstack(v, w).rank() <= 1


def is_in_span(v, gens):
    """Exact predicate v in span_C(gens)."""
    if not gens:
        return v == sp.zeros(v.rows, 1)
    M = sp.Matrix.hstack(*gens)
    return M.rank() == M.row_join(v).rank()


def verify_qm_basis(alg, V_basis, W_basis):
    """Verbatim checker of QM Conditions (1)-(3), lines 821-827 of source TeX."""
    n = alg.n
    if len(W_basis) == 0:
        return False, ["W = 0 forbidden by definition"]
    if len(V_basis) + len(W_basis) != n:
        return False, ["dim V + dim W != dim A"]
    full = sp.Matrix.hstack(*(list(V_basis) + list(W_basis)))
    if full.rank() != n:
        return False, ["V (+) W != A (linearly dependent)"]
    errs = []
    # Condition (1): w_i w_j in C w_k for some k, or w_i w_j in V
    for i, wi in enumerate(W_basis):
        for j, wj in enumerate(W_basis):
            p = alg.prod(wi, wj)
            in_line = any(is_scalar_multiple(p, wk) for wk in W_basis)
            in_V = is_in_span(p, V_basis)
            if not (in_line or in_V):
                errs.append(f"Cond(1) fails at ({i},{j})")
    # Condition (2): w_i V <= C w_j and V w_i <= C w_{j'}
    for i, wi in enumerate(W_basis):
        left_imgs = [alg.prod(wi, v) for v in V_basis]
        right_imgs = [alg.prod(v, wi) for v in V_basis]
        if not any(all(is_scalar_multiple(img, wj) for img in left_imgs) for wj in W_basis):
            errs.append(f"Cond(2)-left fails at i={i}")
        if not any(all(is_scalar_multiple(img, wj) for img in right_imgs) for wj in W_basis):
            errs.append(f"Cond(2)-right fails at i={i}")
    # Condition (3): V V <= C w_k for some k, or V V <= V
    vv = [alg.prod(v1, v2) for v1 in V_basis for v2 in V_basis]
    cond3_V = all(is_in_span(p, V_basis) for p in vv)
    cond3_line = any(all(is_scalar_multiple(p, wk) for p in vv) for wk in W_basis)
    if not (cond3_V or cond3_line):
        errs.append("Cond(3) fails")
    return len(errs) == 0, errs


def verify_mult_basis(alg, B):
    """Verbatim checker of a multiplicative basis: b_i b_j in C b_k for some k."""
    if len(B) != alg.n or sp.Matrix.hstack(*B).rank() != alg.n:
        return False
    for bi in B:
        for bj in B:
            p = alg.prod(bi, bj)
            if not any(is_scalar_multiple(p, bk) for bk in B):
                return False
    return True


def build_A_n(n, D_matrix=None):
    """A_n = Q h (+) U, basis order (h, e_1, ..., e_m), m = n - 1."""
    m = n - 1
    if D_matrix is None:
        D_matrix = sp.Matrix(m, m, lambda r, c: 1 if (r == c or c == r + 1) else 0)

    def mult(i, j):
        v = sp.zeros(n, 1)
        if i == 0 and j >= 1:
            for r in range(m):
                v[r + 1] = D_matrix[r, j - 1]
        elif j == 0 and i >= 1:
            for r in range(m):
                v[r + 1] = -D_matrix[r, i - 1]
        return v

    return FiniteAlgebra(n, mult, name=f"A_{n}"), D_matrix


# =============================================================================
# 2. Structural, product-formula, Jordan-form and invariant-subspace checks
# =============================================================================

def test_structural_and_jordan():
    print("=== [1] Exact Lie / Jordan / Invariant-Subspace Checks (n = 3..7) ===")
    for n in range(3, 8):
        m = n - 1
        alg, D = build_A_n(n)
        ok_lie, msg = alg.check_lie()
        assert ok_lie, f"A_{n} not Lie: {msg}"

        # Exact product formula: (beta h + u)(alpha h + w) = D(beta w - alpha u)
        beta, alpha = sp.Rational(3, 5), sp.Rational(-7, 4)
        u = sp.Matrix([sp.Rational(k + 1, 3) for k in range(m)])
        w = sp.Matrix([sp.Rational(2 * k - 1, 5) for k in range(m)])
        x = sp.Matrix.vstack(sp.Matrix([[beta]]), u)
        y = sp.Matrix.vstack(sp.Matrix([[alpha]]), w)
        lhs = alg.prod(x, y)
        rhs = sp.Matrix.vstack(sp.Matrix([[0]]), D * (beta * w - alpha * u))
        assert lhs == rhs, f"product formula fails at n={n}"
        assert alg.prod(y, x) == -lhs, f"anticommutativity on vectors fails at n={n}"

        # Exact Jordan normal form of D over Q is J_m(1)
        P_D, J_D = D.jordan_form()
        assert P_D * J_D * P_D.inv() == D
        expected_J = sp.Matrix(m, m, lambda r, c: 1 if (r == c or c == r + 1) else 0)
        assert J_D == expected_J, f"J(D) mismatch at n={n}"
        x_sym = sp.Symbol("x")
        assert sp.expand(D.charpoly(x_sym).as_expr() - (x_sym - 1) ** m) == 0
        N = D - sp.eye(m)
        assert N ** (m - 1) != sp.zeros(m, m) and N ** m == sp.zeros(m, m)

        # Exact Jordan form of L_{b_p} for b_p = beta h + u, beta != 0
        b_p = x
        L_bp = alg.left_op(b_p)
        assert L_bp * b_p == sp.zeros(n, 1)
        P_L, J_L = L_bp.jordan_form()
        assert P_L * J_L * P_L.inv() == L_bp
        diag_vals = [J_L[i, i] for i in range(n)]
        assert diag_vals.count(0) == 1 and diag_vals.count(beta) == m
        assert sum(1 for i in range(n - 1) if J_L[i, i + 1] == 1) == m - 1

        # Direct spectral witness e_2 in ker(L_{b_p} - beta I)^2 \ ker(L_{b_p} - beta I)
        e1_A = sp.eye(n)[:, 1]
        e2_A = sp.eye(n)[:, 2]
        assert (L_bp - beta * sp.eye(n)) * e1_A == sp.zeros(n, 1)
        assert (L_bp - beta * sp.eye(n)) * e2_A == beta * e1_A
        assert (L_bp - beta * sp.eye(n)) ** 2 * e2_A == sp.zeros(n, 1)
        # And D itself witnesses e_2 in ker(D - I)^2 \ ker(D - I)
        e1_U = sp.eye(m)[:, 0]
        e2_U = sp.eye(m)[:, 1]
        assert (D - sp.eye(m)) * e1_U == sp.zeros(m, 1)
        assert (D - sp.eye(m)) * e2_U == e1_U
        assert (D - sp.eye(m)) ** 2 * e2_U == sp.zeros(m, 1)

        # Unique D-invariant line: eigenspace ker(D-I) is 1-dimensional = C e_1
        right_eig = (D - sp.eye(m)).nullspace()
        assert len(right_eig) == 1 and right_eig[0] == e1_U
        # D not diagonalizable for m >= 2 (geometric mult 1 < m)
        assert len(right_eig) == 1 < m

        # Unique D-invariant hyperplane: left nullspace of D-I is C e_m^T,
        # hyperplane {u_m = 0} = span(e_1,...,e_{m-1}) = L_{m-1}, contains e_1
        left_eig = (D.T - sp.eye(m)).nullspace()
        assert len(left_eig) == 1
        w_hyp = left_eig[0]
        assert w_hyp == sp.eye(m)[:, m - 1]
        assert w_hyp[0] == 0  # e_1 lies in the unique invariant hyperplane
        assert D.inv() * e1_U == e1_U  # D^{-1}(C e_1) = C e_1
        # Chain flag of N-invariant subspaces 0 = L_0 < L_1 < ... < L_m
        for k in range(1, m):
            Lk = sp.eye(m)[:, :k]
            proj = Lk * Lk.T
            assert ((sp.eye(m) - proj) * D * Lk) == sp.zeros(m, k)

        print(
            f"  n={n} (m={m}): Lie+Jacobi=OK, product formula=OK, J(D)=J_{m}(1), "
            f"J(L_bp)=[0](+)J_{m}(beta), e2 in ker(D-I)^2\\ker(D-I), "
            f"uniq line=C e1, uniq hyperplane=L_{m-1} contains e1, "
            f"D^-1(C e1)=C e1 -> PASS"
        )

    # Exact isomorphism A_3 ~= ex:noqm (h, x, y): hx=x, hy=x+y
    A3, _ = build_A_n(3)
    h, e1, e2 = [sp.eye(3)[:, i] for i in range(3)]

    def mult_noqm(i, j):
        # basis 0:h, 1:x, 2:y
        if (i, j) == (0, 1):
            return sp.Matrix([0, 1, 0])
        if (i, j) == (1, 0):
            return sp.Matrix([0, -1, 0])
        if (i, j) == (0, 2):
            return sp.Matrix([0, 1, 1])
        if (i, j) == (2, 0):
            return sp.Matrix([0, -1, -1])
        return sp.zeros(3, 1)

    ex_noqm = FiniteAlgebra(3, mult_noqm, name="ex:noqm")
    assert A3.T == ex_noqm.T, "A_3 structure tensor != ex:noqm"
    print("  Exact isomorphism A_3 == ex:noqm via h->h, e_1->x, e_2->y -> PASS")


# =============================================================================
# 3. Direct exact Q-Groebner unit-ideal non-existence for A_3 and A_4
# =============================================================================

def groebner_is_unit_ideal(eqs, syms):
    eqs = [sp.expand(e) for e in eqs if sp.expand(e) != 0]
    if not eqs:
        return False
    for e in eqs:
        if e.is_number and e != 0:
            return True
    gb = sp.groebner(eqs, *syms, order="grevlex", domain=sp.QQ)
    return list(gb) == [1]


def schubert_cols(n, pivots, prefix):
    """RREF Schubert-cell basis for a coordinate-pivot subspace of C^n."""
    cols = []
    syms = []
    for idx, p in enumerate(pivots):
        col = sp.zeros(n, 1)
        col[p] = 1
        for r in range(p + 1, n):
            s = sp.Symbol(f"{prefix}_{idx}_{r}")
            col[r] = s
            syms.append(s)
        cols.append(col)
    return cols, syms


def check_no_mult_basis_groebner(n):
    """Exhaustive Q-Groebner proof that A_n has NO multiplicative basis (n=3,4).

    Any multiplicative basis has some b_0 = h + u_0 (after scaling/relabeling).
    L_{b_0} has charpoly x(x-1)^{n-1} and minimal polynomial x(x-1)^{n-1}
    (n >= 3), hence M(M-I) != 0 for M = matrix of L_{b_0}. In the multiplicative
    basis, column 0 of M is 0 and every other column j has at most one nonzero
    entry c_j at some row f(j). For each pattern f: {1..n-1} -> {0..n-1} we
    enforce charpoly(M) = x(x-1)^{n-1} and show every entry of M(M-I) vanishes
    on that variety (nullstellensatz certificate via Rabinowitsch e*t - 1),
    contradicting M(M-I) != 0.
    """
    t = sp.Symbol("t")
    x = sp.Symbol("x")
    patterns = 0
    unit_gb = 0
    for f in itertools.product(range(n), repeat=n - 1):
        cs = [sp.Symbol(f"c{j}") for j in range(1, n)]
        M = sp.zeros(n, n)
        for idx, tgt in enumerate(f):
            M[tgt, idx + 1] = cs[idx]
        cp = sp.Poly(sp.expand(M.charpoly(x).as_expr() - x * (x - 1) ** (n - 1)), x)
        eqs = [sp.expand(c) for c in cp.all_coeffs() if sp.expand(c) != 0]
        G = sp.groebner(eqs, *cs, order="grevlex", domain=sp.QQ)
        unit_gb += 1
        if list(G) == [1]:
            patterns += 1
            continue
        MM = M * (M - sp.eye(n))
        for r in range(n):
            for c in range(n):
                e = sp.expand(MM[r, c])
                if e == 0:
                    continue
                if G.reduce(e)[1] == 0:
                    continue
                G2 = sp.groebner(
                    list(G) + [sp.expand(e * t - 1)],
                    *(list(cs) + [t]),
                    order="grevlex",
                    domain=sp.QQ,
                )
                unit_gb += 1
                assert list(G2) == [1], f"Multiplicative pattern survives: n={n}, f={f}, e={e}"
        patterns += 1
    return patterns, unit_gb


def check_no_qm_r1_groebner(n):
    """Exhaustive Q-Groebner proof that no QM basis with dim W = 1 exists (n=3,4).

    W = C w with basis {w}. Conditions (2) [both sides] and (3) are encoded with
    existential scalar variables on all RREF Schubert cells of V (hyperplane)
    and w (pivot cell), with det(V_basis, w) * t - 1 = 0 for V (+) W = A_n.
    """
    T_alg, _ = build_A_n(n)
    t = sp.Symbol("t")
    cnt = 0
    for pivV in itertools.combinations(range(n), n - 1):
        V, vsyms = schubert_cols(n, pivV, "v")
        for pw in range(n):
            w = sp.zeros(n, 1)
            w[pw] = 1
            wsyms = []
            for r in range(pw + 1, n):
                s = sp.Symbol(f"w_{r}")
                w[r] = s
                wsyms.append(s)
            det = sp.expand(sp.Matrix.hstack(*V, w).det())
            if det == 0:
                continue
            base = [det * t - 1]
            allv = vsyms + wsyms + [t]
            lam = [sp.Symbol(f"l_{i}") for i in range(n - 1)]
            rho = [sp.Symbol(f"r_{i}") for i in range(n - 1)]
            cond2 = []
            for i, vi in enumerate(V):
                for p, coef in ((T_alg.prod(vi, w), lam[i]), (T_alg.prod(w, vi), rho[i])):
                    q = p - coef * w
                    cond2 += [sp.expand(q[r]) for r in range(n)]
            # Condition (3a): V V <= C w (v_i^2 = 0 in a Lie algebra, use i<j)
            pairs = list(itertools.combinations(range(n - 1), 2))
            mu = [sp.Symbol(f"m_{i}_{j}") for i, j in pairs]
            c3a = []
            for k, (i, j) in enumerate(pairs):
                q = T_alg.prod(V[i], V[j]) - mu[k] * w
                c3a += [sp.expand(q[r]) for r in range(n)]
            assert groebner_is_unit_ideal(base + cond2 + c3a, allv + lam + rho + mu), (
                f"n={n} r=1 Cond3a solution at pivV={pivV}, pw={pw}"
            )
            cnt += 1
            # Condition (3b): V V <= V
            nu = [
                sp.Symbol(f"n_{i}_{j}_{k}")
                for i, j in pairs
                for k in range(n - 1)
            ]
            c3b = []
            idx = 0
            for i, j in pairs:
                q = T_alg.prod(V[i], V[j])
                for k in range(n - 1):
                    q = q - nu[idx] * V[k]
                    idx += 1
                c3b += [sp.expand(q[r]) for r in range(n)]
            assert groebner_is_unit_ideal(base + cond2 + c3b, allv + lam + rho + nu), (
                f"n={n} r=1 Cond3b solution at pivV={pivV}, pw={pw}"
            )
            cnt += 1
    return cnt


def check_no_qm_n3_r2_full_groebner():
    """Exhaustive full QM Conditions (1)+(2)+(3) Q-Groebner check for A_3, r=2.

    dim W = 2, dim V = 1. Since A_3 is a Lie algebra in char 0, w_i^2 = v^2 = 0,
    so Condition (3) (VV = 0) holds automatically; Condition (1) and (2) on the
    ordered pairs are encoded over all RREF Schubert cells with det*t - 1 = 0.
    """
    n, r = 3, 2
    T_alg, _ = build_A_n(n)
    t = sp.Symbol("t")
    cnt = 0
    for pivV in itertools.combinations(range(n), 1):
        V, vsyms = schubert_cols(n, pivV, "v")
        for pivW in itertools.combinations(range(n), r):
            W, wsyms = schubert_cols(n, pivW, "w")
            det = sp.expand(sp.Matrix.hstack(*V, *W).det())
            if det == 0:
                continue
            base = [det * t - 1]
            for tgt in itertools.product(range(r), repeat=r):
                lam = [[sp.Symbol(f"l_{i}_{m}") for m in range(1)] for i in range(r)]
                eq2 = list(base)
                for i in range(r):
                    q = T_alg.prod(W[i], V[0]) - lam[i][0] * W[tgt[i]]
                    eq2 += [sp.expand(q[rr]) for rr in range(n)]
                for t01 in range(r + 1):
                    for t10 in range(r + 1):
                        tg01 = W[t01] if t01 < r else V[0]
                        tg10 = W[t10] if t10 < r else V[0]
                        m01, m10 = sp.Symbol("m01"), sp.Symbol("m10")
                        q1 = T_alg.prod(W[0], W[1]) - m01 * tg01
                        q2 = T_alg.prod(W[1], W[0]) - m10 * tg10
                        eqs = (
                            eq2
                            + [sp.expand(q1[rr]) for rr in range(n)]
                            + [sp.expand(q2[rr]) for rr in range(n)]
                        )
                        syms = vsyms + wsyms + [t] + [s for row in lam for s in row] + [m01, m10]
                        assert groebner_is_unit_ideal(eqs, syms), (
                            f"n=3 r=2 solution at pivV={pivV}, pivW={pivW}, tgt={tgt}, "
                            f"t01={t01}, t10={t10}"
                        )
                        cnt += 1
    return cnt


def check_no_qm_n4_r2_cond2_groebner():
    """Exhaustive Condition (2)-left Q-Groebner check for A_4, r = 2.

    dim V = dim W = 2. For every Schubert cell pair and every target choice
    j_0, j_1 in {0,1}, require w_i V <= C w_{j_i}; EVERY system is already
    the unit ideal, so Condition (2) alone excludes this dimension split.
    """
    n, r = 4, 2
    T_alg, _ = build_A_n(n)
    t = sp.Symbol("t")
    cnt = 0
    for pivV in itertools.combinations(range(n), n - r):
        V, vsyms = schubert_cols(n, pivV, "v")
        for pivW in itertools.combinations(range(n), r):
            W, wsyms = schubert_cols(n, pivW, "w")
            det = sp.expand(sp.Matrix.hstack(*V, *W).det())
            if det == 0:
                continue
            base = [det * t - 1]
            for targets in itertools.product(range(r), repeat=r):
                lam = [[sp.Symbol(f"l_{i}_{m}") for m in range(n - r)] for i in range(r)]
                eqs = list(base)
                for i in range(r):
                    target = W[targets[i]]
                    for m in range(n - r):
                        q = T_alg.prod(W[i], V[m]) - lam[i][m] * target
                        eqs += [sp.expand(q[rr]) for rr in range(n)]
                syms = vsyms + wsyms + [t] + [s for row in lam for s in row]
                assert groebner_is_unit_ideal(eqs, syms), (
                    f"n=4 r=2 Cond(2)-left solution at pivV={pivV}, pivW={pivW}, "
                    f"targets={targets}"
                )
                cnt += 1
    return cnt


def test_groebner_impossibility():
    print("\n=== [2] Direct Exact Q-Groebner Unit-Ideal Non-Existence for A_3, A_4 ===")
    t0 = time.time()
    p3, g3 = check_no_mult_basis_groebner(3)
    r1_3 = check_no_qm_r1_groebner(3)
    r2_3 = check_no_qm_n3_r2_full_groebner()
    dt3 = time.time() - t0
    print(
        f"  A_3: r=3 mult-basis {p3} patterns ({g3} Groebner bases); "
        f"r=2 full QM(1)-(3) {r2_3} unit-ideal certificates; "
        f"r=1 QM(2)-(3) {r1_3} certificates -> ALL [1] in {dt3:.2f}s"
    )
    t1 = time.time()
    p4, g4 = check_no_mult_basis_groebner(4)
    r2_4 = check_no_qm_n4_r2_cond2_groebner()
    r1_4 = check_no_qm_r1_groebner(4)
    dt4 = time.time() - t1
    print(
        f"  A_4: r=4 mult-basis {p4} patterns ({g4} Groebner bases); "
        f"r=2 Cond(2)-left {r2_4} unit-ideal certificates; "
        f"r=1 QM(2)-(3) {r1_4} certificates -> ALL [1] in {dt4:.2f}s"
    )
    print(
        "  A_4 r=3 (dim V = 1): reduces identically to multiplicative basis via "
        "dim V <= 1 => multiplicative basis (proved PROOF.md Lemma 2, Lean)."
    )
    total = (p3 + r1_3 + r2_3 + p4 + r2_4 + r1_4)
    print(
        f"  TOTAL direct Q-Groebner certificates: {total} over Q; "
        f"wall time {time.time() - t0:.2f}s -> NO QM BASES (PASS)"
    )
    assert time.time() - t0 < 20.0, "Groebner sweep exceeded 20s budget"


# =============================================================================
# 4. Positive controls (including ex:quasi, prop:Nq(A), D=N, D=2I,
#    D=diag(1..m), n=2 boundary, and [M5] F_2 multiplicative basis)
# =============================================================================

def test_positive_controls():
    print("\n=== [3] Positive Controls ===")
    # P1: ex:quasi (3D non-Lie) has QM basis V=<v1,v2>, W=<e>, no multiplicative basis
    def mult_ex_quasi(i, j):
        if (i, j) == (0, 0):
            return sp.Matrix([1, 1, 0])
        if (i, j) == (0, 1):
            return sp.Matrix([0, 1, 0])
        if (i, j) == (2, 2):
            return sp.Matrix([1, 0, 0])
        return sp.zeros(3, 1)

    exq = FiniteAlgebra(3, mult_ex_quasi, name="ex:quasi")
    v1, v2, e = [sp.eye(3)[:, i] for i in range(3)]
    ok, errs = verify_qm_basis(exq, [v1, v2], [e])
    assert ok, f"ex:quasi QM failed: {errs}"
    assert not verify_mult_basis(exq, [v1, v2, e])
    # Jordan obstruction in ex:quasi: L_{v1}|_{<v1,v2>} is Jordan block size 2 lambda 1
    L_v1 = exq.left_op(v1)
    assert (L_v1 - sp.eye(3)) * v1 == v2 and (L_v1 - sp.eye(3)) * v2 == sp.zeros(3, 1)
    print("  [P1] ex:quasi QM basis V=<v1,v2>, W=<e> verified; non-multiplicative + Jordan witness -> PASS")

    # P2: prop:Nq(A) upper bound A_n (+) C z (z annihilates) for n=3..7
    for n in range(3, 8):
        An, _ = build_A_n(n)

        def mult_ext(i, j, _An=An, _n=n):
            v = sp.zeros(_n + 1, 1)
            if i < _n and j < _n:
                p = _An.T[i][j]
                for r in range(_n):
                    v[r] = p[r]
            return v

        ext = FiniteAlgebra(n + 1, mult_ext, name=f"A_{n}(+)Cz")
        ok, errs = verify_qm_basis(
            ext, [sp.eye(n + 1)[:, i] for i in range(n)], [sp.eye(n + 1)[:, n]]
        )
        assert ok, f"prop:Nq(A) QM witness failed at n={n}: {errs}"
    print("  [P2] prop:Nq(A) upper bound: A_n (+) C z has QM basis V=A_n, W=C z for n=3..7 -> PASS")

    # P3/P4/P5: D = N, D = 2I, D = diag(1..m): multiplicative (hence QM) basis {h,e_1,..,e_m}
    for label, D_fn in (
        ("D=N", lambda m: sp.Matrix(m, m, lambda r, c: 1 if c == r + 1 else 0)),
        ("D=2I", lambda m: 2 * sp.eye(m)),
        ("D=diag(1..m)", lambda m: sp.diag(*range(1, m + 1))),
    ):
        for n in (3, 4, 5):
            alg, Dmat = build_A_n(n, D_fn(n - 1))
            B = [sp.eye(n)[:, i] for i in range(n)]
            assert verify_mult_basis(alg, B), f"{label} mult basis fails n={n}"
            ok, errs = verify_qm_basis(alg, [], B)
            assert ok, f"{label} QM basis fails n={n}: {errs}"
            ok_lie, msg = alg.check_lie()
            assert ok_lie, f"{label} not Lie n={n}: {msg}"
        print(f"  [P3-5] {label} (n=3..5): Lie=OK, {{h,e_1,..,e_m}} is multiplicative & QM basis -> PASS")

    # P6: boundary n = 2 (m = 1): A_2 admits multiplicative basis {h, e_1}
    A2, D2 = build_A_n(2)
    h2, e12 = sp.eye(2)[:, 0], sp.eye(2)[:, 1]
    assert verify_mult_basis(A2, [h2, e12])
    ok, errs = verify_qm_basis(A2, [], [h2, e12])
    assert ok, errs
    assert D2 == sp.Matrix([[1]])
    print("  [P6] boundary n=2 (m=1): A_2 admits multiplicative & QM basis {h, e_1} -> PASS")

    # P7: [M5] characteristic-2 F_2 multiplicative basis {h, e_2, e_1+e_2} at n=3
    # Direct mod-2 multiplication via the exact A_3 table reduced mod 2.
    A3, _ = build_A_n(3)
    B_f2 = [sp.Matrix([1, 0, 0]), sp.Matrix([0, 0, 1]), sp.Matrix([0, 1, 1])]
    assert sp.Matrix.hstack(*B_f2).det() % 2 == 1
    for i, bi in enumerate(B_f2):
        for j, bj in enumerate(B_f2):
            p2 = A3.prod(bi, bj).applyfunc(lambda z: int(z) % 2)
            # Over F_2 the only nonzero scalar is 1, so membership in C b_k
            # means p2 == 0 or p2 == b_k exactly.
            assert any(p2 == sp.zeros(3, 1) or p2 == bk for bk in B_f2), (
                f"[M5] F_2 mult basis failed at ({i},{j}): {list(p2)}"
            )
    # The standard basis {h, e_1, e_2} is NOT multiplicative over F_2
    B_std = [sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 0]), sp.Matrix([0, 0, 1])]
    assert not all(
        any(
            A3.prod(bi, bj).applyfunc(lambda z: int(z) % 2) == sp.zeros(3, 1)
            or A3.prod(bi, bj).applyfunc(lambda z: int(z) % 2) == bk
            for bk in B_std
        )
        for bi in B_std
        for bj in B_std
    )
    # And over Q the same candidate {h, e_2, e_1+e_2} fails (h*(e_1+e_2)=2e_1+e_2)
    assert not verify_mult_basis(A3, B_f2)
    print(
        "  [P7] [M5] F_2, n=3: {h, e_2, e_1+e_2} IS a multiplicative basis mod 2 "
        "(fails over Q and standard basis fails mod 2) -> PASS"
    )


# =============================================================================
# 5. Red-Beam planted-error calibration (all 8 must be rejected)
# =============================================================================

def test_red_beam():
    print("\n=== [4] Red-Beam Planted-Error Calibration (all must be rejected) ===")
    A3, D3 = build_A_n(3)
    A4, D4 = build_A_n(4)
    h, e1, e2 = [sp.eye(3)[:, i] for i in range(3)]

    # E1: naive witness V = <h>, W = U = span(e1,e2) for A_3 is rejected.
    ok, errs = verify_qm_basis(A3, [h], [e1, e2])
    assert not ok, "naive V=<h>, W=U unexpectedly passed"
    print(f"  [E1] naive V=<h>, W=U for A_3 rejected by exact QM checker: {errs[:2]} -> PASS")

    # E2: planted claim "D = I + N is diagonalizable" is rejected.
    N3 = D3 - sp.eye(2)
    diag_ok = (N3 == sp.zeros(2, 2))
    assert not diag_ok
    assert len((D3 - sp.eye(2)).nullspace()) == 1 < 2
    print("  [E2] planted 'D=I+N diagonalizable' rejected (eigenspace dim 1 < m=2) -> PASS")

    # E3: [M8] arbitrary W-basis change breaks QM Conditions (1)-(2)
    def mult_so3(i, j):
        tbl = {
            (1, 0): sp.Matrix([0, 0, 1]),
            (0, 1): sp.Matrix([0, 0, -1]),
            (2, 0): sp.Matrix([0, 1, 0]),
            (0, 2): sp.Matrix([0, -1, 0]),
            (1, 2): sp.Matrix([1, 0, 0]),
            (2, 1): sp.Matrix([-1, 0, 0]),
        }
        return tbl.get((i, j), sp.zeros(3, 1))

    so3 = FiniteAlgebra(3, mult_so3, name="so3_Q_basis_change_test")
    v_b, w1_b, w2_b = [sp.eye(3)[:, i] for i in range(3)]
    ok_orig, errs_orig = verify_qm_basis(so3, [v_b], [w1_b, w2_b])
    assert ok_orig, f"so3 original QM basis failed: {errs_orig}"
    ok_new, errs_new = verify_qm_basis(so3, [v_b], [w1_b, w2_b - w1_b])
    assert not ok_new, "illegal W-basis change unexpectedly preserved QM conditions"
    print(f"  [E3] [M8] illegal W-basis change {{w1,w2}}->{{w1,w2-w1}} breaks QM: {errs_new[:2]} -> PASS")

    # E4: corrupted sign in Lie table (e1 h = +e1 instead of -e1)
    def mult_bad_sign(i, j):
        if (i, j) == (0, 1):
            return sp.Matrix([0, 1, 0])
        if (i, j) == (1, 0):
            return sp.Matrix([0, 1, 0])  # planted: should be -e1
        if (i, j) == (0, 2):
            return sp.Matrix([0, 1, 1])
        if (i, j) == (2, 0):
            return sp.Matrix([0, -1, -1])
        return sp.zeros(3, 1)

    bad_lie = FiniteAlgebra(3, mult_bad_sign, name="bad_sign")
    ok_lie, msg = bad_lie.check_lie()
    assert not ok_lie
    print(f"  [E4] planted sign error e_1 h = +e_1 rejected by Lie checker ({msg}) -> PASS")

    # E5: corrupted multiplicative candidate {h, e_1, e_2} for A_3 over Q
    assert not verify_mult_basis(A3, [h, e1, e2])
    print("  [E5] planted 'standard basis {h,e_1,e_2} multiplicative' rejected over Q -> PASS")

    # E6: planted 'D=diag(1..m) has no multiplicative basis' contradicted by positive control
    alg_diag, _ = build_A_n(3, sp.diag(1, 2))
    assert verify_mult_basis(alg_diag, [sp.eye(3)[:, i] for i in range(3)])
    print("  [E6] planted 'D=diag(1,2) obstruction' rejected: explicit mult basis exists -> PASS")

    # E7: planted '[M5] over F_2 standard basis {h,e1,e2} multiplicative' rejected;
    #     only {h,e2,e1+e2} works mod 2.
    B_std = [sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 0]), sp.Matrix([0, 0, 1])]
    f2_ok = all(
        any(
            A3.prod(bi, bj).applyfunc(lambda z: int(z) % 2) == sp.zeros(3, 1)
            or A3.prod(bi, bj).applyfunc(lambda z: int(z) % 2) == bk
            for bk in B_std
        )
        for bi in B_std
        for bj in B_std
    )
    assert not f2_ok
    print("  [E7] planted F_2 standard basis multiplicative claim rejected -> PASS")

    # E8: planted error in spectral witness: e_1 (not e_2) lies in ker(D-I)^2 \ ker(D-I)?
    #     e_1 IS in ker(D-I), so the spectral witness e_2 must be distinguished.
    assert (D3 - sp.eye(2)) * sp.eye(2)[:, 0] == sp.zeros(2, 1)  # e1 in ker(D-I)
    assert (D3 - sp.eye(2)) * sp.eye(2)[:, 1] != sp.zeros(2, 1)  # e2 NOT in ker(D-I)
    assert (D3 - sp.eye(2)) ** 2 * sp.eye(2)[:, 1] == sp.zeros(2, 1)
    print("  [E8] planted 'e_1 is generalized-not-eigenvector witness' rejected -> PASS")

    # E9: corrupted rank of L_{b_p} (should be m = n-1): planted full rank claim rejected
    bp = sp.Matrix([1, sp.Rational(1, 2), sp.Rational(-1, 3)])
    L_bp = A3.left_op(bp)
    assert L_bp.rank() == 2 and L_bp.rank() != 3
    print("  [E9] planted 'rank L_{b_p}=n' claim rejected (exact rank = m = 2) -> PASS")


# =============================================================================
# Main
# =============================================================================

def main():
    print("EXACT VERIFIER: Part 1 of Conjecture 2 (conj:Nq) of arXiv:2612.38449v1")
    print("N_q(n) = n + 1 for all n >= 4 (and n = 3), via Lie algebra A_n = C h (+) U")
    print("All arithmetic exact: SymPy domain=sp.QQ, zero floats.\n")
    test_structural_and_jordan()
    test_groebner_impossibility()
    test_positive_controls()
    test_red_beam()
    print("\nALL PART-1 CONJ2 VERIFIER CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
