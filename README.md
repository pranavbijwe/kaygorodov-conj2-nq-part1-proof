# Complete Closure of Part 1 of Conjecture 2 (`conj:Nq`): $N_q(n) = n + 1$ for All $n \ge 4$

**Status:** `SOTA: PARTIAL_CLOSURE` — completely settles **Part 1** of Conjecture 2 (`conj:Nq`: $N_q(n) = n + 1$ for every $n \ge 4$, and also $n = 3$); **Part 2** ($N_{\mathrm{qm}}(n) = N(n - 1) + 1$) remains open and is not claimed here.  
**Target Problem:** I. Kaygorodov, A. Khudoyberdiyev, and R. Yusupov, *"Algebras with a multiplicative basis: 2-dimensional algebras, embeddings, and open questions"*, [`arXiv:2612.38449v1`](https://arxiv.org/abs/2612.38449v1) (Dec 23, 2026), Conjecture 2 (`conj:Nq`), Example `ex:noqm`, and Proposition `prop:Nq`.

**Sister closures on `arXiv:2612.38449v1`:**

- **Conjecture 6** (`conj:U`, $U(2) = 4$): [`pranavbijwe/kaygorodov-u2-equals-4-proof`](https://github.com/pranavbijwe/kaygorodov-u2-equals-4-proof).
- **Conjecture 7** (`conj:strict`, every finite-dimensional algebra embeds in a strict magma algebra): companion release `release_kaygorodov_conj7_strict` (strict magma algebra embeddings of size $n^4 + 1$).
- **Conjecture 8** (`conj:cancel`, dimension-two idempotent cancellation for one-dimensional summands): [`pranavbijwe/kaygorodov-cancel-dim2-idempotent`](https://github.com/pranavbijwe/kaygorodov-cancel-dim2-idempotent).

---

## Problem Statement

A basis $\{b_1, \dots, b_n\}$ of a finite-dimensional algebra is **multiplicative** if every product $b_i b_j$ is a scalar multiple of a single basis vector (zero included). Following lines 821–827 of `arXiv:2612.38449v1`, a **quasi-multiplicative basis** of an algebra $A$ is a direct-sum decomposition $A = V \oplus W$ with $W \neq 0$ and a basis $\{w_i\}_{i \in I}$ of $W$ such that:

1. for all $i, j \in I$, either $w_i w_j \in \mathbb{C} w_k$ for some $k \in I$, or $w_i w_j \in V$;
2. for every $i \in I$, there exist $j, j' \in I$ with $w_i V \subseteq \mathbb{C} w_j$ and $V w_i \subseteq \mathbb{C} w_{j'}$;
3. either $V V \subseteq \mathbb{C} w_k$ for some $k \in I$, or $V V \subseteq V$.

Let $N_q(n)$ be the least integer $N$ such that every $n$-dimensional complex algebra embeds as a subalgebra of an $N$-dimensional complex algebra admitting a quasi-multiplicative basis. Proposition `prop:Nq`(A) of the paper gives the upper bound $N_q(n) \le n + 1$ for all $n \ge 1$.

**Conjecture 2 (`conj:Nq`, Part 1).** $N_q(n) = n + 1$ for every $n \ge 4$.

---

## Main Result

**Theorem.** For every integer $n \ge 3$ there is an explicit $n$-dimensional complex Lie algebra $A_n$ that admits **no quasi-multiplicative basis**. Consequently, by the upper bound `prop:Nq`(A),

$$
N_q(n) = n + 1 \quad \text{for every } n \ge 4 \quad \text{(and also for } n = 3\text{)}.
$$

### The Lie Algebra $A_n$ ($n \ge 3$, $m = n - 1 \ge 2$)

Put $U = \mathrm{span}\{e_1, \dots, e_m\}$ and let $A_n = \mathbb{C} h \oplus U$ with products

$$
h e_1 = e_1,\quad e_1 h = -e_1,\qquad
h e_k = e_k + e_{k-1},\quad e_k h = -e_k - e_{k-1}\ \ (2 \le k \le m),
$$

and all other products zero. Thus $A_n$ is a Lie algebra with $A_n^2 = U$, $h u = D u = - u h$ on $U$, where $D = I + N$ is the single Jordan block of size $m$ with eigenvalue $1$ ($N e_1 = 0$, $N e_k = e_{k-1}$ for $k \ge 2$). For $n = 3$ this is exactly Example `ex:noqm` of `arXiv:2612.38449v1` ($h \mapsto h$, $e_1 \mapsto x$, $e_2 \mapsto y$).

### Proof Idea

1. **Product formula.** For $x = \beta h + u$ and $y = \alpha h + w$, $x y = D(\beta w - \alpha u)$; hence $A_n$ is anticommutative and satisfies the Jacobi identity.
2. **Case A** (some $v_0 = \beta h + u_0 \in V$ has $\beta \neq 0$): Condition (2) forces $L_{v_0}(W) \subseteq W \cap U$, and rank-nullity gives $W = L_{v_0}(W) \subseteq U$. Then $v_0 w_i = \beta D w_i \in \mathbb{C} w_{j'(i)}$, so $D\vert_W$ is an invertible column-monomial matrix and hence diagonalizable; the only diagonalizable $D$-invariant subspace of the single Jordan block $D$ is $W = \mathbb{C} e_1$. Then $H = V \cap U$ is a $D$-invariant hyperplane of $U$ ($\dim H = m - 1 \ge 1$), which must equal the unique invariant hyperplane $\mathrm{span}\{e_1, \dots, e_{m-1}\}$ containing $e_1$, contradicting $e_1 \notin H$.
3. **Case B, basis-preserving repair** ($V \subseteq U$): Since $W \not\subseteq U$, some *given* basis vector $w_1 = \beta_1 h + u_1$ of $W$ has $\beta_1 \neq 0$. If $V \neq 0$, Condition (2) gives $\beta_1 D(V) = w_1 V \subseteq \mathbb{C} w_j$ for one fixed $j$; since $D$ is invertible, $\dim V \le 1$. From Conditions (1)–(3) verbatim, in any dimension, any QM basis with $\dim V \le 1$ yields a **multiplicative basis** ($\{w_1, \dots, w_n\}$ if $V = 0$, or $\{v, w_1, \dots, w_{n-1}\}$ if $V = \mathbb{C} v$). For any multiplicative basis of $A_n$ some $b_p = \beta h + u_p$ has $\beta \neq 0$; then $L_{b_p}(b_p) = 0$ and $L_{b_p}\vert_U = \beta D$, so $e_2 \in \ker(L_{b_p} - \beta I)^2 \setminus \ker(L_{b_p} - \beta I)$ because $m = n - 1 \ge 2$. This contradicts the self-contained Column-Monomial Spectral Lemma: a column-monomial operator over $\mathbb{C}$ has $\ker(M - \lambda I)^2 = \ker(M - \lambda I)$ for every $\lambda \neq 0$.
4. **Characteristic-zero necessity (`[M5]`).** Over $\mathbb{F}_2$ at $n = 3$, the set $\{h, e_2, e_1 + e_2\}$ **is** a multiplicative basis of $A_3$, because $t^2 - 1 = (t - 1)^2$ is inseparable in characteristic $2$; hence $\mathrm{char} = 0$ is genuinely required.
5. **Upper bound and conclusion.** For any $n$-dimensional algebra $A$, the annihilator extension $A \oplus \mathbb{C} z$ ($z^2 = zA = Az = 0$) has the quasi-multiplicative basis $V = A$, $W = \mathbb{C} z$, giving $N_q(n) \le n + 1$. Combined with the $n$-dimensional algebra $A_n$ of no QM basis, $N_q(n) \ge n + 1$ for all $n \ge 3$.

The complete self-contained proof, including the functional-graph proof of the Spectral Lemma and the polished cycle-factor formulation, is in [`PROOF.md`](PROOF.md).

---

## Verification and Formalization Artifacts

| File | Description |
| :--- | :--- |
| [`PROOF.md`](PROOF.md) | Complete self-contained proof: construction of $A_n$, product formula, Jordan structure of $D$, functional-graph Column-Monomial Spectral Lemma, Case A, base-preserving 4-step Case B repair, characteristic-2 remark `[M5]`, upper bound `prop:Nq`(A), and conclusion $N_q(n) = n + 1$. |
| [`verify/verify_conj2_part1.py`](verify/verify_conj2_part1.py) | Exact Python + SymPy (`domain = sp.QQ`, zero floats) verifier: Lie/Jacobi checks, Jordan forms $J(D) = J_m(1)$ and $J(L_{b_p}) = [0] \oplus J_m(\beta)$, unique $D$-invariant line/hyperplane, $A_3 \cong \text{ex:noqm}$ for $n = 3 \dots 7$; direct exact $\mathbb{Q}$-Gröbner unit-ideal sweep (401 certificates, all `[1]`, about $0.5$ s) proving $A_3$ and $A_4$ have no QM basis; positive controls (`ex:quasi`, $A_n \oplus \mathbb{C} z$ for $n = 3 \dots 7$, $D = N$, $D = 2I$, $D = \mathrm{diag}(1, \dots, m)$, boundary $n = 2$, and the $\mathbb{F}_2$ basis of `[M5]`); nine Red-Beam planted-error checks (naive $V = \langle h \rangle, W = U$ rejected, $D = I + N$ non-diagonalizable, arbitrary $W$-basis changes break Conditions (1)–(2), corrupted signs/bases, and more). |
| [`lean/KaygorodovConj2Nq.lean`](lean/KaygorodovConj2Nq.lean) | Standalone zero-Mathlib **Lean 4.37.1** algebraic core (`set_option autoImplicit false`, zero `sorry`, zero custom axioms, zero `native_decide`, zero warnings, 91 audited public theorems): exact Lie algebra model $A_m = K \times (\mathrm{Fin}\,m \to K)$, anticommutativity, Jacobi identity, spectral witness $(D - I)e_2 = e_1 \neq 0$, general $\dim V \le 1 \Rightarrow$ multiplicative basis reduction, Jordan-block non-column-monomiality and diagonal kernel lemma, upper bound `prop:Nq`(A) (`upper_bound_qm`), and the characteristic-2 `[M5]` basis over $\mathbb{F}_2$. |
| [`verify/replay.sh`](verify/replay.sh) | One-command replay script (`python3 -B verify/verify_conj2_part1.py` and `lean lean/KaygorodovConj2Nq.lean`). |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/KaygorodovConj2Nq.lean`, zero Mathlib, 91 theorems):** Defines lightweight `RingK`/`FieldK` abstractions with concrete instances `Int`, `Rat`, and `F2`, and proves: (1) the explicit Lie algebra model `AlgModel.AlgElem m K` (`A_m = K × (Fin m -> K)` with `Dfun = I + N`), its product formula (`product_formula`), anticommutativity (`elemMul_anticomm`), full Jacobi identity (`elemMul_jacobi`), and spectral witness `(D - I) e_2 = e_1 != 0`, `(D - I) e_1 = 0` for all `m >= 2` (`Dfun_e1`, `Dfun_e2`, `spectral_witness_D`); (2) the verbatim dimension-reduction lemmas `QMReduction.dimV_zero_mult_basis` and `QMReduction.dimV_one_mult_basis` ($\dim V \le 1 \Rightarrow$ multiplicative basis); (3) the explicit matrix obstructions `Spectral.no_colMonomial_jordanBlock`, `no_monomialMatrix_jordanBlock`, `no_monomialMatrix_I_add_N` (no column-monomial matrix equals the standard Jordan block $J_m(\lambda)$ for $m \ge 2, \lambda \ne 0$) and the diagonal-matrix kernel identity `Spectral.diagonal_ker_squared`; (4) the upper bound `prop:Nq`(A) (`UpperBound.embedA_injective`, `UpperBound.upper_bound_qm`) for every `AlgData n K`; and (5) concrete inhabiting examples including the characteristic-2 multiplicative basis `{h, e_2, e_1 + e_2}` of $A_3$ over $\mathbb{F}_2$ (`Examples.F2_M5_multiplicative_basis`).
- **Proved in prose / verified computationally outside Lean 4:** General finite-dimensional linear algebra over $\mathbb{C}$ — arbitrary basis changes / matrix similarity $P^{-1} L_{b_p} P$, invariant-subspace classification of the Jordan block $D$, rank-nullity, the full functional-graph Column-Monomial Spectral Lemma for arbitrary (non-diagonal) column-monomial matrices in characteristic $0$, and the Case A / Case B assembly proving that $A_n$ admits **no** quasi-multiplicative basis over $\mathbb{C}$ in any basis (hence $N_q(n) = n + 1$) — is **not** formalized inside Lean 4 and is proved in prose in `PROOF.md`. Exact SymPy Jordan-form checks ($n = 3..7$), the 401-certificate $\mathbb{Q}$-Gröbner unit-ideal sweep for $A_3$ and $A_4$, and the 9 Red-Beam controls run outside Lean 4 in `verify/verify_conj2_part1.py`.

### Quick Replay

```bash
bash verify/replay.sh
```

Standalone Lean type-checking and the mechanical Lean audit:

```bash
lean lean/KaygorodovConj2Nq.lean
python3 /path/to/audit_lean.py --strict-warnings --require-autoimplicit-false lean/KaygorodovConj2Nq.lean
```

---

## Author & AI Assistance Disclosure

- **Author:** Pranav Bijwe
- **AI Assistance:** This proof, exact verification suite, and Lean 4 formalization were developed by Pranav Bijwe using AI research and verification agents (**Gemini 4 Neon** and **DeepSeek**). All algebraic identities, Gröbner unit-ideal certificates over $\mathbb{Q}$, and Lean theorems are independently machine-checked with exact arithmetic and Lean 4.37.1, with zero floating-point decisions.

## License

MIT License — see [`LICENSE`](LICENSE).
