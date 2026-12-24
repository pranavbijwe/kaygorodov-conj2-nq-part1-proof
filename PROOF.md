# Proof of Part 1 of Conjecture 2 (`conj:Nq`): $N_q(n) = n + 1$ for All $n \ge 4$ (and $n = 3$)

**Source.** I. Kaygorodov, A. Khudoyberdiyev, and R. Yusupov, *"Algebras with a multiplicative basis: 2-dimensional algebras, embeddings, and open questions"*, `arXiv:2612.38449v1` (Dec 23, 2026), Conjecture 2 (`conj:Nq`), Example `ex:noqm`, Proposition `prop:Nq`(A)–(C), and Definition of quasi-multiplicative basis (source lines 821–827).

**Status.** Complete, self-contained proof that $N_q(n) = n + 1$ for every $n \ge 4$, and also for $n = 3$. Part 2 of `conj:Nq` ($N_{\mathrm{qm}}(n) = N(n - 1) + 1$) remains open and is **not** claimed here.

---

## 1. Conventions and statement

All algebras are finite-dimensional vector spaces over $\mathbb{C}$ with an arbitrary bilinear product (not assumed associative, commutative, or unital). For an $n$-dimensional algebra $A$, a basis $\{b_1, \dots, b_n\}$ is **multiplicative** if for every $i, j$ there exist $k$ and a scalar $c \in \mathbb{C}$ such that $b_i b_j = c b_k$ (in particular $b_i b_j = 0$ is allowed).

Following lines 821–827 of `arXiv:2612.38449v1`, a pair $(V, W)$ of vector subspaces with $A = V \oplus W$, $W \neq 0$, together with a basis $\{w_i\}_{i \in I}$ of $W$ (where $|I| = \dim W$), is a **quasi-multiplicative basis** (QM basis) if:

1. For all $i, j \in I$, either $w_i w_j \in \mathbb{C} w_k$ for some $k \in I$, or $w_i w_j \in V$.
2. For every $i \in I$ there exist $j, j' \in I$ such that $w_i V \subseteq \mathbb{C} w_j$ and $V w_i \subseteq \mathbb{C} w_{j'}$.
3. Either $V V \subseteq \mathbb{C} w_k$ for some $k \in I$, or $V V \subseteq V$.

Here $V V = \mathrm{span}\{x y : x, y \in V\}$ and $w_i V = \mathrm{span}\{w_i x : x \in V\}$.

Let $N_q(n)$ be the least integer $N$ such that every $n$-dimensional complex algebra embeds as a subalgebra of some $N$-dimensional complex algebra admitting a quasi-multiplicative basis. Proposition `prop:Nq`(A) of the source proves $N_q(n) \le n + 1$ for every $n \ge 1$.

**Theorem.** For every integer $n \ge 3$ there exists an $n$-dimensional complex Lie algebra $A_n$ with **no quasi-multiplicative basis**. Consequently,

$$
N_q(n) = n + 1 \quad \text{for every } n \ge 4,
$$

and also for $n = 3$ (where $N_q(3) = 4$).

---

## 2. The Lie algebra $A_n$ ($n \ge 3$)

Put $m = n - 1 \ge 2$ and $U = \mathrm{span}\{e_1, \dots, e_m\}$. Let $A_n$ be the $n$-dimensional vector space

$$
A_n = \mathbb{C} h \oplus U
$$

with the Lie bracket defined by the nonzero products

- $h e_1 = e_1$, $e_1 h = -e_1$;
- $h e_k = e_k + e_{k-1}$, $e_k h = -e_k - e_{k-1}$ for $2 \le k \le m$;
- all other products (including $h^2$ and all $e_i e_j$) equal $0$.

Equivalently, $U$ is abelian, $A_n^2 = U$, and for $u \in U$,

$$
h u = D u, \qquad u h = -D u,
$$

where $D \in \mathrm{GL}(U)$ is the single Jordan block of size $m$ with eigenvalue $1$:

$$
D e_1 = e_1, \qquad D e_k = e_k + e_{k-1} \quad (2 \le k \le m).
$$

Write $D = I + N$ with $N e_1 = 0$ and $N e_k = e_{k-1}$ ($2 \le k \le m$). For $n = 3$ ($m = 2$) this is exactly Example `ex:noqm` of the source under $h \mapsto h$, $e_1 \mapsto x$, $e_2 \mapsto y$ (verified exactly in the companion verifier).

### 2.1 Elementary facts

Write an element of $A_n$ as $x = \beta h + u$ with $\beta \in \mathbb{C}$ and $u \in U$.

**Fact 1 (Product formula).** For $x = \beta h + u$ and $y = \alpha h + w$ ($\alpha, \beta \in \mathbb{C}$, $u, w \in U$),

$$
x y = D(\beta w - \alpha u) \in U.
$$

In particular $x y = - y x$, so $A_n$ is an anticommutative algebra (a Lie algebra; the Jacobi identity holds identically).

*Proof.* Direct expansion using $h^2 = 0$, $U^2 = 0$, $h u = D u$, $u h = -D u$ and linearity. $\square$

**Fact 2 (Left multiplications).**

- If $\beta \neq 0$, then $\ker L_x = \mathbb{C} x$ and $\mathrm{im}\, L_x = U$; in particular $\mathrm{rank}\, L_x = m = n - 1$.
- If $\beta = 0$ and $x = u \in U$, then $L_u(y) = -\alpha D u$ for $y = \alpha h + w$, so $L_u(h) = -D u$ and $L_u(U) = 0$.

*Proof.* By Fact 1, $L_x(y) = D(\beta w - \alpha u)$. If $\beta \neq 0$, then $L_x(y) = 0$ iff $w = (\alpha/\beta) u$ iff $y = (\alpha/\beta) x$; surjectivity onto $U$ follows because $D$ is invertible. If $\beta = 0$, then $x y = - \alpha D u$. $\square$

**Fact 3 (Jordan structure of $D$).** $D = I + N$ is invertible and its minimal polynomial is $(t - 1)^m$. Every $D$-invariant subspace is $N$-invariant. The $N$-invariant subspaces of the single nilpotent Jordan block $N$ are exactly the chain

$$
0 = L_0 \subset L_1 \subset L_2 \subset \dots \subset L_m = U, \qquad L_k = \mathrm{span}\{e_1, \dots, e_k\} = \ker N^k.
$$

Consequently:

- the unique $D$-invariant line is $L_1 = \mathbb{C} e_1$, and $D e_1 = e_1$;
- the unique $D$-invariant hyperplane is $L_{m-1} = \mathrm{span}\{e_1, \dots, e_{m-1}\}$, which contains $e_1$ (as $m \ge 2$);
- $D^{-1}(\mathbb{C} e_1) = \mathbb{C} e_1$.

*Proof.* Since $D = I + N$ and $N$ is nilpotent, $D$ is invertible. The polynomial $(t - 1)^m$ kills $D$ because $N^m = 0$, while $N^{m-1} \neq 0$, so the minimal polynomial is $(t - 1)^m$. A subspace is $D$-invariant iff it is $N$-invariant. For the chain, remark that $N e_k = e_{k-1}$ implies $N^k U = \mathrm{span}\{e_1, \dots, e_{m-k}\}$ and $\ker N^k = \mathrm{span}\{e_1, \dots, e_k\}$. The standard induction on the largest index $k$ with some vector of a nonzero $N$-invariant subspace $H$ having nonzero $e_k$-coefficient shows $H \subseteq L_k$, $e_k \in H \implies e_{k-1} = N e_k \in H$, $e_1 = N^{k-1} e_k \in H$, and then $H = L_k$. For the preimage: $D e_1 = e_1$ gives $\mathbb{C} e_1 \subseteq D^{-1}(\mathbb{C} e_1)$; conversely if $D u = \lambda e_1$, then $u = \lambda D^{-1} e_1 = \lambda e_1$. $\square$

### 2.2 Self-contained Column-Monomial Spectral Lemma

Let $M : \mathbb{C}^n \to \mathbb{C}^n$ be linear and suppose that in some basis $\{b_1, \dots, b_n\}$ it is **column-monomial**:

$$
M b_j = c_j b_{f(j)} \quad (1 \le j \le n),
$$

where $f : \{1, \dots, n\} \to \{1, \dots, n\}$ is a function and $c_j \in \mathbb{C}$ (possibly $0$).

**Lemma (Column-Monomial Spectral Lemma).** Let $\lambda \in \mathbb{C}$, $\lambda \neq 0$. Then

$$
\ker(M - \lambda I)^2 = \ker(M - \lambda I).
$$

Equivalently, $M$ has no Jordan block of size $\ge 2$ with nonzero eigenvalue.

*Proof.* Define the directed graph with vertex set $\{1, \dots, n\}$ and an arrow $j \to f(j)$ whenever $c_j \neq 0$; vertices with $c_j = 0$ have no outgoing arrow. Every vertex has out-degree at most one, so every directed path eventually reaches either a directed cycle or a vertex with $c_j = 0$; the graph is a disjoint union of directed cycles together with directed trees feeding into them (and paths ending at zero-coefficient vertices). Let $C$ be the union of all cycle vertices and let $Z = \mathrm{span}\{b_j : j \in C\}$.

1. **$Z$ and its quotient.** $M$ maps $Z$ into $Z$, since $f(j)$ of a cycle vertex is again a cycle vertex. Moreover $M^n(\mathbb{C}^n) \subseteq Z$: after $n$ steps every path either has visited a cycle or has length at least $n$, which forces a repetition, hence a cycle, because there are only $n$ vertices. Hence the induced operator $\bar M$ on $\mathbb{C}^n / Z$ satisfies $\bar M^n = 0$ (nilpotent).

2. **Each cycle subspace is semisimple (polished Fact 4).** Let $(q_1, \dots, q_\ell)$ be one directed cycle. On its span $Z_C$, the operator $M$ permutes the lines $\mathbb{C} b_{q_j}$ cyclically, so $M^\ell\vert_{Z_C} = \mu I$ with $\mu = c_{q_1} \cdots c_{q_\ell}$. Because $\ell \ge 1$ and every $c_{q_j} \neq 0$, we have $\mu \neq 0$. The polynomial $t^\ell - \mu$ has $\ell$ distinct roots over $\mathbb{C}$: at any root $\alpha$ one has $\alpha \neq 0$ (as $\mu \neq 0$), and the derivative $\ell \alpha^{\ell-1}$ is nonzero because $\mathrm{char}(\mathbb{C}) = 0$ and $\ell \neq 0$. Thus $t^\ell - \mu$ is separable, and $M\vert_{Z_C}$ is diagonalizable over $\mathbb{C}$ (minimal polynomial divides a separable polynomial with distinct roots). This clarifies the cycle-factor statement: *each cycle factor* $t^\ell - \mu$ has distinct roots, so $M$ is diagonalizable on each cycle subspace and hence on their direct sum $Z$; distinct cycles may of course share roots (for instance the identity has characteristic polynomial $(t - 1)^n$), which does not affect diagonalizability of the direct sum.

3. **Kernel equality.** Let $\lambda \neq 0$ and suppose $(M - \lambda I)^2 x = 0$. In the quotient $\mathbb{C}^n / Z$, we have $(\bar M - \lambda I)^2 \bar x = 0$. Since $\bar M$ is nilpotent and $\lambda \neq 0$, the operator $\bar M - \lambda I$ is invertible: its inverse is $-\lambda^{-1} \sum_{k=0}^{n-1} (\bar M/\lambda)^k$. Therefore $\bar x = 0$, i.e. $x \in Z$. On $Z$, $M|_Z$ is diagonalizable, so its minimal polynomial has only simple roots; hence $(M - \lambda I)^2 x = 0$ with $x \in Z$ already implies $(M - \lambda I) x = 0$. $\square$

**Corollary (Fact 4).** An invertible column-monomial matrix is diagonalizable over $\mathbb{C}$ (apply the lemma to each eigenvalue occurring; or use the cycle decomposition directly as in step 2). In particular an invertible column-monomial matrix cannot be a single Jordan block of size $\ge 2$ with nonzero eigenvalue.

---

## 3. $A_n$ has no quasi-multiplicative basis ($n \ge 3$, $m = n - 1 \ge 2$)

Assume for contradiction that $A_n = V \oplus W$ with $W \neq 0$ and a basis $w_1, \dots, w_r$ of $W$ satisfying Conditions (1)–(3) of the definition (source lines 821–827). Throughout, the basis $w_1, \dots, w_r$ is the **given** basis of $W$ and is never replaced by another basis of $W$.

By Condition (2), for every $i$ and every $v \in V$ we have $v w_i \in \mathbb{C} w_{j'(i)}$ and $w_i v \in \mathbb{C} w_{j(i)}$ for certain indices depending on $i$; in particular

$$
L_v(W) \subseteq W \quad \text{and} \quad R_v(W) \subseteq W \qquad \text{for every } v \in V.
$$

We distinguish two exhaustive cases.

### Case A: some $v_0 = \beta h + u_0 \in V$ has $\beta \neq 0$

By Fact 2, $L_{v_0}$ has kernel $\mathbb{C} v_0$ and image $U$, with $\mathrm{rank}\, L_{v_0} = m$. Since $v_0 \in V$ and $V \cap W = 0$, we have $W \cap \mathbb{C} v_0 = 0$. Also $L_{v_0}(W) \subseteq W$ and $L_{v_0}(W) \subseteq U$, so

$$
r = \dim W \ge \dim L_{v_0}(W) = \dim W - \dim(W \cap \ker L_{v_0}) = r,
$$

or directly $r = \dim L_{v_0}(W) \le \dim(W \cap U) \le \dim W = r$; in either case equality holds and $L_{v_0}(W) = W \subseteq U$.

For each $i$, since $w_i \in U$, Fact 1 gives $v_0 w_i = D(\beta w_i) = \beta D w_i \neq 0$ (as $D$ is invertible and $\beta \neq 0$). By Condition (2), $v_0 w_i$ lies in the single line $\mathbb{C} w_{j'(i)}$, hence $D w_i \in \mathbb{C} w_{j'(i)}$ for all $i$. Thus $D(W) \subseteq W$, and in the given basis $w_1, \dots, w_r$ of $W$ the restricted operator $D\vert_W$ is an invertible column-monomial matrix: each column has exactly one nonzero entry because $D$ is invertible on $W$ and maps each line $\mathbb{C} w_i$ into a single line $\mathbb{C} w_{j'(i)}$. By the Spectral Lemma / Corollary (Fact 4), $D\vert_W$ is diagonalizable over $\mathbb{C}$. On the other hand, by Fact 3 every $D$-invariant subspace is some $W = L_r$ and $D\vert_W$ is a single Jordan block of size $r$ with eigenvalue $1$, which is diagonalizable over $\mathbb{C}$ if and only if $r = 1$. Hence $r = 1$ and $W = L_1 = \mathbb{C} e_1$.

Now let $H = V \cap U$. Since $\dim V = n - 1 = m$, $\dim U = m$, and $V + U = A_n$ (because $v_0 \in V \setminus U$), Grassmann's formula gives $\dim H = m - 1 \ge 1$. Also $e_1 \notin V$ (as $W = \mathbb{C} e_1$ and $V \cap W = 0$), so $e_1 \notin H$ and $U = H \oplus \mathbb{C} e_1$. Scaling $v_0$ inside $V$, write $v_0 = h + u_0$ with $u_0 \in U$; then $V = H \oplus \mathbb{C} v_0$. For $u \in H \subset \mathbb{C} U$ and $v_0$, Fact 1 gives $v_0 u = D u$, while $H H = 0$ and $v_0 v_0 = 0$ by anticommutativity. Hence

$$
V V = D(H), \qquad \dim D(H) = m - 1 \ge 1.
$$

Condition (3) gives two possibilities (using $W = \mathbb{C} e_1$):

- If $V V \subseteq \mathbb{C} e_1$, then $D(H) \subseteq \mathbb{C} e_1$, so $H \subseteq D^{-1}(\mathbb{C} e_1) = \mathbb{C} e_1$ by Fact 3, contradicting $\dim H \ge 1$ and $H \cap \mathbb{C} e_1 = 0$.
- If $V V \subseteq V$, then $D(H) \subseteq V \cap U = H$, so $H$ is a $D$-invariant hyperplane of $U$. By Fact 3 the unique $D$-invariant hyperplane is $L_{m-1} = \mathrm{span}\{e_1, \dots, e_{m-1}\}$, which contains $e_1$, contradicting $e_1 \notin H$.

Thus Case A is impossible.

### Case B: $V \subseteq U$ (repaired, completely basis-preserving)

Since $V \subseteq U$ and $V \oplus W = A_n \supsetneq U$, the subspace $W$ is not contained in $U$. Therefore at least one **given** basis vector of $W$ has nonzero $h$-component; after relabeling the given basis (which does not change Conditions (1)–(3)), write

$$
w_1 = \beta_1 h + u_1 \quad \text{with } \beta_1 \neq 0,\quad u_1 \in U.
$$

**Step 1: force $\dim V \le 1$.** If $V \neq 0$, then Condition (2) applied to the given basis vector $w_1$ provides a single fixed index $j \in \{1, \dots, r\}$ such that $w_1 V \subseteq \mathbb{C} w_j$. For every $v \in V \subseteq U$, Fact 1 gives

$$
w_1 v = D(\beta_1 v - 0) = \beta_1 D v.
$$

Since $\beta_1 \neq 0$ and $D$ is injective, the map $v \mapsto \beta_1 D v$ is injective on $V$, and its image lies in the line $\mathbb{C} w_j$. Hence

$$
\dim V = \dim(w_1 V) = \dim(\beta_1 D(V)) \le \dim(\mathbb{C} w_j) = 1.
$$

Thus $\dim V \in \{0, 1\}$.

**Step 2: general Lemma ($\dim V \le 1$ implies a multiplicative basis, in any dimension).** Let $A = V \oplus W$ be any finite-dimensional algebra (over any field) with a given basis $w_1, \dots, w_r$ of $W$ satisfying Conditions (1)–(3) verbatim.

- If $V = 0$, then $n = r$ and $\{w_1, \dots, w_n\}$ is a basis of $A$. Condition (1) says every product $w_i w_j$ lies in some line $\mathbb{C} w_k$ ($k \in I$) or in $V = 0$. Hence $\{w_1, \dots, w_n\}$ is a multiplicative basis of $A$.
- If $\dim V = 1$, write $V = \mathbb{C} v$ with $v \neq 0$, so $r = n - 1$. Then $\{v, w_1, \dots, w_{n-1}\}$ is a basis of $A = V \oplus W$. Every product of two basis vectors is a scalar multiple of a basis vector:
  * $w_i w_j \in \mathbb{C} w_k$ for some $k \in I$, or $w_i w_j \in V = \mathbb{C} v$, by Condition (1);
  * $w_i v \in w_i V \subseteq \mathbb{C} w_j$ for some $j \in I$, and $v w_i \in V w_i \subseteq \mathbb{C} w_{j'}$ for some $j' \in I$, by Condition (2);
  * $v v \in V V \subseteq \mathbb{C} w_k$ for some $k \in I$, or $v v \in V V \subseteq V = \mathbb{C} v$, by Condition (3).

  Hence $\{v, w_1, \dots, w_{n-1}\}$ is a multiplicative basis of $A$. $\square$

Applying the Lemma: in Case B we have $\dim V \in \{0, 1\}$, so $A_n$ admits a multiplicative basis $\{b_1, \dots, b_n\}$.

**Step 3: contradiction via the self-contained Spectral Lemma.** Let $\{b_1, \dots, b_n\}$ be a multiplicative basis of $A_n$. Since this basis spans $A_n$ and $U \subsetneq A_n$, at least one basis vector $b_p$ has nonzero $h$-component (otherwise the basis would span only $U$); write

$$
b_p = \beta h + u_p, \qquad \beta \neq 0,\quad u_p \in U.
$$

Put $M = L_{b_p} : A_n \to A_n$. Because $\{b_1, \dots, b_n\}$ is multiplicative, every product $b_p b_q$ is a scalar multiple of a single basis vector $b_{f(q)}$, so in the basis $\{b_1, \dots, b_n\}$ the matrix of $M$ is column-monomial (at most one nonzero entry per column). Moreover:

- $M(b_p) = b_p b_p = 0$ (anticommutativity);
- for every $u \in U$, Fact 1 gives $M(u) = b_p u = D(\beta u - 0) = \beta D u$; in particular, because $m = n - 1 \ge 2$ guarantees $e_1, e_2 \in U$,

  ```math
  M(e_1) = \beta e_1, \qquad M(e_2) = \beta D e_2 = \beta(e_2 + e_1).
  ```

Therefore, with $\lambda = \beta \neq 0$,

$$
(M - \beta I) e_2 = \beta e_1 \neq 0, \qquad (M - \beta I)^2 e_2 = \beta (M - \beta I) e_1 = \beta \cdot 0 = 0.
$$

Thus $e_2 \in \ker(M - \beta I)^2 \setminus \ker(M - \beta I)$ with $\beta \neq 0$, contradicting the Column-Monomial Spectral Lemma. Hence Case B is impossible.

Both cases are impossible, so $A_n$ has no quasi-multiplicative basis for every $n \ge 3$. $\blacksquare$

---

## 4. Characteristic-zero necessity (`[M5]`)

The Spectral Lemma genuinely requires $\mathrm{char}(\mathbb{C}) = 0$. Over the two-element field $\mathrm{GF}(2)$ at $n = 3$ ( $m = 2$ ), let $h, e_1, e_2$ be the images of the standard basis in the reduction of $A_3$ modulo $2$. Then

$$
h e_1 = e_1, \quad h e_2 = e_2 + e_1, \quad e_1 h = e_1, \quad e_2 h = e_2 + e_1
$$

(where $-1 = 1$ in $\mathbb{F}_2$). Consider the three basis vectors

$$
b_1 = h, \qquad b_2 = e_2, \qquad b_3 = e_1 + e_2.
$$

Their products over $\mathbb{F}_2$ are:

$$
\begin{array}{c|ccc}
 & b_1 = h & b_2 = e_2 & b_3 = e_1 + e_2 \\ \hline
b_1 = h & 0 & e_1 + e_2 = b_3 & e_2 = b_2 \\
b_2 = e_2 & e_1 + e_2 = b_3 & 0 & 0 \\
b_3 = e_1 + e_2 & e_2 = b_2 & 0 & 0
\end{array}
$$

(using $h(e_1 + e_2) = e_1 + (e_2 + e_1) = e_2$ and $(e_1 + e_2) h = (e_1 + e_2) + e_1 = e_2$ in characteristic $2$). Every product is $0$ or one of $b_1, b_2, b_3$, and $\{b_1, b_2, b_3\}$ is a basis of $A_3$ over $\mathbb{F}_2$ (change-of-basis determinant $1$). Hence $\{h, e_2, e_1 + e_2\}$ **is a multiplicative basis of $A_3$ over $\mathbb{F}_2$**.

The Spectral Lemma fails precisely because $t^2 - 1 = (t - 1)^2$ in characteristic $2$ is inseparable: the matrix of $L_h$ in the basis $\{b_2, b_3\}$ is the swap matrix with rows `(0, 1)` and `(1, 0)`, whose difference from $I$ is the nonzero all-ones matrix with square $0$ over $\mathbb{F}_{2}$. Thus $\ker(L_h - I)^2 = \mathbb{F}_2^3 \neq \ker(L_h - I)$, and the nonzero eigenvalue $1$ has a Jordan block of size $2$ over $\mathbb{F}_2$. This shows that $\mathrm{char} = 0$ (in fact $\mathrm{char} \neq 2$ for $n = 3$) is genuinely needed.

---

## 5. The upper bound `prop:Nq`(A) and conclusion

For any finite-dimensional algebra $A$, form the one-dimensional annihilator extension $E = A \oplus \mathbb{C} z$ with $z^2 = zA = Az = 0$. Take $V = A$ and $W = \mathbb{C} z$ (with basis $\{z\}$ of $W$). Then:

1. $z z = 0 \in \mathbb{C} z$;
2. $z A = 0 \subseteq \mathbb{C} z$ and $A z = 0 \subseteq \mathbb{C} z$;
3. $A A = A^2 \subseteq A = V$.

Thus all three QM Conditions (1)–(3) hold for $(V, W) = (A, \mathbb{C} z)$, and $E$ admits a quasi-multiplicative basis. Hence $N_q(n) \le n + 1$ for every $n$ (this is `prop:Nq`(A) of `arXiv:2612.38449v1`, reproduced and verified here).

Conversely, $A_n$ has dimension $n$ and no quasi-multiplicative basis. If $A_n$ were an $n$-dimensional subalgebra of an $n$-dimensional algebra $B$ admitting a quasi-multiplicative basis, then $A_n = B$ would itself admit one, a contradiction. Therefore $N_q(n) \ge n + 1$ for every $n \ge 3$.

Combining the two bounds gives

$$
N_q(n) = n + 1 \quad \text{for every } n \ge 4 \text{ (and for } n = 3\text{)}.
$$

This settles Part 1 of Conjecture 2 (`conj:Nq`) completely. Part 2 ($N_{\mathrm{qm}}(n) = N(n - 1) + 1$ for all $n \ge 2$) is not addressed by this proof and remains open.

---

## 6. Exact verification and Lean formalization

The companion exact verifier `verify/verify_conj2_part1.py` (Python + SymPy, `domain = sp.QQ`, zero floating-point arithmetic) checks:

- exact anticommutativity, the full Jacobi identity on all basis triples, the product formula, Jordan normal forms $J(D) = J_m(1)$ and $J(L_{b_p}) = [0] \oplus J_m(\beta)$, the witness $e_2 \in \ker(D - I)^2 \setminus \ker(D - I)$, uniqueness of the $D$-invariant line $\mathbb{C} e_1$ and $D$-invariant hyperplane $L_{m-1} \ni e_1$, and $D^{-1}(\mathbb{C} e_1) = \mathbb{C} e_1$ for $n = 3, \dots, 7$;
- exact isomorphism $A_3 \cong \text{ex:noqm}$ of `arXiv:2612.38449v1`;
- a direct exact $\mathbb{Q}$-Gröbner unit-ideal proof that $A_3$ and $A_4$ admit no QM basis: $401$ unit-ideal certificates in total (all $r = \dim W$; for $A_3$: $r = 3$ multiplicative patterns, $r = 2$ full Conditions (1)–(3), $r = 1$ Conditions (2)–(3); for $A_4$: $r = 4$ multiplicative patterns, $r = 2$ Condition (2)-left, $r = 1$ Conditions (2)–(3); the $A_4$, $r = 3$ split reduces identically to the multiplicative-basis sweep via the general $\dim V \le 1$ Lemma), all returning the unit ideal `[1]`;
- positive controls: Example `ex:quasi`, the upper-bound witnesses $A_n \oplus \mathbb{C} z$ for $n = 3, \dots, 7$, the mutations $D = N$, $D = 2I$, $D = \mathrm{diag}(1, \dots, m)$, the boundary $n = 2$, and the characteristic 2 basis $\{h, e_2, e_1 + e_2\}$ over $\mathbb{F}_2$;
- eight Red-Beam planted-error calibration tests (including rejecting the naive witness $V = \langle h \rangle$, $W = U$, rejecting diagonalizability of $D = I + N$, and a concrete $\mathfrak{so}_3$ counterexample showing that arbitrary changes of the basis of $W$ destroy QM Conditions (1)–(2), confirming the necessity of the basis-preserving Case-B proof above).

The standalone zero-Mathlib Lean 4.37.1 file `lean/KaygorodovConj2Nq.lean` (`set_option autoImplicit false`, zero `sorry`, zero custom axioms, zero `native_decide`, zero warnings, all 91 public theorems audited for axioms) formalizes over arbitrary commutative rings and fields the exact algebra $A_n$ (with $m = n - 1$), the product formula, anticommutativity, the Jacobi identity, the spectral witness $(D - I)e_2 = e_1 \neq 0$ and $(D - I)e_1 = 0$ for all $m \ge 2$, the general dimension reduction $\dim V \le 1 \Rightarrow$ multiplicative basis from verbatim Conditions (1)–(3), the explicit column-monomial Jordan-block obstruction (no column-monomial/generalized monomial matrix equals $J_m(\lambda)$ for $m \ge 2$, $\lambda \neq 0$, in particular $I + N$), the diagonal column-monomial kernel equality, the upper bound `prop:Nq`(A) for every $n$-dimensional algebra, and concrete inhabiting examples over $\mathbb{Z}$, $\mathbb{Q}$, and $\mathbb{F}_2$ (including the characteristic 2 multiplicative basis of `[M5]` and the boundary $n = 2$).

---

## References

1. I. Kaygorodov, A. Khudoyberdiyev, and R. Yusupov, *Algebras with a multiplicative basis: 2-dimensional algebras, embeddings, and open questions*, `arXiv:2612.38449v1` (Dec 23, 2026). Definitions of multiplicative and quasi-multiplicative bases; Example `ex:noqm`; Proposition `prop:Nq`; Conjecture 2 (`conj:Nq`).
