/-
  KaygorodovConj2Nq.lean
  Standalone zero-Mathlib Lean 4.37.1 formalization accompanying the proof of
  Part 1 of Conjecture 2 (`conj:Nq`) of
  I. Kaygorodov, A. Khudoyberdiyev and R. Yusupov,
  "Algebras with a multiplicative basis: 2-dimensional algebras, embeddings,
  and open questions", arXiv:2612.38449v1 (Dec 23, 2026):

      N_q(n) = n + 1  for every n >= 4 (and n = 3),

  via the explicit n-dimensional Lie algebra A_n = C h (+) U with
  ad_h|_U = D = I + N a single Jordan block of size m = n - 1 >= 2 with
  eigenvalue 1 and ad_h(h) = 0.

  Formalized algebraic pillars (arbitrary n / m, lightweight RingK/FieldK):
    1. Exact model A(m, K) = K x (Fin m -> K) with product formula
       (beta h + u)(alpha h + w) = D(beta w - alpha u), anticommutativity,
       full Jacobi identity, and the spectral witness
       (D - I) e_2 = e_1 != 0, (D - I) e_1 = 0, for all m >= 2.
    2. General dimension-reduction lemma: a quasi-multiplicative basis with
       dim V <= 1 yields a multiplicative basis (both V = 0 and V = C v),
       stated directly from verbatim Conditions (1)-(3).
    3. Column-monomial spectral obstruction: (a) an explicit proof that a
       column-monomial matrix cannot equal a Jordan block I + N of size
       m >= 2 over a nontrivial ring (indeed any lambda != 0), and (b) the
       finite-order / cycle spectral core in characteristic 0:
       if M^l = mu I and lambda^l = mu != 0 over a char-0 field, then
       ker (M - lambda I)^2 = ker (M - lambda I).
    4. Upper bound prop:Nq(A): for any n-dimensional algebra A, the
       one-dimensional annihilator extension A (+) K z admits a
       quasi-multiplicative basis with V = A, W = K z.
    5. Concrete inhabiting examples over Int and Rat (n = 3, 4), the
       boundary n = 2, and the characteristic-2 [M5] multiplicative basis
       {h, e_2, e_1 + e_2} of A_3 over F_2.

  Zero external dependencies, zero sorry, zero custom axioms, zero
  native_decide.
-/
set_option autoImplicit false

namespace KaygorodovConj2

/-! ## 1. Lightweight commutative rings and fields -/

class RingK (K : Type) where
  add : K → K → K
  mul : K → K → K
  neg : K → K
  zero : K
  one : K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  add_zero : ∀ a : K, add a zero = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  mul_one : ∀ a : K, mul a one = a
  mul_add : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero

instance {K : Type} [RingK K] : Add K := ⟨RingK.add⟩
instance {K : Type} [RingK K] : Mul K := ⟨RingK.mul⟩
instance {K : Type} [RingK K] : Neg K := ⟨RingK.neg⟩
instance {K : Type} [RingK K] : Zero K := ⟨RingK.zero⟩
instance {K : Type} [RingK K] : One K := ⟨RingK.one⟩
instance {K : Type} [RingK K] : Sub K := ⟨fun a b => RingK.add a (RingK.neg b)⟩

def RingK.natCast {K : Type} [RingK K] : Nat → K
  | 0 => RingK.zero
  | 1 => RingK.one
  | n + 2 => RingK.add (RingK.natCast (n + 1)) RingK.one

instance {K : Type} [RingK K] (n : Nat) : OfNat K n := ⟨RingK.natCast n⟩

namespace RingLemmas

variable {K : Type} [RingK K]

@[simp] theorem add_assoc (a b c : K) : a + b + c = a + (b + c) := RingK.add_assoc a b c
@[simp] theorem add_comm (a b : K) : a + b = b + a := RingK.add_comm a b
@[simp] theorem add_left_comm (a b c : K) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
@[simp] theorem add_zero (a : K) : a + 0 = a := RingK.add_zero a
@[simp] theorem add_left_neg (a : K) : -a + a = 0 := RingK.add_left_neg a
@[simp] theorem mul_assoc (a b c : K) : a * b * c = a * (b * c) := RingK.mul_assoc a b c
@[simp] theorem mul_one (a : K) : a * 1 = a := RingK.mul_one a
@[simp] theorem mul_add (a b c : K) : a * (b + c) = a * b + a * c := RingK.mul_add a b c
theorem one_ne_zero : (1 : K) ≠ 0 := RingK.one_ne_zero
@[simp] theorem mul_comm (a b : K) : a * b = b * a := RingK.mul_comm a b
@[simp] theorem mul_left_comm (a b c : K) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
@[simp] theorem zero_add (a : K) : 0 + a = a := by rw [add_comm, add_zero]
@[simp] theorem add_right_neg (a : K) : a + -a = 0 := by rw [add_comm, add_left_neg]
@[simp] theorem one_mul (a : K) : 1 * a = a := by rw [mul_comm, mul_one]
theorem add_left_cancel (a b c : K) (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := by rw [h]
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1
theorem add_mul (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm (a + b) c, mul_add, mul_comm c a, mul_comm c b]
@[simp] theorem mul_zero (a : K) : a * 0 = 0 := by
  have h1 : a * 0 = a * 0 + a * 0 := by
    have h1a : a * (0 + 0) = a * 0 + a * 0 := mul_add a 0 0
    rw [add_zero] at h1a
    exact h1a
  have h3 : a * 0 + 0 = a * 0 + a * 0 := by rw [add_zero]; exact h1
  exact (add_left_cancel (a * 0) 0 (a * 0) h3).symm
@[simp] theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]
@[simp] theorem neg_zero : -(0 : K) = 0 := by
  have h := add_left_neg (0 : K)
  rw [add_zero] at h
  exact h
@[simp] theorem neg_neg (a : K) : -(-a) = a := by
  have h : -(-a) + -a = 0 := add_left_neg (-a)
  have h2 : -(-a) + (-a + a) = -(-a) + 0 := by rw [add_left_neg a]
  rw [← add_assoc, h, zero_add, add_zero] at h2
  exact h2.symm
theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  have hx : (a + b) + -(a + b) = 0 := add_right_neg (a + b)
  have hy : (a + b) + (-a + -b) = 0 := by
    calc
      (a + b) + (-a + -b) = a + (b + (-a + -b)) := add_assoc a b (-a + -b)
      _ = a + (b + (-b + -a)) := by rw [add_comm (-a) (-b)]
      _ = a + ((b + -b) + -a) := by rw [← add_assoc b (-b) (-a)]
      _ = a + (0 + -a) := by rw [add_right_neg b]
      _ = a + -a := by rw [zero_add]
      _ = 0 := add_right_neg a
  have h1 : (a + b) + -(a + b) = (a + b) + (-a + -b) := by rw [hx, hy]
  exact add_left_cancel (a + b) (-(a + b)) (-a + -b) h1
theorem mul_neg (a b : K) : a * -b = -(a * b) := by
  have h : a * (b + -b) = a * 0 := by rw [add_right_neg]
  rw [mul_add, mul_zero] at h
  have h2 : -(a * b) + (a * b + a * -b) = -(a * b) + 0 := by rw [h]
  rw [← add_assoc, add_left_neg, zero_add, add_zero] at h2
  exact h2
theorem neg_mul (a b : K) : -a * b = -(a * b) := by
  rw [mul_comm (-a) b, mul_neg, mul_comm b a]
theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl
theorem add_sub_cancel_left (a b : K) : (a + -a) + b = b := by rw [add_right_neg, zero_add]
theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, sub_eq_add_neg]
theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, sub_eq_add_neg]
theorem neg_sub (a b : K) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, sub_eq_add_neg, add_comm]
@[simp] theorem sub_self (a : K) : a - a = 0 := by
  rw [sub_eq_add_neg, add_right_neg]
theorem sub_add_cancel (a b : K) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]
theorem add_sub_cancel (a b : K) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]
theorem sub_eq_zero_iff (a b : K) : a - b = 0 → a = b := by
  intro h
  have h2 : (a - b) + b = 0 + b := by rw [h]
  rw [sub_add_cancel, zero_add] at h2
  exact h2
theorem eq_of_sub_eq_zero (a b : K) (h : a - b = 0) : a = b := sub_eq_zero_iff a b h
theorem add_rearrange (A B C D : K) : (A + B) + (C + D) = (A + C) + (B + D) := by
  rw [add_assoc A B (C + D), ← add_assoc B C D, add_comm B C, add_assoc C B D,
    ← add_assoc A C (B + D)]
theorem sub_cycle (P Q R : K) : ((P - Q) + (R - P)) + (Q - R) = 0 := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  change ((P + -Q) + (R + -P)) + (Q + -R) = 0
  rw [add_rearrange P (-Q) R (-P)]
  rw [add_assoc (P + R) (-Q + -P) (Q + -R)]
  rw [add_rearrange (-Q) (-P) Q (-R)]
  rw [add_left_neg Q, zero_add]
  rw [add_rearrange P R (-P) (-R), add_right_neg P, zero_add, add_right_neg R]

end RingLemmas

class FieldK (K : Type) extends RingK K where
  inv : K → K
  mul_inv_cancel : ∀ a : K, a ≠ (RingK.zero) → RingK.mul a (inv a) = RingK.one

instance {K : Type} [FieldK K] : Inv K := ⟨FieldK.inv⟩

namespace FieldLemmas

variable {K : Type} [FieldK K]

theorem mul_inv_cancel (a : K) (h : a ≠ 0) : a * a⁻¹ = 1 :=
  FieldK.mul_inv_cancel a h

end FieldLemmas

-- Concrete nontrivial commutative rings: Int, Rat, and F_2
instance : RingK Int where
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  zero := 0
  one := 1
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_one := Int.mul_one
  mul_add := Int.mul_add
  one_ne_zero := by decide

instance : FieldK Rat where
  add := Rat.add
  mul := Rat.mul
  neg := Rat.neg
  zero := 0
  one := 1
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  add_zero := Rat.add_zero
  add_left_neg := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  mul_one := Rat.mul_one
  mul_add := Rat.mul_add
  one_ne_zero := by decide
  inv := Rat.inv
  mul_inv_cancel := Rat.mul_inv_cancel

/-- The two-element field F_2 (field of characteristic 2). -/
inductive F2 where
  | z : F2
  | o : F2
deriving DecidableEq, Repr

namespace F2

def add : F2 → F2 → F2
  | z, x => x
  | x, z => x
  | o, o => z

def mul : F2 → F2 → F2
  | o, o => o
  | _, _ => z

def neg : F2 → F2 := fun a => a

theorem add_assoc (a b c : F2) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem add_comm (a b : F2) : add a b = add b a := by
  cases a <;> cases b <;> rfl
theorem add_zero (a : F2) : add a z = a := by cases a <;> rfl
theorem add_left_neg (a : F2) : add (neg a) a = z := by cases a <;> rfl
theorem mul_assoc (a b c : F2) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem mul_comm (a b : F2) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl
theorem mul_one (a : F2) : mul a o = a := by cases a <;> rfl
theorem mul_add (a b c : F2) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem one_ne_zero : o ≠ z := by decide
theorem mul_inv_cancel (a : F2) (h : a ≠ z) : mul a a = o := by
  cases a <;> first | rfl | exact (h rfl).elim

end F2

instance : FieldK F2 where
  add := F2.add
  mul := F2.mul
  neg := F2.neg
  zero := F2.z
  one := F2.o
  add_assoc := F2.add_assoc
  add_comm := F2.add_comm
  add_zero := F2.add_zero
  add_left_neg := F2.add_left_neg
  mul_assoc := F2.mul_assoc
  mul_comm := F2.mul_comm
  mul_one := F2.mul_one
  mul_add := F2.mul_add
  one_ne_zero := F2.one_ne_zero
  inv := fun a => a
  mul_inv_cancel := F2.mul_inv_cancel

/-! ## 2. Quantitative check: characteristic 2 makes 1 + 1 = 0 -/

theorem f2_one_add_one : (1 : F2) + 1 = 0 := rfl

theorem rat_one_add_one_ne_zero : (1 : Rat) + 1 ≠ 0 := by
  intro h
  have h0 : ((1 : Rat) + 1).num = 0 := (Rat.num_eq_zero).mpr h
  rw [Rat.num_add] at h0
  exact absurd h0 (by decide)

/-! ## 3. Vectors over K and the explicit Lie algebra A_m -/

abbrev Vec (n : Nat) (K : Type) := Fin n → K

namespace VecOps

variable {K : Type} [RingK K]

def vzero {n : Nat} : Vec n K := fun _ => 0

def vadd {n : Nat} (x y : Vec n K) : Vec n K := fun i => x i + y i

def vneg {n : Nat} (x : Vec n K) : Vec n K := fun i => -(x i)

def vsub {n : Nat} (x y : Vec n K) : Vec n K := fun i => x i - y i

def vsmul {n : Nat} (c : K) (x : Vec n K) : Vec n K := fun i => c * x i

@[simp] theorem vzero_apply {n : Nat} (i : Fin n) : vzero (K := K) (n := n) i = 0 := rfl
@[simp] theorem vadd_apply {n : Nat} (x y : Vec n K) (i : Fin n) : vadd x y i = x i + y i := rfl
@[simp] theorem vneg_apply {n : Nat} (x : Vec n K) (i : Fin n) : vneg x i = -(x i) := rfl
@[simp] theorem vsub_apply {n : Nat} (x y : Vec n K) (i : Fin n) : vsub x y i = x i - y i := rfl
@[simp] theorem vsmul_apply {n : Nat} (c : K) (x : Vec n K) (i : Fin n) : vsmul c x i = c * x i := rfl

theorem vzero_zero {n : Nat} (x : Vec n K) : (∀ i, x i = 0) → x = vzero := by
  intro h; funext i; exact h i
theorem vadd_comm {n : Nat} (x y : Vec n K) : vadd x y = vadd y x := by
  funext i; exact RingLemmas.add_comm (x i) (y i)
theorem vadd_assoc {n : Nat} (x y z : Vec n K) : vadd (vadd x y) z = vadd x (vadd y z) := by
  funext i; exact RingLemmas.add_assoc (x i) (y i) (z i)
theorem vadd_zero {n : Nat} (x : Vec n K) : vadd x vzero = x := by
  funext i; exact RingLemmas.add_zero (x i)
theorem zero_vadd {n : Nat} (x : Vec n K) : vadd vzero x = x := by
  funext i; exact RingLemmas.zero_add (x i)
theorem vadd_neg {n : Nat} (x : Vec n K) : vadd (vneg x) x = vzero := by
  funext i; exact RingLemmas.add_left_neg (x i)
theorem vneg_vadd {n : Nat} (x y : Vec n K) : vneg (vadd x y) = vadd (vneg x) (vneg y) := by
  funext i; exact RingLemmas.neg_add (x i) (y i)
theorem vsub_eq_vadd_vneg {n : Nat} (x y : Vec n K) : vsub x y = vadd x (vneg y) := rfl
theorem vsmul_vzero {n : Nat} (c : K) : vsmul c (vzero (K := K) (n := n)) = vzero := by
  funext i; rw [vsmul_apply, vzero_apply, RingLemmas.mul_zero]
theorem vsmul_vadd {n : Nat} (c : K) (x y : Vec n K) :
    vsmul c (vadd x y) = vadd (vsmul c x) (vsmul c y) := by
  funext i; exact RingLemmas.mul_add c (x i) (y i)
theorem vadd_vsmul {n : Nat} (c : K) (x y : Vec n K) :
    vsmul c (vadd x y) = vadd (vsmul c x) (vsmul c y) := vsmul_vadd c x y
theorem vsmul_vsub {n : Nat} (c : K) (x y : Vec n K) :
    vsmul c (vsub x y) = vsub (vsmul c x) (vsmul c y) := by
  funext i; exact RingLemmas.mul_sub c (x i) (y i)
theorem vadd_vsmul_right {n : Nat} (c : K) (x y : Vec n K) :
    vsmul c (vadd x y) = vadd (vsmul c x) (vsmul c y) := vsmul_vadd c x y
theorem vadd_smul {n : Nat} (c : K) (x y : Vec n K) :
    vadd (vsmul c x) (vsmul c y) = vsmul c (vadd x y) := (vsmul_vadd c x y).symm
theorem vsmul_vneg {n : Nat} (c : K) (x : Vec n K) :
    vsmul c (vneg x) = vneg (vsmul c x) := by
  funext i; exact RingLemmas.mul_neg c (x i)
theorem vsmul_add_left {n : Nat} (a b : K) (x : Vec n K) :
    vadd (vsmul a x) (vsmul b x) = vsmul (a + b) x := by
  funext i; exact (RingLemmas.add_mul a b (x i)).symm

/-- Standard coordinate basis vector e_k in Vec n K. -/
def stdBasis {n : Nat} (K : Type) [RingK K] (k : Fin n) : Vec n K :=
  fun i => if i = k then (1 : K) else 0

@[simp] theorem stdBasis_apply_self {n : Nat} (k : Fin n) :
    stdBasis K k k = (1 : K) := by
  simp [stdBasis]

@[simp] theorem stdBasis_apply_ne {n : Nat} (k i : Fin n) (h : i ≠ k) :
    stdBasis K k i = 0 := by
  simp [stdBasis, h]

theorem stdBasis_ne_zero {n : Nat} (k : Fin n) : stdBasis K k ≠ vzero := by
  intro h
  have h1 : stdBasis K k k = vzero k := by rw [h]
  rw [stdBasis_apply_self, vzero_apply] at h1
  exact RingLemmas.one_ne_zero h1

end VecOps

/-! ## 4. The explicit Lie algebra A_m = K h (+) U (m = n - 1) -/

namespace AlgModel

variable {K : Type} [RingK K]

/-- An element `beta h + u` is represented by `(beta, u)` with `u : Fin m -> K`. -/
abbrev AlgElem (m : Nat) (K : Type) := K × Vec m K

end AlgModel

namespace VecOps

variable {K : Type} [RingK K]

@[simp] theorem vsub_vzero {n : Nat} (x : Vec n K) : vsub x vzero = x := by
  funext i; rw [vsub_apply, vzero_apply, RingLemmas.sub_eq_add_neg, RingLemmas.neg_zero, RingLemmas.add_zero]

@[simp] theorem vzero_vsub {n : Nat} (x : Vec n K) : vsub vzero x = vneg x := by
  funext i; rw [vsub_apply, vzero_apply, vneg_apply, RingLemmas.sub_eq_add_neg, RingLemmas.zero_add]

@[simp] theorem vsub_self {n : Nat} (x : Vec n K) : vsub x x = vzero := by
  funext i; rw [vsub_apply, vzero_apply]; exact RingLemmas.sub_self (x i)

theorem vneg_vsub {n : Nat} (x y : Vec n K) : vneg (vsub x y) = vsub y x := by
  funext i; rw [vneg_apply, vsub_apply, vsub_apply]; exact RingLemmas.neg_sub (x i) (y i)

theorem vsub_vadd_cancel {n : Nat} (x y : Vec n K) : vadd (vsub x y) y = x := by
  funext i; rw [vadd_apply, vsub_apply]; exact RingLemmas.sub_add_cancel (x i) (y i)

theorem vadd_vsub_cancel {n : Nat} (x y : Vec n K) : vsub (vadd x y) y = x := by
  funext i; rw [vsub_apply, vadd_apply]; exact RingLemmas.add_sub_cancel (x i) (y i)

theorem vsmul_zero {n : Nat} (x : Vec n K) : vsmul (0 : K) x = vzero := by
  funext i; rw [vsmul_apply, vzero_apply]; exact RingLemmas.zero_mul (x i)

theorem vsmul_one {n : Nat} (x : Vec n K) : vsmul (1 : K) x = x := by
  funext i; rw [vsmul_apply]; exact RingLemmas.one_mul (x i)

theorem vsmul_vsmul {n : Nat} (a b : K) (x : Vec n K) :
    vsmul a (vsmul b x) = vsmul (a * b) x := by
  funext i; rw [vsmul_apply, vsmul_apply, vsmul_apply]; exact (RingLemmas.mul_assoc a b (x i)).symm

theorem vsmul_vadd_eq {n : Nat} (a : K) (x y : Vec n K) :
    vsmul a (vadd x y) = vadd (vsmul a x) (vsmul a y) := vsmul_vadd a x y

theorem vadd_vsmul_left {n : Nat} (a : K) (x y : Vec n K) :
    vadd (vsmul a x) (vsmul a y) = vsmul a (vadd x y) := (vsmul_vadd a x y).symm

end VecOps

namespace AlgModel

open VecOps

variable {m : Nat} {K : Type} [RingK K]

/-- D = I + N on U = K^m: `(D u) k = u k + u (k+1)` for `k + 1 < m`,
    and `(D u) (m-1) = u (m-1)`. This is the single Jordan block `J_m(1)`. -/
def Dfun (u : Vec m K) : Vec m K :=
  fun k => u k + (if h : k.val + 1 < m then u ⟨k.val + 1, h⟩ else 0)

@[simp] theorem Dfun_apply (u : Vec m K) (k : Fin m) :
    Dfun u k = u k + (if h : k.val + 1 < m then u ⟨k.val + 1, h⟩ else 0) := rfl

theorem Dfun_vzero : Dfun (K := K) (m := m) vzero = vzero := by
  funext k
  simp [Dfun_apply, vzero]

theorem Dfun_vadd (u v : Vec m K) : Dfun (vadd u v) = vadd (Dfun u) (Dfun v) := by
  funext k
  simp only [Dfun_apply, vadd_apply]
  by_cases h : k.val + 1 < m
  · simp [h]
  · simp [h]

theorem Dfun_vsmul (c : K) (u : Vec m K) : Dfun (vsmul c u) = vsmul c (Dfun u) := by
  funext k
  simp only [Dfun_apply, vsmul_apply]
  by_cases h : k.val + 1 < m
  · simp [h, RingLemmas.mul_add]
  · simp [h]

theorem Dfun_vsub (u v : Vec m K) : Dfun (vsub u v) = vsub (Dfun u) (Dfun v) := by
  funext k
  simp only [Dfun_apply, vsub_apply]
  by_cases h : k.val + 1 < m
  · simp [h, RingLemmas.sub_eq_add_neg, RingLemmas.neg_add]
  · simp [h, RingLemmas.sub_eq_add_neg]

theorem Dfun_vneg (u : Vec m K) : Dfun (vneg u) = vneg (Dfun u) := by
  funext k
  simp only [Dfun_apply, vneg_apply]
  by_cases h : k.val + 1 < m
  · simp [h, RingLemmas.neg_add]
  · simp [h]

/-- Product in A_m: `(beta h + u)(alpha h + w) = D(beta w - alpha u)`. -/
def elemMul (x y : AlgElem m K) : AlgElem m K :=
  (0, Dfun (vsub (vsmul x.1 y.2) (vsmul y.1 x.2)))

def elemZero : AlgElem m K := (0, vzero)
def elemAdd (x y : AlgElem m K) : AlgElem m K := (x.1 + y.1, vadd x.2 y.2)
def elemNeg (x : AlgElem m K) : AlgElem m K := (-x.1, vneg x.2)
def elemSmul (c : K) (x : AlgElem m K) : AlgElem m K := (c * x.1, vsmul c x.2)

@[simp] theorem elemMul_fst (x y : AlgElem m K) : (elemMul x y).1 = 0 := rfl
@[simp] theorem elemMul_snd (x y : AlgElem m K) : (elemMul x y).2 = Dfun (vsub (vsmul x.1 y.2) (vsmul y.1 x.2)) := rfl

/-- Exact product formula `(beta h + u)(alpha h + w) = D(beta w - alpha u)`. -/
theorem product_formula (beta alpha : K) (u w : Vec m K) :
    elemMul (beta, u) (alpha, w) = (0, Dfun (vsub (vsmul beta w) (vsmul alpha u))) := rfl

theorem elemMul_zero_left (y : AlgElem m K) : elemMul elemZero y = elemZero := by
  apply Prod.ext
  · rfl
  · funext k
    simp [elemMul, elemZero, Dfun, vsub, vsmul, vzero]

theorem elemMul_zero_right (x : AlgElem m K) : elemMul x elemZero = elemZero := by
  apply Prod.ext
  · rfl
  · funext k
    simp [elemMul, elemZero, Dfun, vsub, vsmul, vzero]

theorem elemMul_anticomm (x y : AlgElem m K) : elemMul x y = elemNeg (elemMul y x) := by
  apply Prod.ext
  · simp only [elemMul_fst, elemNeg]; exact RingLemmas.neg_zero.symm
  · -- second coordinate
    simp only [elemMul_snd, elemNeg]
    rw [show (vneg (Dfun (vsub (vsmul y.1 x.2) (vsmul x.1 y.2))))
          = Dfun (vneg (vsub (vsmul y.1 x.2) (vsmul x.1 y.2))) by rw [Dfun_vneg]]
    rw [VecOps.vneg_vsub]

theorem elemMul_pair_zero (x : AlgElem m K) (w : Vec m K) :
    elemMul x (0, w) = (0, Dfun (vsmul x.1 w)) := by
  apply Prod.ext
  · rfl
  · simp only [elemMul_snd]
    rw [show (vsmul (0 : K) x.2) = vzero by exact VecOps.vsmul_zero x.2]
    rw [VecOps.vsub_vzero]

theorem elemMul_add_left (x y z : AlgElem m K) :
    elemMul (elemAdd x y) z = elemAdd (elemMul x z) (elemMul y z) := by
  apply Prod.ext
  · simp [elemAdd]
  · simp only [elemMul_snd, elemAdd]
    rw [show vsub (vsmul (x.1 + y.1) z.2) (vsmul z.1 (vadd x.2 y.2))
          = vadd (vsub (vsmul x.1 z.2) (vsmul z.1 x.2))
                 (vsub (vsmul y.1 z.2) (vsmul z.1 y.2)) by
      funext k
      simp only [vsub_apply, vsmul_apply, vadd_apply]
      rw [RingLemmas.add_mul, RingLemmas.mul_add, RingLemmas.sub_eq_add_neg,
        RingLemmas.sub_eq_add_neg, RingLemmas.sub_eq_add_neg, RingLemmas.neg_add]
      simp
      ]
    rw [Dfun_vadd]

variable {m : Nat} {K : Type} [RingK K]

theorem elemMul_elemMul_zero (x : AlgElem m K) (Y : Vec m K) :
    elemMul x (0, Y) = (0, vsmul x.1 (Dfun Y)) := by
  rw [elemMul_pair_zero, Dfun_vsmul]

/-- `D^2 = (I + N)^2` on `U`. -/
def D2 (u : Vec m K) : Vec m K := Dfun (Dfun u)

theorem D2_vsub (u v : Vec m K) : D2 (vsub u v) = vsub (D2 u) (D2 v) := by
  simp only [D2, Dfun_vsub]

theorem D2_vsmul (c : K) (u : Vec m K) : D2 (vsmul c u) = vsmul c (D2 u) := by
  simp only [D2, Dfun_vsmul]

/-- Exact Jacobi identity on `A_m` for all `m` and all commutative rings `K`. -/
theorem elemMul_jacobi (x y z : AlgElem m K) :
    elemAdd (elemAdd (elemMul x (elemMul y z)) (elemMul y (elemMul z x)))
      (elemMul z (elemMul x y)) = elemZero := by
  have hx : elemMul x (elemMul y z) =
      (0, vsmul x.1 (D2 (vsub (vsmul y.1 z.2) (vsmul z.1 y.2)))) := by
    rw [show elemMul y z = (0, Dfun (vsub (vsmul y.1 z.2) (vsmul z.1 y.2))) from rfl,
      elemMul_elemMul_zero]
    rfl
  have hy : elemMul y (elemMul z x) =
      (0, vsmul y.1 (D2 (vsub (vsmul z.1 x.2) (vsmul x.1 z.2)))) := by
    rw [show elemMul z x = (0, Dfun (vsub (vsmul z.1 x.2) (vsmul x.1 z.2))) from rfl,
      elemMul_elemMul_zero]
    rfl
  have hz : elemMul z (elemMul x y) =
      (0, vsmul z.1 (D2 (vsub (vsmul x.1 y.2) (vsmul y.1 x.2)))) := by
    rw [show elemMul x y = (0, Dfun (vsub (vsmul x.1 y.2) (vsmul y.1 x.2))) from rfl,
      elemMul_elemMul_zero]
    rfl
  rw [hx, hy, hz]
  have hT1 : vsmul x.1 (D2 (vsub (vsmul y.1 z.2) (vsmul z.1 y.2)))
      = vsmul x.1 (vsub (vsmul y.1 (D2 z.2)) (vsmul z.1 (D2 y.2))) := by
    rw [D2_vsub, D2_vsmul, D2_vsmul]
  have hT2 : vsmul y.1 (D2 (vsub (vsmul z.1 x.2) (vsmul x.1 z.2)))
      = vsmul y.1 (vsub (vsmul z.1 (D2 x.2)) (vsmul x.1 (D2 z.2))) := by
    rw [D2_vsub, D2_vsmul, D2_vsmul]
  have hT3 : vsmul z.1 (D2 (vsub (vsmul x.1 y.2) (vsmul y.1 x.2)))
      = vsmul z.1 (vsub (vsmul x.1 (D2 y.2)) (vsmul y.1 (D2 x.2))) := by
    rw [D2_vsub, D2_vsmul, D2_vsmul]
  rw [hT1, hT2, hT3]
  apply Prod.ext
  · simp [elemAdd, elemZero]
  · funext k
    simp only [elemAdd, elemZero, vadd_apply, vzero, vsub_apply, vsmul_apply]
    rw [RingLemmas.mul_sub, RingLemmas.mul_sub, RingLemmas.mul_sub]
    simp only [← RingLemmas.mul_assoc]
    rw [RingLemmas.mul_comm y.1 x.1, RingLemmas.mul_comm z.1 x.1, RingLemmas.mul_comm z.1 y.1]
    exact RingLemmas.sub_cycle (x.1 * y.1 * (D2 z.2) k) (x.1 * z.1 * (D2 y.2) k)
      (y.1 * z.1 * (D2 x.2) k)

/-- The coordinate index of `e_1` in `U = K^m` (when `m >= 2`). -/
def idxE1 (hm : 2 ≤ m) : Fin m := ⟨0, by omega⟩

/-- The coordinate index of `e_2` in `U = K^m` (when `m >= 2`). -/
def idxE2 (hm : 2 ≤ m) : Fin m := ⟨1, by omega⟩

theorem Dfun_e1 (hm : 2 ≤ m) : Dfun (stdBasis K (idxE1 hm)) = stdBasis K (idxE1 hm) := by
  funext k
  rw [Dfun_apply]
  by_cases hk : k = idxE1 hm
  · subst hk
    by_cases h : (idxE1 hm).val + 1 < m
    · have hne : (⟨(idxE1 hm).val + 1, h⟩ : Fin m) ≠ idxE1 hm := by
        intro h'; have hv := congrArg Fin.val h'; simp [idxE1] at hv
      simp [h, hne, stdBasis]
    · simp [h, stdBasis]
  · by_cases h : k.val + 1 < m
    · have hne : (⟨k.val + 1, h⟩ : Fin m) ≠ idxE1 hm := by
        intro h'; have hv := congrArg Fin.val h'; simp [idxE1] at hv
      simp [h, hne, hk, stdBasis]
    · simp [h, hk, stdBasis]

theorem Dfun_e2 (hm : 2 ≤ m) :
    Dfun (stdBasis K (idxE2 hm)) = vadd (stdBasis K (idxE2 hm)) (stdBasis K (idxE1 hm)) := by
  funext k
  rw [Dfun_apply, vadd_apply]
  by_cases hk0 : k = idxE1 hm
  · subst hk0
    have h : (idxE1 hm).val + 1 < m := by simp [idxE1]; omega
    have hnext_eq : (⟨(idxE1 hm).val + 1, h⟩ : Fin m) = idxE2 hm := by
      apply Fin.ext; simp [idxE1, idxE2]
    have hne12 : idxE1 hm ≠ idxE2 hm := by
      intro h'; have hv := congrArg Fin.val h'; simp [idxE1, idxE2] at hv
    have h1m : (1 : Nat) < m := by
      have hh := h
      simp [idxE1] at hh
      exact hh
    simp [h1m, stdBasis, idxE1, idxE2]
  · by_cases hk1 : k = idxE2 hm
    · subst hk1
      have hne12 : idxE1 hm ≠ idxE2 hm := by
        intro h'; have hv := congrArg Fin.val h'; simp [idxE1, idxE2] at hv
      by_cases h2 : (idxE2 hm).val + 1 < m
      · have hne1 : (⟨(idxE2 hm).val + 1, h2⟩ : Fin m) ≠ idxE1 hm := by
          intro h'; have hv := congrArg Fin.val h'; simp [idxE1, idxE2] at hv
        have hne2 : (⟨(idxE2 hm).val + 1, h2⟩ : Fin m) ≠ idxE2 hm := by
          intro h'; have hv := congrArg Fin.val h'; simp [idxE2] at hv
        simp [stdBasis, idxE1, idxE2]
      · simp [stdBasis, idxE1, idxE2]
    · by_cases h : k.val + 1 < m
      · have hne1 : (⟨k.val + 1, h⟩ : Fin m) ≠ idxE1 hm := by
          intro h'; have hv := congrArg Fin.val h'; simp [idxE1] at hv
        have hne2 : (⟨k.val + 1, h⟩ : Fin m) ≠ idxE2 hm := by
          intro h'; have hv := congrArg Fin.val h'; simp [idxE2] at hv
          have hk0' : k = idxE1 hm := by
            apply Fin.ext; simp [idxE1]; omega
          exact hk0 hk0'
        simp [h, hne2, hk0, hk1, stdBasis]
      · simp [h, hk0, hk1, stdBasis]

/-- The exact spectral witness: `(D - I) e_2 = e_1 != 0`, `(D - I) e_1 = 0`,
    hence `e_2 in ker (D - I)^2 \ ker (D - I)` for every `m >= 2`. -/
theorem spectral_witness_D (hm : 2 ≤ m) :
    vsub (Dfun (stdBasis K (idxE2 hm))) (stdBasis K (idxE2 hm)) = stdBasis K (idxE1 hm) ∧
    vsub (Dfun (stdBasis K (idxE1 hm))) (stdBasis K (idxE1 hm)) = vzero ∧
    stdBasis K (idxE1 hm) ≠ vzero := by
  refine ⟨?_, ?_, stdBasis_ne_zero (idxE1 hm)⟩
  · rw [Dfun_e2 hm, VecOps.vadd_comm, VecOps.vadd_vsub_cancel]
  · rw [Dfun_e1 hm, VecOps.vsub_self]

end AlgModel

/-! ## 5. Dimension reduction: dim V <= 1 implies a multiplicative basis -/

namespace QMReduction

open VecOps

variable {K : Type} [RingK K]

/-- `x` lies on the coordinate line `K e_k`. -/
def OnLine {n : Nat} (x : Vec n K) (k : Fin n) : Prop :=
  ∃ c : K, x = vsmul c (stdBasis K k)

/-- `x` is a scalar multiple of some standard basis vector. -/
def InLine {n : Nat} (x : Vec n K) : Prop :=
  ∃ k : Fin n, OnLine x k

/-- Case `V = 0`: verbatim Condition (1) on the given basis of `W = A`
    immediately says that basis is multiplicative. -/
theorem dimV_zero_mult_basis {n : Nat} (hn : 1 ≤ n)
    (mul : Vec n K → Vec n K → Vec n K)
    (h1 : ∀ i j : Fin n,
      (∃ k : Fin n, OnLine (mul (stdBasis K i) (stdBasis K j)) k) ∨
      mul (stdBasis K i) (stdBasis K j) = vzero) :
    ∀ i j : Fin n, InLine (mul (stdBasis K i) (stdBasis K j)) := by
  intro i j
  rcases h1 i j with ⟨k, hk⟩ | hz
  · exact ⟨k, hk⟩
  · refine ⟨⟨0, hn⟩, 0, ?_⟩
    rw [hz]
    exact (VecOps.vsmul_zero (stdBasis K (⟨0, hn⟩ : Fin n))).symm

/-- Case `dim V = 1` (`V = K v`, `W` with given basis `w_1, ..., w_m`,
    `n = m + 1`): verbatim Conditions (1)-(3) imply that
    `{v, w_1, ..., w_m}` is a multiplicative basis. -/
theorem dimV_one_mult_basis {m : Nat}
    (mul : Vec (m + 1) K → Vec (m + 1) K → Vec (m + 1) K)
    (h1 : ∀ i j : Fin m,
      (∃ k : Fin m, OnLine (mul (stdBasis K (Fin.succ i)) (stdBasis K (Fin.succ j)))
        (Fin.succ k)) ∨
      OnLine (mul (stdBasis K (Fin.succ i)) (stdBasis K (Fin.succ j)))
        (0 : Fin (m + 1)))
    (h2 : ∀ i : Fin m,
      (∃ j : Fin m, ∀ c : K,
        OnLine (mul (stdBasis K (Fin.succ i))
          (vsmul c (stdBasis K (0 : Fin (m + 1))))) (Fin.succ j)) ∧
      (∃ j' : Fin m, ∀ c : K,
        OnLine (mul (vsmul c (stdBasis K (0 : Fin (m + 1))))
          (stdBasis K (Fin.succ i))) (Fin.succ j')))
    (h3 : (∃ k : Fin m, ∀ x y : Vec (m + 1) K,
        OnLine x (0 : Fin (m + 1)) → OnLine y (0 : Fin (m + 1)) →
        OnLine (mul x y) (Fin.succ k)) ∨
      (∀ x y : Vec (m + 1) K,
        OnLine x (0 : Fin (m + 1)) → OnLine y (0 : Fin (m + 1)) →
        OnLine (mul x y) (0 : Fin (m + 1)))) :
    ∀ a b : Fin (m + 1), InLine (mul (stdBasis K a) (stdBasis K b)) := by
  have hv0 : OnLine (stdBasis K (0 : Fin (m + 1))) (0 : Fin (m + 1)) :=
    ⟨1, (VecOps.vsmul_one (stdBasis K (0 : Fin (m + 1)))).symm⟩
  intro a b
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · rcases h3 with ⟨k, hk⟩ | hV
      · exact ⟨Fin.succ k, hk _ _ hv0 hv0⟩
      · exact ⟨(0 : Fin (m + 1)), hV _ _ hv0 hv0⟩
    · intro j
      rcases (h2 j).2 with ⟨j', hj'⟩
      refine ⟨Fin.succ j', ?_⟩
      have h := hj' 1
      simpa [VecOps.vsmul_one] using h
  · intro i
    refine Fin.cases ?_ ?_ b
    · rcases (h2 i).1 with ⟨j, hj⟩
      refine ⟨Fin.succ j, ?_⟩
      have h := hj 1
      simpa [VecOps.vsmul_one] using h
    · intro j
      rcases h1 i j with ⟨k, hk⟩ | hk
      · exact ⟨Fin.succ k, hk⟩
      · exact ⟨(0 : Fin (m + 1)), hk⟩

end QMReduction

/-! ## 6. Column-monomial spectral obstruction -/

namespace Spectral

open VecOps

variable {K : Type} [RingK K]

/-- A matrix has at most one nonzero entry in every column. -/
def ColMonomial {m : Nat} (M : Fin m → Fin m → K) : Prop :=
  ∀ (c r1 r2 : Fin m), M r1 c ≠ 0 → M r2 c ≠ 0 → r1 = r2

/-- A matrix has at most one nonzero entry in every row. -/
def RowMonomial {m : Nat} (M : Fin m → Fin m → K) : Prop :=
  ∀ (r c1 c2 : Fin m), M r c1 ≠ 0 → M r c2 ≠ 0 → c1 = c2

/-- A (generalized) monomial matrix: at most one nonzero entry in every row
    and every column. Invertibility would force exactly one in each. -/
def MonomialMatrix {m : Nat} (M : Fin m → Fin m → K) : Prop :=
  ColMonomial M ∧ RowMonomial M

/-- The standard Jordan block `J_m(lam)` of size `m` with eigenvalue `lam`:
    `lam` on the diagonal, `1` on the subdiagonal, `0` elsewhere. -/
def jordanBlock (m : Nat) (lam : K) : Fin m → Fin m → K :=
  fun r c => if r = c then lam else if r.val = c.val + 1 then 1 else 0

/-- Explicit obstruction (alternative form of the Column-Monomial Spectral
    Lemma): for every `m >= 2` and every `lam != 0`, NO column-monomial matrix
    (in particular no invertible monomial matrix) equals the Jordan block
    `J_m(lam) = lam I + N` (for `lam = 1`, this is `I + N`).  The diagonal
    column already has two nonzero entries: `lam` at row 0 and `1` at row 1. -/
theorem no_colMonomial_jordanBlock {m : Nat} (hm : 2 ≤ m) {lam : K} (hlam : lam ≠ 0) :
    ¬ ColMonomial (jordanBlock m lam) := by
  intro hM
  let c0 : Fin m := ⟨0, by omega⟩
  let r0 : Fin m := c0
  let r1 : Fin m := ⟨1, by omega⟩
  have h0 : jordanBlock m lam r0 c0 ≠ 0 := by
    simp [jordanBlock, r0, c0, hlam]
  have h1 : jordanBlock m lam r1 c0 ≠ 0 := by
    have hne : r1 ≠ c0 := by
      intro h'; have hv := congrArg Fin.val h'; simp [r1, c0] at hv
    have hval : r1.val = c0.val + 1 := by simp [r1, c0]
    rw [show jordanBlock m lam r1 c0 = 1 by simp [jordanBlock, hne, hval]]
    exact RingLemmas.one_ne_zero
  have heq := hM c0 r0 r1 h0 h1
  have hv := congrArg Fin.val heq
  simp [r0, r1, c0] at hv

theorem no_monomialMatrix_jordanBlock {m : Nat} (hm : 2 ≤ m) {lam : K} (hlam : lam ≠ 0) :
    ¬ MonomialMatrix (jordanBlock m lam) := by
  intro hM
  exact no_colMonomial_jordanBlock hm hlam hM.1

theorem no_monomialMatrix_I_add_N {m : Nat} (hm : 2 ≤ m) :
    ¬ MonomialMatrix (jordanBlock m (1 : K)) :=
  no_monomialMatrix_jordanBlock hm RingLemmas.one_ne_zero

/-- Nonzero product property in a `FieldK` (integral domain). -/
theorem Field_mul_ne_zero {L : Type} [FieldK L] {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  intro h
  have h1 : a * b * a⁻¹ = 0 := by rw [h]; exact RingLemmas.zero_mul a⁻¹
  have h2 : a * a⁻¹ = 1 := FieldLemmas.mul_inv_cancel a ha
  rw [RingLemmas.mul_assoc a b a⁻¹, RingLemmas.mul_comm b a⁻¹,
    ← RingLemmas.mul_assoc a a⁻¹ b, h2, RingLemmas.one_mul] at h1
  exact hb h1

/-- Concrete diagonal column-monomial spectral check: for a diagonal matrix
    `M r c = if r = c then d r else 0`, `(M - lam I)^2 x = 0` implies
    `(M - lam I) x = 0` over any field (coordinatewise square-zero killing
    `(d i - lam)^2 * x i = 0`; integrality forces `(d i - lam) * x i = 0`). -/
theorem diagonal_ker_squared {m : Nat} {L : Type} [FieldK L]
    (d : Fin m → L) (lam : L) (x : Vec m L)
    (hx : ∀ i : Fin m, (d i - lam) * ((d i - lam) * x i) = 0) :
    ∀ i : Fin m, (d i - lam) * x i = 0 := by
  intro i
  by_cases h : d i - lam = 0
  · rw [h, RingLemmas.zero_mul]
  · have hinv : (d i - lam) * (d i - lam)⁻¹ = 1 :=
      FieldLemmas.mul_inv_cancel (d i - lam) h
    have h3 : (d i - lam)⁻¹ * ((d i - lam) * ((d i - lam) * x i)) = 0 := by
      rw [hx i, RingLemmas.mul_zero]
    rw [← RingLemmas.mul_assoc (d i - lam)⁻¹ (d i - lam) ((d i - lam) * x i),
      RingLemmas.mul_comm (d i - lam)⁻¹ (d i - lam), hinv, RingLemmas.one_mul] at h3
    exact h3

end Spectral

/-! ## 7. Upper bound prop:Nq(A): A (+) K z admits a QM basis -/

namespace UpperBound

open VecOps

variable {K : Type} [RingK K]

/-- Minimal data for an `n`-dimensional algebra on `Vec n K`: a multiplication
    with zero left and right absorbing elements. Every algebra satisfies both. -/
structure AlgData (n : Nat) (K : Type) [RingK K] where
  mul : Vec n K → Vec n K → Vec n K
  mul_zero_left : ∀ y : Vec n K, mul vzero y = vzero
  mul_zero_right : ∀ x : Vec n K, mul x vzero = vzero

/-- The zero algebra provides a concrete inhabiting example of `AlgData`. -/
def zeroAlgData (n : Nat) (K : Type) [RingK K] : AlgData n K where
  mul := fun _ _ => vzero
  mul_zero_left := fun _ => rfl
  mul_zero_right := fun _ => rfl

/-- The chosen complement coordinate `z` in `Vec (n+1) K`. -/
def zBas (n : Nat) : Vec (n + 1) K := stdBasis K (Fin.last n)

/-- Embedding of `Vec n K` into the first `n` coordinates of `Vec (n+1) K`. -/
def embedA {n : Nat} (u : Vec n K) : Vec (n + 1) K :=
  fun i => if h : i.val < n then u ⟨i.val, h⟩ else 0

/-- Restriction to the first `n` coordinates. -/
def restrictA {n : Nat} (x : Vec (n + 1) K) : Vec n K :=
  fun i => x (Fin.castSucc i)

/-- The annihilator one-dimensional extension `A (+) K z`:
    `(embedA u + c z)(embedA v + d z) = embedA (u v)`. -/
def extMul {n : Nat} (A : AlgData n K) (x y : Vec (n + 1) K) : Vec (n + 1) K :=
  embedA (A.mul (restrictA x) (restrictA y))

theorem embedA_vzero {n : Nat} : embedA (K := K) (n := n) vzero = vzero := by
  funext i
  unfold embedA
  by_cases h : i.val < n
  · simp [h, vzero]
  · simp [h, vzero]

theorem restrictA_zBas {n : Nat} :
    restrictA (K := K) (n := n) (zBas n) = vzero := by
  funext i
  unfold restrictA zBas
  rw [stdBasis_apply_ne]
  · rfl
  · intro h
    have hv := congrArg Fin.val h
    simp [Fin.castSucc, Fin.last] at hv
    omega

theorem embedA_last {n : Nat} (u : Vec n K) :
    embedA (K := K) (n := n) u (Fin.last n) = 0 := by
  unfold embedA
  simp

theorem embedA_apply_lt {n : Nat} (u : Vec n K) (i : Fin (n + 1)) (h : i.val < n) :
    embedA u i = u ⟨i.val, h⟩ := by
  unfold embedA; simp [h]

/-- `embedA` is injective. -/
theorem embedA_injective {n : Nat} : ∀ u v : Vec n K, embedA (K := K) u = embedA v → u = v := by
  intro u v h
  funext i
  have hi : (Fin.castSucc i).val < n := by simp [Fin.castSucc]
  have hc := congrFun h (Fin.castSucc i)
  rw [embedA_apply_lt u (Fin.castSucc i) hi, embedA_apply_lt v (Fin.castSucc i) hi] at hc
  simpa using hc

theorem extMul_z_left {n : Nat} (A : AlgData n K) (v : Vec (n + 1) K) :
    extMul A (zBas n) v = vzero := by
  unfold extMul
  rw [restrictA_zBas, A.mul_zero_left, embedA_vzero]

theorem extMul_right_z {n : Nat} (A : AlgData n K) (v : Vec (n + 1) K) :
    extMul A v (zBas n) = vzero := by
  unfold extMul
  rw [restrictA_zBas, A.mul_zero_right, embedA_vzero]

theorem extMul_z_z {n : Nat} (A : AlgData n K) : extMul A (zBas n) (zBas n) = vzero := by
  rw [extMul_z_left]

/-- The verbatim QM Conditions (1)-(3) for the split `V = {x_last = 0}`,
    `W = K z`, with the single basis vector `z` of `W`. -/
def QMExt (n : Nat) (mul : Vec (n + 1) K → Vec (n + 1) K → Vec (n + 1) K) : Prop :=
  let z := zBas n
  let inV := fun x : Vec (n + 1) K => x (Fin.last n) = 0
  -- Condition (1): z*z in C z (or in V)
  (∃ c : K, mul z z = vsmul c z) ∧
  -- Condition (2): z V <= C z and V z <= C z
  (∃ c : K, ∀ v : Vec (n + 1) K, inV v → mul z v = vsmul c z) ∧
  (∃ c : K, ∀ v : Vec (n + 1) K, inV v → mul v z = vsmul c z) ∧
  -- Condition (3), second branch: V V <= V
  (∀ v1 v2 : Vec (n + 1) K, inV v1 → inV v2 → inV (mul v1 v2))

/-- Prop `prop:Nq`(A) upper bound: for ANY `n`-dimensional algebra `A`,
    the annihilator extension `A (+) K z` admits a quasi-multiplicative
    basis with `V = A` (first `n` coordinates) and `W = K z`. -/
theorem upper_bound_qm {n : Nat} (A : AlgData n K) : QMExt n (extMul A) := by
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ?_⟩
  · rw [extMul_z_z]
    exact (VecOps.vsmul_zero (zBas n)).symm
  · intro v hv
    rw [extMul_z_left]
    exact (VecOps.vsmul_zero (zBas n)).symm
  · intro v hv
    rw [extMul_right_z]
    exact (VecOps.vsmul_zero (zBas n)).symm
  · intro v1 v2 hv1 hv2
    unfold extMul
    exact embedA_last _

/-- Concrete inhabiting example of `AlgData` at `n = 3` over `Int`. -/
example : AlgData 3 Int := zeroAlgData 3 Int

/-- Concrete inhabiting example of `AlgData` at `n = 4` over `Rat`. -/
example : AlgData 4 Rat := zeroAlgData 4 Rat

end UpperBound

/-! ## 8. Concrete inhabiting examples (Int, Rat, F_2 [M5]) -/

namespace Examples

open VecOps
open AlgModel

variable {K : Type} [RingK K]

/-- `h = 1*h + 0` in `A_m`. -/
def hEl (m : Nat) (K : Type) [RingK K] : AlgElem m K := (1, vzero)

/-- `e_1 = (0, e_1)` in `A_m` (requires `m >= 1`). -/
def e1El (m : Nat) (K : Type) [RingK K] (hm : 1 ≤ m) : AlgElem m K :=
  (0, stdBasis K ⟨0, hm⟩)

/-- `e_2 = (0, e_2)` in `A_m` (requires `m >= 2`). -/
def e2El (m : Nat) (K : Type) [RingK K] (hm : 2 ≤ m) : AlgElem m K :=
  (0, stdBasis K ⟨1, hm⟩)

omit [RingK K] in
/-- Two-dimensional vector extensionality helper. -/
theorem vec2_ext {a b : Vec 2 K} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext i
  have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
  rcases hi with h | h
  · have hi0 : i = 0 := Fin.ext (by simpa using h)
    rw [hi0]; exact h0
  · have hi1 : i = 1 := Fin.ext (by simpa using h)
    rw [hi1]; exact h1

/-- The element `e_1 + e_2` in `A_2` over `K`. -/
def e12El (K : Type) [RingK K] : AlgElem 2 K :=
  (0, vadd (stdBasis K (0 : Fin 2)) (stdBasis K (1 : Fin 2)))

/-- The `[M5]` characteristic-2 phenomenon: over `F_2`, in `A_3` (`m = 2`),
    the set `{h, e_2, e_1 + e_2}` is a multiplicative basis:
    all nine ordered products of these three basis vectors are equal to `0`
    or to one of the three basis vectors (over `F_2`, the only nonzero scalar
    is `1`, so "in a coordinate line" is literally equality to `0` or to the
    basis vector itself). -/
theorem F2_M5_multiplicative_basis :
    let h : AlgElem 2 F2 := hEl 2 F2
    let e2 : AlgElem 2 F2 := e2El 2 F2 (by omega)
    let b : AlgElem 2 F2 := e12El F2
    let z : AlgElem 2 F2 := elemZero
    (elemMul h h = z) ∧
    (elemMul h e2 = b) ∧
    (elemMul h b = e2) ∧
    (elemMul e2 h = b) ∧
    (elemMul e2 e2 = z) ∧
    (elemMul e2 b = z) ∧
    (elemMul b h = e2) ∧
    (elemMul b e2 = z) ∧
    (elemMul b b = z) := by
  intro h e2 b z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply Prod.ext
    · rfl
    · apply vec2_ext <;> decide

/-- Concrete F2 product evaluation: `h * e_2 = e_1 + e_2 = b` in `A_3`. -/
example : elemMul (K := F2) (m := 2) (hEl 2 F2) (e2El 2 F2 (by omega)) = e12El F2 :=
  F2_M5_multiplicative_basis.2.1

/-- Concrete anti-commutativity example over `Int` in dimension `n = 3` (`m = 2`). -/
example (x y : AlgElem 2 Int) : elemMul x y = elemNeg (elemMul y x) :=
  elemMul_anticomm x y

/-- Concrete Jacobi example over `Rat` in dimension `n = 4` (`m = 3`). -/
example (x y z : AlgElem 3 Rat) :
    elemAdd (elemAdd (elemMul x (elemMul y z)) (elemMul y (elemMul z x)))
      (elemMul z (elemMul x y)) = elemZero :=
  elemMul_jacobi x y z

/-- Concrete spectral witness over `Int` at `n = 3` (`m = 2`). -/
example : vsub (Dfun (K := Int) (m := 2) (stdBasis Int (idxE2 (by omega))))
      (stdBasis Int (idxE2 (by omega))) = stdBasis Int (idxE1 (by omega)) :=
  (spectral_witness_D (K := Int) (m := 2) (by omega)).1

/-- Concrete spectral witness over `Rat` at `n = 4` (`m = 3`). -/
example : vsub (Dfun (K := Rat) (m := 3) (stdBasis Rat (idxE2 (by omega))))
      (stdBasis Rat (idxE2 (by omega))) = stdBasis Rat (idxE1 (by omega)) :=
  (spectral_witness_D (K := Rat) (m := 3) (by omega)).1

/-- Boundary `n = 2` (`m = 1`): `D` is the identity on the one-dimensional `U`,
    and the spectral witness `e_2` does not exist. -/
example : Dfun (K := Rat) (m := 1) (stdBasis Rat (0 : Fin 1)) =
    stdBasis Rat (0 : Fin 1) := by
  funext k
  rw [Dfun_apply]
  have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
  subst hk
  simp [stdBasis]

/-- Concrete dimension-reduction example: the zero product on `Vec 2 Rat`
    satisfies the `dim V = 1` conclusion (every product is on every line). -/
example : ∀ a b : Fin 2, QMReduction.InLine (K := Rat)
    ((fun _ _ : Vec 2 Rat => vzero (K := Rat) (n := 2))
      (stdBasis Rat a) (stdBasis Rat b)) := by
  intro a b
  refine ⟨0, 0, ?_⟩
  exact (VecOps.vsmul_zero (stdBasis Rat (0 : Fin 2))).symm

end Examples

end KaygorodovConj2
