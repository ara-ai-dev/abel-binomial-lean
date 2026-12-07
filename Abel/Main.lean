module

/-
Abel's binomial theorem (Abel 1826), complete proof over an arbitrary field.

  abel_binomial :
    for [Field K], x ≠ 0, n : N,
      sum_{k in range(n+1)} C(n,k) * x * (x+k)^(k-1 : Z) * (y-k)^(n-k) = (x+y)^n

Proof route.
1. S (finite differences) over a CommRing, S_main : m < n -> S x n m = 0.
2. abelPoly x n in K[Y] with derivative recurrence abelPoly_deriv.
3. Over a field of characteristic zero: eval at Y = -x via S_main, then
   eq_C_of_natDegree_eq_zero gives abelPoly x n = (Y + x)^n, hence
   abel_binomial_charZero.  The last step needs HasUniqueDiv K (torsion-free
   additive monoid), which holds exactly in characteristic zero; the derivative
   route therefore stops at characteristic zero.
4. Transfer to arbitrary fields: the split form
     y^n + sum_{k<n} C(n,k+1) x (x+k+1)^k (y-k-1)^{n-k-1} = (x+y)^n
   is a polynomial identity in Z[x,y] (abelSplit_eq).  It is proved by applying
   the characteristic-zero theorem in the fraction field Q(x,y) and descending
   by injectivity of Z[x,y] -> Q(x,y).  Evaluating Z[x,y] in any field K at
   (x,y) then gives abel_binomial; x ≠ 0 is used only for the k = 0 summand.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing

open Finset Polynomial

variable {K : Type*} [Field K]




/-- The finite difference sum `∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.choose k) * (x + k) ^ m`. -/
noncomputable def S (x : K) (n m : ℕ) : K :=
  ∑ k ∈ range (n + 1), (-1 : K) ^ (n - k) * (n.choose k : K) * (x + (k : K)) ^ m

/-- Recurrence expressing `S x (n + 1) m` in terms of the values `S x n i`. -/
lemma S_succ (x : K) (n m : ℕ) :
    S x (n + 1) m = - S x n m + ∑ i ∈ range (m + 1), (m.choose i : K) * S x n i := by
  have hA : (∑ k ∈ range (n + 1), (-1 : K) ^ (n - k) * (n.choose k : K) * (x + (k : K) + 1) ^ m)
      = ∑ i ∈ range (m + 1), (m.choose i : K) * S x n i := by
    calc (∑ k ∈ range (n + 1), (-1 : K) ^ (n - k) * (n.choose k : K) * (x + (k : K) + 1) ^ m)
        = ∑ k ∈ range (n + 1), (-1 : K) ^ (n - k) * (n.choose k : K) *
            (∑ i ∈ range (m + 1), ((x + (k : K)) ^ i * (m.choose i : K))) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [add_pow]
          simp
      _ = ∑ k ∈ range (n + 1), ∑ i ∈ range (m + 1),
            ((-1 : K) ^ (n - k) * (n.choose k : K) * ((x + (k : K)) ^ i * (m.choose i : K))) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mul_sum]
      _ = ∑ i ∈ range (m + 1), ∑ k ∈ range (n + 1),
            ((-1 : K) ^ (n - k) * (n.choose k : K) * ((x + (k : K)) ^ i * (m.choose i : K))) :=
          Finset.sum_comm
      _ = ∑ i ∈ range (m + 1), (m.choose i : K) * S x n i := by
          apply Finset.sum_congr rfl
          intro i hi
          unfold S
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring
  have hB : (∑ k ∈ range (n + 1), (-1 : K) ^ (n - k) * (n.choose (k + 1) : K) * (x + (k : K) + 1) ^ m)
      = - S x n m + (-1 : K) ^ n * x ^ m := by
    have hG : (∑ j ∈ range (n + 1), (-1 : K) ^ (n + 1 - j) * (n.choose j : K) * (x + (j : K)) ^ m)
        = - S x n m := by
      unfold S
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have h1 : n + 1 - j = (n - j) + 1 := by omega
      rw [h1, pow_succ]
      ring
    calc (∑ k ∈ range (n + 1), (-1 : K) ^ (n - k) * (n.choose (k + 1) : K) * (x + (k : K) + 1) ^ m)
        = ∑ k ∈ range n, (-1 : K) ^ (n - k) * (n.choose (k + 1) : K) * (x + (k : K) + 1) ^ m := by
          rw [Finset.sum_range_succ]
          have hz : (-1 : K) ^ (n - n) * (n.choose (n + 1) : K) * (x + (n : K) + 1) ^ m = 0 := by
            rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
            simp
          rw [hz, add_zero]
      _ = ∑ k ∈ range n, (-1 : K) ^ (n + 1 - (k + 1)) * (n.choose (k + 1) : K) *
            (x + ((k + 1 : ℕ) : K)) ^ m := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' : k < n := mem_range.mp hk
          have h1 : n + 1 - (k + 1) = n - k := by omega
          have h2 : ((k + 1 : ℕ) : K) = (k : K) + 1 := by push_cast; ring
          rw [h1, h2]; ring
      _ = (∑ j ∈ range (n + 1), (-1 : K) ^ (n + 1 - j) * (n.choose j : K) * (x + (j : K)) ^ m)
            - (-1 : K) ^ (n + 1) * x ^ m := by
          rw [Finset.sum_range_succ' (fun j => (-1 : K) ^ (n + 1 - j) * (n.choose j : K) * (x + (j : K)) ^ m) n]
          simp
      _ = - S x n m + (-1 : K) ^ n * x ^ m := by
          rw [hG]
          have h3 : (-1 : K) ^ (n + 1) = -(-1 : K) ^ n := by rw [pow_succ]; ring
          rw [h3]; ring
  have hsplit : S x (n + 1) m
      = (∑ k ∈ range (n + 1), (-1 : K) ^ (n - k) * (n.choose k : K) * (x + (k : K) + 1) ^ m)
      + (∑ k ∈ range (n + 1), (-1 : K) ^ (n - k) * (n.choose (k + 1) : K) * (x + (k : K) + 1) ^ m)
      + (-1 : K) ^ (n + 1) * x ^ m := by
    unfold S
    rw [Finset.sum_range_succ']
    have hpt : ∀ k ∈ range (n + 1),
        (-1 : K) ^ (n + 1 - (k + 1)) * (((n + 1).choose (k + 1) : ℕ) : K) * (x + ((k + 1 : ℕ) : K)) ^ m
        = (-1 : K) ^ (n - k) * (n.choose k : K) * (x + (k : K) + 1) ^ m
          + (-1 : K) ^ (n - k) * (n.choose (k + 1) : K) * (x + (k : K) + 1) ^ m := by
      intro k hk
      have h1 : n + 1 - (k + 1) = n - k := by omega
      have h2 : ((k + 1 : ℕ) : K) = (k : K) + 1 := by push_cast; ring
      have h3 : (((n + 1).choose (k + 1) : ℕ) : K) = (n.choose k : K) + (n.choose (k + 1) : K) := by
        rw [Nat.choose_succ_succ]; push_cast; ring
      rw [h1, h2, h3]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    have hf0 : (-1 : K) ^ (n + 1 - 0) * (((n + 1).choose 0 : ℕ) : K) * (x + ((0 : ℕ) : K)) ^ m
        = (-1 : K) ^ (n + 1) * x ^ m := by simp
    rw [hf0]
  rw [hsplit, hA, hB]
  have h3 : (-1 : K) ^ (n + 1) = -(-1 : K) ^ n := by rw [pow_succ]; ring
  rw [h3]; ring

/-- The `n`-th finite difference of a polynomial of degree less than `n` vanishes: `S x n m = 0` for `m < n`. -/
theorem S_main (x : K) : ∀ n m : ℕ, m < n → S x n m = 0 := by
  intro n
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
      intro m hm
      rw [S_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
      · rw [ih m h]
        have h2 : (∑ i ∈ range (m + 1), (m.choose i : K) * S x n i) = 0 :=
          Finset.sum_eq_zero (fun i hi => by
            have hi' : i < m + 1 := mem_range.mp hi
            rw [ih i (Nat.lt_of_lt_of_le hi' (Nat.succ_le_of_lt h)), mul_zero])
        rw [h2]; ring
      · rw [h]
        have h2 : (∑ i ∈ range (n + 1), (n.choose i : K) * S x n i) = S x n n := by
          rw [Finset.sum_eq_single n]
          · rw [Nat.choose_self]; norm_num
          · intro i hi hin
            have hi' : i < n + 1 := mem_range.mp hi
            rw [ih i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi') hin), mul_zero]
          · intro hn
            exact absurd (mem_range.mpr (Nat.lt_succ_self n)) hn
        rw [h2]; ring





/-- The polynomial `∑ k ∈ range (n + 1), C(n, k) * x * (x + k) ^ (k - 1) * (Y - k) ^ (n - k)` in `K[Y]`; its value at `y` is the Abel sum. -/
noncomputable def abelPoly (x : K) (n : ℕ) : Polynomial K :=
  ∑ k ∈ range (n + 1),
    Polynomial.C ((n.choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ)) *
      (Polynomial.X - Polynomial.C (k : K)) ^ (n - k)

/-- Derivative of a single summand of `abelPoly`. -/
lemma deriv_term (c : K) (k m : ℕ) :
    (Polynomial.C c * (Polynomial.X - Polynomial.C (k : K)) ^ m).derivative
      = Polynomial.C (c * (m : K)) * (Polynomial.X - Polynomial.C (k : K)) ^ (m - 1) := by
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one,
    ← mul_assoc, ← Polynomial.C_mul]


/-- Derivative recurrence for `abelPoly`. -/
theorem abelPoly_deriv (x : K) (n : ℕ) :
    (abelPoly x n).derivative = Polynomial.C (n : K) * abelPoly x (n - 1) := by
  rcases n with _ | m
  · simp [abelPoly]
  · rw [abelPoly, Polynomial.derivative_sum]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ]
    have hz : (Polynomial.C (((m + 1).choose (m + 1) : K) * x * (x + ((m + 1 : ℕ) : K)) ^ ((m + 1 : ℕ) - 1 : ℤ)) *
        (Polynomial.X - Polynomial.C ((m + 1 : ℕ) : K)) ^ (m + 1 - (m + 1))).derivative = 0 := by
      rw [deriv_term]
      simp
    rw [hz, add_zero]
    rw [abelPoly, Finset.mul_sum]
    have hch : ∀ k : ℕ, (((m + 1).choose k : ℕ) : K) * ((m + 1 - k : ℕ) : K)
        = ((m + 1 : ℕ) : K) * ((m.choose k : ℕ) : K) := by
      intro k
      have h2 : ((m.choose k : ℕ) : K) * ((m + 1 : ℕ) : K)
          = (((m + 1).choose k : ℕ) : K) * ((m + 1 - k : ℕ) : K) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_succ_eq]
      rw [mul_comm ((m.choose k : ℕ) : K)] at h2
      exact h2.symm
    have key : ∀ k : ℕ, (((m + 1).choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ)) * ((m + 1 - k : ℕ) : K)
        = ((m + 1 : ℕ) : K) * ((m.choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ)) := by
      intro k
      calc (((m + 1).choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ)) * ((m + 1 - k : ℕ) : K)
          = ((((m + 1).choose k : K) * ((m + 1 - k : ℕ) : K)) * (x * (x + (k : K)) ^ (k - 1 : ℤ))) := by
            ring
        _ = (((m + 1 : ℕ) : K) * ((m.choose k : K))) * (x * (x + (k : K)) ^ (k - 1 : ℤ)) := by
            rw [hch k]
        _ = ((m + 1 : ℕ) : K) * ((m.choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ)) := by
            ring
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < m + 1 := mem_range.mp hk
    rw [deriv_term]
    have h1 : m + 1 - k - 1 = m - k := by omega
    rw [h1, ← mul_assoc, ← Polynomial.C_mul, key k]


open Finset in
/-- Evaluate a finite sum of polynomials at a point. -/
lemma abel_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) (y : K) :
    Polynomial.eval y (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

open Finset in
/-- The value of `abelPoly x n` at `y` is the Abel sum. -/
lemma eval_abelPoly (x y : K) (n : ℕ) :
    Polynomial.eval y (abelPoly x n)
      = ∑ k ∈ range (n + 1),
          (n.choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ) * (y - (k : K)) ^ (n - k) := by
  rw [abelPoly, abel_eval_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X]

/-- For `1 ≤ n`, `abelPoly x n` vanishes at `Y = -x`. -/
lemma eval_neg_abelPoly (x : K) (hx : x ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.eval (-x) (abelPoly x n) = x * S x n (n - 1) := by
  rw [eval_abelPoly, S]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  rw [mul_add, Finset.mul_sum]
  have hsum : (∑ k ∈ range n,
      (n.choose (k + 1) : K) * x * (x + ((k + 1 : ℕ) : K)) ^ ((k + 1 : ℕ) - 1 : ℤ) *
        (-x - ((k + 1 : ℕ) : K)) ^ (n - (k + 1)))
      = ∑ k ∈ range n,
          x * ((-1 : K) ^ (n - (k + 1)) * (n.choose (k + 1) : K) *
            (x + ((k + 1 : ℕ) : K)) ^ (n - 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < n := mem_range.mp hk
    have h1 : ((k + 1 : ℕ) : ℤ) - 1 = (↑k : ℤ) := by push_cast; ring
    have h2 : -x - ((k + 1 : ℕ) : K) = -(x + ((k + 1 : ℕ) : K)) := by ring
    rw [h1, h2, neg_pow, zpow_natCast]
    have h3 : k + (n - (k + 1)) = n - 1 := by omega
    calc (n.choose (k + 1) : K) * x * (x + ((k + 1 : ℕ) : K)) ^ k *
          ((-1 : K) ^ (n - (k + 1)) * (x + ((k + 1 : ℕ) : K)) ^ (n - (k + 1)))
        = (n.choose (k + 1) : K) * x * (-1 : K) ^ (n - (k + 1)) *
            ((x + ((k + 1 : ℕ) : K)) ^ k * (x + ((k + 1 : ℕ) : K)) ^ (n - (k + 1))) := by ring
      _ = (n.choose (k + 1) : K) * x * (-1 : K) ^ (n - (k + 1)) *
            ((x + ((k + 1 : ℕ) : K)) ^ (n - 1)) := by rw [← pow_add, h3]
      _ = x * ((-1 : K) ^ (n - (k + 1)) * (n.choose (k + 1) : K) *
            (x + ((k + 1 : ℕ) : K)) ^ (n - 1)) := by ring
  have hf0 : (n.choose 0 : K) * x * (x + ((0 : ℕ) : K)) ^ ((0 : ℕ) - 1 : ℤ) *
        (-x - ((0 : ℕ) : K)) ^ (n - 0)
      = x * ((-1 : K) ^ (n - 0) * (n.choose 0 : K) * (x + ((0 : ℕ) : K)) ^ (n - 1)) := by
    have hxpow : x * x ^ (n - 1) = x ^ n := by
      have h : n = (n - 1) + 1 := by omega
      rw [h]
      exact (pow_succ' x (n - 1)).symm
    have hexp : ((↑(0 : ℕ) : ℤ) - 1) = -1 := by norm_num
    have hx0 : x + ((0 : ℕ) : K) = x := by simp
    have hx0' : -x - ((0 : ℕ) : K) = -x := by simp
    have hch : (n.choose 0 : K) = 1 := by simp
    rw [hexp, hx0, hx0', hch, Nat.sub_zero, zpow_neg_one, neg_pow, ← hxpow]
    simp only [one_mul, mul_one]
    rw [mul_inv_cancel₀ hx, one_mul]
    ring
  rw [hsum, hf0]


/-- Over a field of characteristic zero, `abelPoly x n = (Y + x) ^ n`. -/
theorem abelPoly_eq (x : K) (hx : x ≠ 0) (n : ℕ) [CharZero K] :
    abelPoly x n = (Polynomial.X + Polynomial.C x) ^ n := by
  have _ : HasUniqueDiv K := inferInstance
  induction n with
  | zero =>
      simp [abelPoly]
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hx, Polynomial.C_1]
  | succ n ih =>
      have hderiv : (abelPoly x (n + 1) - (Polynomial.X + Polynomial.C x) ^ (n + 1)).derivative = 0 := by
        rw [Polynomial.derivative_sub, abelPoly_deriv]
        simp only [Nat.add_sub_cancel]
        rw [ih, Polynomial.derivative_pow,
          Polynomial.derivative_X_add_C, mul_one]
        rw [show n + 1 - 1 = n from by omega]
        ring
      have hnd : (abelPoly x (n + 1) - (Polynomial.X + Polynomial.C x) ^ (n + 1)).natDegree = 0 :=
        Polynomial.derivative_eq_zero.mp hderiv
      have hQ : abelPoly x (n + 1) - (Polynomial.X + Polynomial.C x) ^ (n + 1)
          = Polynomial.C ((abelPoly x (n + 1) - (Polynomial.X + Polynomial.C x) ^ (n + 1)).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hnd
      have hev : Polynomial.eval (-x) (abelPoly x (n + 1) - (Polynomial.X + Polynomial.C x) ^ (n + 1)) = 0 := by
        rw [Polynomial.eval_sub, eval_neg_abelPoly x hx (n + 1) (by omega), Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        rw [Nat.add_sub_cancel]
        rw [S_main x (n + 1) n (by omega)]
        simp
      rw [hQ] at hev
      simp at hev
      have hev' : (abelPoly x (n + 1) - (Polynomial.X + Polynomial.C x) ^ (n + 1)).coeff 0 = 0 := hev
      have hzero : abelPoly x (n + 1) - (Polynomial.X + Polynomial.C x) ^ (n + 1) = 0 := by
        rw [hQ, hev']
        simp
      exact sub_eq_zero.mp hzero

/-- Abel's binomial theorem over a field of characteristic zero. -/
theorem abel_binomial_charZero (K : Type*) [Field K] [CharZero K] (x y : K) (hx : x ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ) * (y - (k : K)) ^ (n - k)
      = (x + y) ^ n := by
  have h := congrArg (Polynomial.eval y) (abelPoly_eq (K := K) x hx n)
  rw [eval_abelPoly] at h
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h
  rw [h, add_comm y x]



open MvPolynomial

/-- The polynomial ring `ℤ[x,y]`. -/
abbrev ZXY : Type := MvPolynomial (Fin 2) ℤ

/-- Its fraction field `ℚ(x,y)`. -/
abbrev KXY : Type := FractionRing ZXY

theorem X0_ne_zero : (MvPolynomial.X 0 : ZXY) ≠ 0 := MvPolynomial.X_ne_zero 0

/-- `ℚ(x,y)` has characteristic zero. -/
instance : CharZero KXY where
  cast_injective := by
    intro m n h
    have h' : algebraMap ZXY KXY ((m : ZXY)) = algebraMap ZXY KXY ((n : ZXY)) := by
      rw [map_natCast, map_natCast]
      exact h
    have h2 : (m : ℤ) = (n : ℤ) := by
      have := congrArg (MvPolynomial.eval (0 : Fin 2 → ℤ)) ((IsFractionRing.injective ZXY KXY) h')
      simpa using this
    exact Nat.cast_injective h2

/-- Split form of the Abel sum as a polynomial in `ℤ[x,y]`:
`y^n + ∑_{k<n} C(n,k+1) x (x+k+1)^k (y-k-1)^{n-k-1}`. -/
noncomputable def abelSplit (n : ℕ) : ZXY :=
  (MvPolynomial.X 1) ^ n +
    ∑ k ∈ range n,
      (n.choose (k + 1) : ZXY) * (MvPolynomial.X 0) *
          ((MvPolynomial.X 0) + ((k + 1 : ℕ) : ZXY)) ^ k *
        ((MvPolynomial.X 1) - ((k + 1 : ℕ) : ZXY)) ^ (n - (k + 1))

/-- The split form is `(x+y)^n` in `ℤ[x,y]`. -/
theorem abelSplit_eq (n : ℕ) : abelSplit n = ((MvPolynomial.X 0) + (MvPolynomial.X 1)) ^ n := by
  have hinj := IsFractionRing.injective ZXY KXY
  set a : KXY := algebraMap ZXY KXY (MvPolynomial.X 0) with ha
  set b : KXY := algebraMap ZXY KXY (MvPolynomial.X 1) with hb
  have hx : a ≠ 0 := by
    intro h0
    refine X0_ne_zero (hinj ?_)
    rw [ha] at h0
    rw [h0, map_zero]
  have hcz := abel_binomial_charZero KXY a b hx n
  rw [Finset.sum_range_succ'] at hcz
  have h0 : (n.choose 0 : KXY) * a * (a + ((0 : ℕ) : KXY)) ^ (((0 : ℕ) : ℤ) - 1) *
      (b - ((0 : ℕ) : KXY)) ^ (n - 0) = b ^ n := by
    have hz : ((0 : ℤ) - 1) = -1 := by norm_num
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero, sub_zero,
      Nat.sub_zero, one_mul, hz, zpow_neg_one]
    rw [mul_inv_cancel₀ hx, one_mul]
  rw [h0] at hcz
  rw [add_comm] at hcz
  have hmap : ∀ k ∈ range n,
      algebraMap ZXY KXY ((n.choose (k + 1) : ZXY) * (MvPolynomial.X 0) *
          ((MvPolynomial.X 0) + ((k + 1 : ℕ) : ZXY)) ^ k *
        ((MvPolynomial.X 1) - ((k + 1 : ℕ) : ZXY)) ^ (n - (k + 1)))
      = (n.choose (k + 1) : KXY) * a * (a + ((k + 1 : ℕ) : KXY)) ^ (((k + 1 : ℕ) : ℤ) - 1) *
        (b - ((k + 1 : ℕ) : KXY)) ^ (n - (k + 1)) := by
    intro k hk
    simp only [map_mul, map_pow, map_add, map_sub, map_natCast, ← ha, ← hb]
    rw [show (((k + 1 : ℕ)) : ℤ) - 1 = (k : ℤ) by push_cast; ring, zpow_natCast]
  have hP : algebraMap ZXY KXY (abelSplit n) =
      b ^ n + ∑ k ∈ range n,
        (n.choose (k + 1) : KXY) * a * (a + ((k + 1 : ℕ) : KXY)) ^ (((k + 1 : ℕ) : ℤ) - 1) *
          (b - ((k + 1 : ℕ) : KXY)) ^ (n - (k + 1)) := by
    simp only [abelSplit, map_add, map_pow, map_sum, ← hb]
    rw [Finset.sum_congr rfl hmap]
  have hR : algebraMap ZXY KXY (((MvPolynomial.X 0) + (MvPolynomial.X 1)) ^ n) = (a + b) ^ n := by
    simp only [map_pow, map_add, ← ha, ← hb]
  exact hinj (hP.trans (hcz.trans hR.symm))

/-- Abel's binomial theorem over an arbitrary field. -/
theorem abel_binomial (K : Type*) [Field K] (x y : K) (hx : x ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ) * (y - (k : K)) ^ (n - k)
      = (x + y) ^ n := by
  classical
  set g : Fin 2 → K := fun i => if (i : ℕ) = 0 then x else y with hg
  have hg0 : g 0 = x := by simp [hg]
  have hg1 : g 1 = y := by simp [hg]
  set φ : ZXY →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) g with hφ
  have hX0 : φ (MvPolynomial.X 0) = x := by rw [hφ]; simp [MvPolynomial.eval₂Hom_X', hg0]
  have hX1 : φ (MvPolynomial.X 1) = y := by rw [hφ]; simp [MvPolynomial.eval₂Hom_X', hg1]
  have hid : φ (abelSplit n) = φ (((MvPolynomial.X 0) + (MvPolynomial.X 1)) ^ n) := by
    rw [abelSplit_eq n]
  have hL : φ (abelSplit n) =
      y ^ n + ∑ k ∈ range n,
        (n.choose (k + 1) : K) * x * (x + ((k + 1 : ℕ) : K)) ^ k *
          (y - ((k + 1 : ℕ) : K)) ^ (n - (k + 1)) := by
    simp only [abelSplit, map_add, map_pow, map_sum, map_mul, map_sub, map_natCast, hX0, hX1]
  have hR : φ (((MvPolynomial.X 0) + (MvPolynomial.X 1)) ^ n) = (x + y) ^ n := by
    simp only [map_pow, map_add, hX0, hX1]
  have hzero : (n.choose 0 : K) * x * (x + ((0 : ℕ) : K)) ^ (((0 : ℕ) : ℤ) - 1) *
      (y - ((0 : ℕ) : K)) ^ (n - 0) = y ^ n := by
    have hz : ((0 : ℤ) - 1) = -1 := by norm_num
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero, sub_zero,
      Nat.sub_zero, one_mul, hz, zpow_neg_one]
    rw [mul_inv_cancel₀ hx, one_mul]
  have hpeel : ∑ k ∈ range (n + 1),
        (n.choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ) * (y - (k : K)) ^ (n - k)
      = y ^ n + ∑ k ∈ range n,
        (n.choose (k + 1) : K) * x * (x + ((k + 1 : ℕ) : K)) ^ k *
          (y - ((k + 1 : ℕ) : K)) ^ (n - (k + 1)) := by
    rw [Finset.sum_range_succ', hzero, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [show (((k + 1 : ℕ)) : ℤ) - 1 = (k : ℤ) by push_cast; ring, zpow_natCast]
  exact hpeel.trans (hL.symm.trans (hid.trans hR))



/-! ## Low-`n` checks -/

/-- The `k = 0` summand of the Abel sum, in general form. -/
theorem abel_summand_zero (K : Type*) [Field K] (x y : K) (hx : x ≠ 0) (n : ℕ) :
    (n.choose 0 : K) * x * (x + (0 : K)) ^ (-1 : ℤ) * (y - (0 : K)) ^ (n - 0) = y ^ n := by
  simp [mul_inv_cancel₀ hx]

/-- The `k = n` summand of the Abel sum, in general form. -/
theorem abel_summand_last (K : Type*) [Field K] (x y : K) (n : ℕ) :
    (n.choose n : K) * x * (x + (n : K)) ^ ((n : ℕ) - 1 : ℤ) * (y - (n : K)) ^ (n - n)
      = x * (x + (n : K)) ^ ((n : ℕ) - 1 : ℤ) := by
  simp

/-- The case `n = 0`. -/
theorem abel_binomial_zero (K : Type*) [Field K] (x y : K) (hx : x ≠ 0) :
    ∑ k ∈ range 1,
        (((0 : ℕ).choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ)
          * (y - (k : K)) ^ ((0 : ℕ) - k)) = (x + y) ^ 0 := by
  rw [sum_range_one]
  simp [mul_inv_cancel₀ hx]

/-- The case `n = 1`. -/
theorem abel_binomial_one (K : Type*) [Field K] (x y : K) (hx : x ≠ 0) :
    ∑ k ∈ range 2,
        (((1 : ℕ).choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ)
          * (y - (k : K)) ^ ((1 : ℕ) - k)) = (x + y) ^ 1 := by
  rw [sum_range_succ, sum_range_one]
  simp [mul_inv_cancel₀ hx]
  ring

/-- The case `n = 2`. -/
theorem abel_binomial_two (K : Type*) [Field K] (x y : K) (hx : x ≠ 0) :
    ∑ k ∈ range 3,
        (((2 : ℕ).choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ)
          * (y - (k : K)) ^ ((2 : ℕ) - k)) = (x + y) ^ 2 := by
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  simp [mul_inv_cancel₀ hx]
  ring

/-- The case `n = 3`. -/
theorem abel_binomial_three (K : Type*) [Field K] (x y : K) (hx : x ≠ 0) :
    ∑ k ∈ range 4,
        (((3 : ℕ).choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ)
          * (y - (k : K)) ^ ((3 : ℕ) - k)) = (x + y) ^ 3 := by
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  simp [mul_inv_cancel₀ hx]
  ring

#print axioms abel_binomial
#print axioms abel_binomial_charZero
#check @abel_binomial

#print axioms abel_binomial
