module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Ring.Basic

@[expose] public section

open scoped BigOperators

namespace EdgeCopyTransfer

/-- The two signed constraints per action bound the largest upward change
in a payoff with two action coefficients in the unit interval. -/
theorem signedMassPayoff (a0 a1 d0 d1 ν : ℝ)
    (hν : 0 ≤ ν)
    (ha0 : 0 ≤ a0 ∧ a0 ≤ 1) (ha1 : 0 ≤ a1 ∧ a1 ≤ 1)
    (hd0 : -ν ≤ d0 ∧ d0 ≤ ν) (hd1 : -ν ≤ d1 ∧ d1 ≤ ν) :
    (a0 * d0 + a1 * d1) / 6 ≤ ν / 3 := by
  have h0 : a0 * d0 ≤ ν := by
    calc
      a0 * d0 ≤ a0 * ν := mul_le_mul_of_nonneg_left hd0.2 ha0.1
      _ ≤ 1 * ν := mul_le_mul_of_nonneg_right ha0.2 hν
      _ = ν := one_mul _
  have h1 : a1 * d1 ≤ ν := by
    calc
      a1 * d1 ≤ a1 * ν := mul_le_mul_of_nonneg_left hd1.2 ha1.1
      _ ≤ 1 * ν := mul_le_mul_of_nonneg_right ha1.2 hν
      _ = ν := one_mul _
  calc
    (a0 * d0 + a1 * d1) / 6 ≤ (ν + ν) / 6 :=
      div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
    _ = ν / 3 := by ring1

/-- Finite outgoing-edge aggregation and the exact source-scale bound. -/
theorem decodeOneThird {ι : Type*} (S : Finset ι) (e ν U : ℝ)
    (hdeg : S.card ≤ 3) (he : 0 ≤ e) (hν : 0 ≤ ν)
    (actual cur trial a0 a1 d0 d1 : ι → ℝ)
    (hactual : U = ∑ j ∈ S, actual j)
    (hLeft : ∀ j ∈ S, actual j ≤ cur j + e)
    (hRight :
       (∑ j ∈ S, (trial j - (a0 j * d0 j + a1 j * d1 j) / 3)) ≤ U + e)
    (ha0 : ∀ j ∈ S, 0 ≤ a0 j ∧ a0 j ≤ 1)
    (ha1 : ∀ j ∈ S, 0 ≤ a1 j ∧ a1 j ≤ 1)
    (hd0 : ∀ j ∈ S, -ν ≤ d0 j ∧ d0 j ≤ ν)
    (hd1 : ∀ j ∈ S, -ν ≤ d1 j ∧ d1 j ≤ ν) :
    3 * ((∑ j ∈ S, trial j) - (∑ j ∈ S, cur j)) ≤ 12 * e + 6 * ν := by
  have hL : U ≤ (∑ j ∈ S, cur j) + (S.card : ℝ) * e := by
    rw [hactual]
    calc
      (∑ j ∈ S, actual j) ≤ ∑ j ∈ S, (cur j + e) :=
        Finset.sum_le_sum hLeft
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  have hShift : (∑ j ∈ S, (a0 j * d0 j + a1 j * d1 j) / 3) ≤
      (S.card : ℝ) * (2 * ν / 3) := by
    calc
      (∑ j ∈ S, (a0 j * d0 j + a1 j * d1 j) / 3) ≤ ∑ _j ∈ S, 2 * ν / 3 :=
        Finset.sum_le_sum fun j hj => by
          have h := signedMassPayoff (a0 j) (a1 j) (d0 j) (d1 j) ν hν
            (ha0 j hj) (ha1 j hj) (hd0 j hj) (hd1 j hj)
          calc
            (a0 j * d0 j + a1 j * d1 j) / 3 =
                2 * ((a0 j * d0 j + a1 j * d1 j) / 6) := by ring1
            _ ≤ 2 * (ν / 3) := mul_le_mul_of_nonneg_left h (by norm_num)
            _ = 2 * ν / 3 := by ring1
      _ = _ := by simp [nsmul_eq_mul]
  have hdegR : (S.card : ℝ) ≤ 3 := by
    simpa using (Nat.cast_le (α := ℝ)).2 hdeg
  have heDeg : (S.card : ℝ) * e ≤ 3 * e :=
    mul_le_mul_of_nonneg_right hdegR he
  have hνDeg : (S.card : ℝ) * (2 * ν / 3) ≤ 2 * ν := by
    calc
      (S.card : ℝ) * (2 * ν / 3) ≤ 3 * (2 * ν / 3) :=
        mul_le_mul_of_nonneg_right hdegR
          (div_nonneg (mul_nonneg (by norm_num) hν) (by norm_num))
      _ = 2 * ν := by ring1
  have hTrial : (∑ j ∈ S, trial j) ≤
      U + e + (∑ j ∈ S, (a0 j * d0 j + a1 j * d1 j) / 3) := by
    let shift := fun j => (a0 j * d0 j + a1 j * d1 j) / 3
    calc
      (∑ j ∈ S, trial j) = ∑ j ∈ S, ((trial j - shift j) + shift j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [sub_add_cancel]
      _ = (∑ j ∈ S, (trial j - shift j)) + (∑ j ∈ S, shift j) :=
        Finset.sum_add_distrib
      _ ≤ U + e + (∑ j ∈ S, shift j) := add_le_add hRight le_rfl
  have hGap : (∑ j ∈ S, trial j) - (∑ j ∈ S, cur j) ≤ 4 * e + 2 * ν := by
    apply sub_le_iff_le_add.mpr
    calc
      (∑ j ∈ S, trial j) ≤ U + e +
          (∑ j ∈ S, (a0 j * d0 j + a1 j * d1 j) / 3) := hTrial
      _ ≤ ((∑ j ∈ S, cur j) + 3 * e + e) + 2 * ν :=
        add_le_add
          (add_le_add ((hL.trans (add_le_add le_rfl heDeg))) (le_refl e))
          (hShift.trans hνDeg)
      _ = (4 * e + 2 * ν) + (∑ j ∈ S, cur j) := by ring1
  calc
    3 * ((∑ j ∈ S, trial j) - (∑ j ∈ S, cur j)) ≤ 3 * (4 * e + 2 * ν) :=
      mul_le_mul_of_nonneg_left hGap (by norm_num)
    _ = 12 * e + 6 * ν := by ring1

theorem scalarDecode (gap e ν target : ℝ)
    (hgap : gap ≤ 12 * e + 6 * ν) (he : e ≤ target / 24)
    (hν : ν ≤ target / 12) : gap ≤ target := by
  calc
    gap ≤ 12 * e + 6 * ν := hgap
    _ ≤ 12 * (target / 24) + 6 * (target / 12) :=
      add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
        (mul_le_mul_of_nonneg_left hν (by norm_num))
    _ = target := by ring1

end EdgeCopyTransfer

#print axioms EdgeCopyTransfer.signedMassPayoff
#print axioms EdgeCopyTransfer.decodeOneThird
#print axioms EdgeCopyTransfer.scalarDecode
