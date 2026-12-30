/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # A polynomial normalized by a coefficient of maximal value -/

@[expose] public section

namespace ValuationSubring

open Polynomial

/-- Dividing by a coefficient of maximal value gives a polynomial over the valuation ring
with a coefficient equal to one. -/
theorem exists_lift_with_unit_coefficient_of_ne_zero {L : Type*} [Field L]
    (A : ValuationSubring L) {p : Polynomial L} (hp : p ≠ 0) :
    ∃ (q : Polynomial A) (i : ℕ), p.coeff i ≠ 0 ∧ q.coeff i = 1 ∧
      q.map A.subtype = C (p.coeff i)⁻¹ * p ∧
      ∀ j, A.valuation (p.coeff j) ≤ A.valuation (p.coeff i) := by
  classical
  obtain ⟨i, hi, himax⟩ := p.support.exists_max_image (fun j => A.valuation (p.coeff j))
    (support_nonempty.mpr hp)
  have hi₀ : p.coeff i ≠ 0 := mem_support_iff.mp hi
  have hmax (j : ℕ) : A.valuation (p.coeff j) ≤ A.valuation (p.coeff i) := by
    by_cases hj : j ∈ p.support
    · exact himax j hj
    · rw [notMem_support_iff.mp hj, map_zero]
      exact zero_le
  have hlift : C (p.coeff i)⁻¹ * p ∈ Polynomial.lifts A.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    have hj : (C (p.coeff i)⁻¹ * p).coeff j ∈ A := by
      rw [coeff_C_mul, ← A.valuation_le_one_iff, map_mul, map_inv₀, mul_comm,
        mul_inv_le_iff₀ (A.valuation.pos_iff.mpr hi₀), one_mul]
      exact hmax j
    exact ⟨⟨_, hj⟩, rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp hlift
  have he := congrArg (fun r : Polynomial L => r.coeff i) hq
  change (q.map A.subtype).coeff i = (C (p.coeff i)⁻¹ * p).coeff i at he
  rw [coeff_map, coeff_C_mul, inv_mul_cancel₀ hi₀] at he
  exact ⟨q, i, hi₀, A.subtype_injective (he.trans (map_one A.subtype).symm), hq, hmax⟩

/-- A nonzero polynomial has a scalar multiple over the valuation ring with nonzero reduction. -/
theorem exists_map_subtype_eq_C_inv_mul_and_map_residue_ne_zero
    {L : Type*} [Field L] (A : ValuationSubring L)
    (q₁ : Polynomial L) (hq₁ : q₁ ≠ 0) :
    ∃ q : Polynomial A, ∃ c : L, c ≠ 0 ∧
      (q.map A.subtype = Polynomial.C c⁻¹ * q₁) ∧ q.map (IsLocalRing.residue A) ≠ 0 := by
  obtain ⟨q, i, hi, hqi, hq, -⟩ := A.exists_lift_with_unit_coefficient_of_ne_zero hq₁
  refine ⟨q, q₁.coeff i, hi, hq, fun hzero => ?_⟩
  have h := congrArg (fun r : Polynomial (IsLocalRing.ResidueField A) => r.coeff i) hzero
  change (q.map (IsLocalRing.residue A)).coeff i = (0 : Polynomial _).coeff i at h
  rw [coeff_map, hqi, map_one, coeff_zero] at h
  exact one_ne_zero h

end ValuationSubring
