/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! # Valuation rings containing a Dedekind domain are its localizations -/

@[expose] public section

open IsDedekindDomain

/-- Membership in the actual valuation subring can be witnessed by clearing a denominator
outside the prime. -/
theorem IsDedekindDomain.HeightOneSpectrum.mem_valuationSubringAtPrime_iff
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (x : K) :
    x ∈ v.valuationSubringAtPrime K ↔
      ∃ a s : R, s ∉ v.asIdeal ∧ x * algebraMap R K s = algebraMap R K a := by
  rw [v.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨a, s, h⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
    exact ⟨a, s, s.property, h⟩
  · rintro ⟨a, s, hs, h⟩
    have hval := congrArg (v.valuation K) h
    rw [map_mul, (v.valuation_eq_one_iff_notMem (K := K)).mpr hs, mul_one] at hval
    exact hval.trans_le (v.valuation_le_one a)

theorem ValuationSubring.exists_eq_valuationSubringAtPrime_of_forall_algebraMap_mem
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (V : ValuationSubring K) (hRV : ∀ r : R, algebraMap R K r ∈ V) (hV : V ≠ ⊤) :
    ∃ v : HeightOneSpectrum R, V = v.valuationSubringAtPrime K ∧
      ∀ r : R, r ∈ v.asIdeal ↔ algebraMap R K r ∈ V.nonunits := by
  let f : R →+* V := (algebraMap R K).codRestrict V.toSubring hRV
  let P : Ideal R := (IsLocalRing.maximalIdeal V).comap f
  have hP : P.IsPrime := (IsLocalRing.maximalIdeal V).comap_isPrime f
  have hmem (r : R) : r ∈ P ↔ algebraMap R K r ∈ V.nonunits :=
    V.coe_mem_nonunits_iff.symm
  have hinv (b : R) (hb : b ∉ P) : (algebraMap R K b)⁻¹ ∈ V :=
    Submonoid.inv_mem_of_isUnit (IsLocalRing.notMem_maximalIdeal.mp
      (show f b ∉ IsLocalRing.maximalIdeal V from hb))
  have hP0 : P ≠ ⊥ := by
    intro h
    apply hV
    have hu (b : nonZeroDivisors R) : IsUnit (f b) := by
      apply IsLocalRing.notMem_maximalIdeal.mp
      change (b : R) ∉ P
      rw [h, Ideal.mem_bot]
      exact nonZeroDivisors.ne_zero b.property
    let j : K →+* V := IsLocalization.lift hu
    have hj : V.subtype.comp j = RingHom.id K := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors R)
      ext a
      change V.subtype (j (algebraMap R K a)) = algebraMap R K a
      rw [IsLocalization.lift_eq hu]
      rfl
    apply top_unique
    intro x _
    have he : ((j x : V) : K) = x := RingHom.congr_fun hj x
    exact he ▸ (j x).property
  let v : HeightOneSpectrum R := ⟨P, hP, hP0⟩
  let W := v.valuationSubringAtPrime K
  have hWV : W ≤ V := by
    intro x hx
    obtain ⟨a, b, hb, hab⟩ := (v.mem_valuationSubringAtPrime_iff x).mp hx
    have hb0 : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2
      (fun e ↦ hb (e.symm ▸ Ideal.zero_mem v.asIdeal))
    have he : x = algebraMap R K a * (algebraMap R K b)⁻¹ :=
      eq_mul_inv_iff_mul_eq₀ hb0 |>.mpr hab
    exact he.symm ▸ V.mul_mem _ _ (hRV a) (hinv b hb)
  exact ⟨v, (W.eq_of_le_of_ne_top hWV hV).symm, hmem⟩
