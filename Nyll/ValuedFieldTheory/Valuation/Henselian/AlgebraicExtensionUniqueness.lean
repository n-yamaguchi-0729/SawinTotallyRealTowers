/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Nyll.ValuedFieldTheory.Valuation.Henselian.AlgebraicIntegralClosure
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.UniqueValuationSubring
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
import Nyll.ValuedFieldTheory.Valuation.UniqueRing

/-!
# Uniqueness over an algebraic extension of a Henselian valued field

The integral closure is an actual valuation ring. Every extension valuation
has this ring of integers, so any two extension valuations are equivalent.
-/

@[expose] public section

namespace ValuationTheory.Henselian

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  (V : ValuationSubring K) [HenselianRing V (IsLocalRing.maximalIdeal V)]

/-- The valuation ring of any algebraic extension valuation is the actual
integral closure of the Henselian base valuation ring. -/
theorem valuationSubring_eq_integralClosure_of_henselianRing
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : _root_.Valuation L Γ) [V.valuation.HasExtension w] :
    w.valuationSubring.toSubring = (integralClosure V L).toSubring := by
  have hval : ∀ z : L,
      z ∈ (integralClosure V.valuation.valuationSubring L).toSubring ∨
      z⁻¹ ∈ (integralClosure V.valuation.valuationSubring L).toSubring := by
    rw [ValuationSubring.valuationSubring_valuation]
    exact integralClosure_mem_or_inv_of_henselianRing (L := L) V
  have h := congrArg ValuationSubring.toSubring
    (open _root_.DiscreteValuationField.Valuation in
      normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv V hval w)
  change w.valuationSubring.toSubring =
    (integralClosure V.valuation.valuationSubring L).toSubring at h
  rw [ValuationSubring.valuationSubring_valuation] at h
  exact h

/-- Extension valuations over a Henselian base have the same valuation ring. -/
theorem valuationSubring_eq_of_henselianRing
    {Γ₁ Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (w₁ : _root_.Valuation L Γ₁) (w₂ : _root_.Valuation L Γ₂)
    [V.valuation.HasExtension w₁] [V.valuation.HasExtension w₂] :
    w₁.valuationSubring = w₂.valuationSubring := by
  have h := (valuationSubring_eq_integralClosure_of_henselianRing V w₁).trans
    (valuationSubring_eq_integralClosure_of_henselianRing V w₂).symm
  exact SetLike.ext (fun z => SetLike.ext_iff.mp h z)

end ValuationTheory.Henselian

open ValuationTheory.DiscreteValuationField.Valuation ValuationTheory.Valuations in
/-- A Henselian discrete valuation ring extends faithfully flatly and integrally
inside an algebraic extension of its fraction field. -/
theorem ValuationSubring.faithfullyFlat_and_isIntegral_of_henselianLocalRing_comap
    {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (A : ValuationSubring L)
    [HenselianLocalRing ↥(A.comap (algebraMap K L))]
    [IsDiscreteValuationRing ↥(A.comap (algebraMap K L))]
    [Algebra ↥(A.comap (algebraMap K L)) ↥A]
    (halg : ∀ x : ↥(A.comap (algebraMap K L)),
      ((algebraMap ↥(A.comap (algebraMap K L)) ↥A x : ↥A) : L) = algebraMap K L (x : K)) :
    Module.FaithfullyFlat ↥(A.comap (algebraMap K L)) ↥A ∧
      Algebra.IsIntegral ↥(A.comap (algebraMap K L)) ↥A := by
  let V := A.comap (algebraMap K L)
  have extension : V.valuation.HasExtension A.valuation := by
    apply hasExtension_valuation_of_valuationSubring_pullback
    intro x
    simp only [ValuationSubring.valuationSubring_valuation, ValuationSubring.mem_toSubring,
      V, ValuationSubring.mem_comap]
  have hmap : algebraMap V A = A.comapHom (algebraMap K L) :=
    RingHom.ext fun x ↦ Subtype.ext (halg x)
  have hlocal : IsLocalHom (algebraMap V A) := by
    rw [hmap]
    infer_instance
  have hinj : Function.Injective (algebraMap V A) := by
    rw [hmap]
    have hcomp : Function.Injective ((Subtype.val : A → L) ∘ A.comapHom (algebraMap K L)) :=
      (algebraMap K L).injective.comp V.subtype_injective
    exact Function.Injective.of_comp hcomp
  let : IsScalarTower V A L := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap V L x = ((algebraMap V A x : A) : L)
    rw [halg, IsScalarTower.algebraMap_apply V K L, ValuationSubring.algebraMap_apply]
  have hclosure :=
    ValuationTheory.Henselian.valuationSubring_eq_integralClosure_of_henselianRing V A.valuation
  refine ⟨?_, ⟨fun a ↦ ?_⟩⟩
  · let : Module.IsTorsionFree V A := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  · apply IsIntegral.tower_bot (A := ↥A) (B := L) Subtype.val_injective
    change (a : L) ∈ (integralClosure V L).toSubring
    rw [← hclosure, ValuationSubring.valuationSubring_valuation]
    exact a.property
