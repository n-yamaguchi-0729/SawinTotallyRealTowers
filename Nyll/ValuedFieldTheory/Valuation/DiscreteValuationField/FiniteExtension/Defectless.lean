/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.Extensions
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import StacksFrontier.RingTheory.DiscreteValuationRing.FundamentalIdentity

/-!
# Defectlessness from a finite extension of valuation rings

The local Dedekind fundamental identity only needs discretely valued fields.
Completeness and Henselianity play no role once the target valuation ring is a
finite module over the base valuation ring.
-/

@[expose] public section

noncomputable section

namespace ValuationTheory.DiscreteValuationField.ValuedExtension

universe u v w x

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]

/-- A valued extension of discretely valued fields is defectless when its
target valuation ring is finite over the base valuation ring. -/
theorem isDefectless_of_moduleFinite
    (base : DVF.{u, v} K) (target : DVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    IsDefectless base target := by
  let V := base.valuationSubring
  let W := target.valuationSubring
  let : IsDiscreteValuationRing V := base.valuationSubring_isDiscreteValuationRing
  let : IsDiscreteValuationRing W := target.valuationSubring_isDiscreteValuationRing
  let : IsFractionRing V K := base.valuationSubring_isFractionRing
  let : IsFractionRing W L := target.valuationSubring_isFractionRing
  let : FaithfulSMul V W := FaithfulSMul.of_field_isFractionRing V W K L
  let : Module.IsTorsionFree V W :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (integerMap_injective base target)
  let : IsLocalHom (algebraMap V W) := ⟨fun a ↦ (integerMap_isUnit_iff base target a).mp⟩
  exact (Stacks.DiscreteValuationRing.Ramification.ramificationIdx_mul_inertiaDeg_eq_finrank
    V W K L).symm

/-- The fundamental identity with the residue factor expressed as a field degree. -/
theorem finite_residue_and_finrank_eq_of_moduleFinite
    (base : DVF.{u, v} K) (target : DVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    FiniteDimensional base.residueField target.residueField ∧
      Module.finrank K L = ramificationIndex base target *
        Module.finrank base.residueField target.residueField := by
  have : target.maximalIdeal.LiesOver base.maximalIdeal :=
    ⟨(maximalIdeal_comap_integerMap_eq base target).symm⟩
  have hpos := Ideal.inertiaDeg_pos target.maximalIdeal base.valuationSubring
  have h := isDefectless_of_moduleFinite base target
  rw [IsDefectless, degree_eq_finrank, residueDegree] at h
  rw [Ideal.inertiaDeg_eq_of_isMaximal base.maximalIdeal target.maximalIdeal] at hpos h
  exact ⟨FiniteDimensional.of_finrank_pos hpos, h⟩

end ValuationTheory.DiscreteValuationField.ValuedExtension

end
