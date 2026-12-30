/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionField
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionGroup
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.ValuationSubring

/-!
# Decomposition-field extension comparison

This file starts with clause (i): the restriction of `w` to its decomposition
field has a unique extension back to `L`.  The proof works for finite or
infinite Galois extensions and for archimedean or nonarchimedean valuations.
-/



@[expose] public section

noncomputable section

universe u v

namespace AlgebraicNumberTheory
namespace Valuations

/-- Restriction of an absolute value on `L` to an intermediate field. -/
def absoluteValueRestrictIntermediateField
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (w : AbsoluteValue L ℝ) (E : IntermediateField K L) : AbsoluteValue E ℝ :=
  w.comp (f := algebraMap E L) (algebraMap E L).injective

@[simp] theorem absoluteValueRestrictIntermediateField_apply
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (w : AbsoluteValue L ℝ) (E : IntermediateField K L) (x : E) :
    absoluteValueRestrictIntermediateField w E x = w (x : L) :=
  rfl

/-- Restricting an extension to an intermediate field that contains the base
preserves nontriviality. -/
theorem absoluteValueRestrictIntermediateField_isNontrivial
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) (E : IntermediateField K L) :
    (absoluteValueRestrictIntermediateField w.val E).IsNontrivial := by
  rcases hvK with ⟨a, ha, hva⟩
  refine ⟨algebraMap K E a, ?_, ?_⟩
  · intro hzero
    apply ha
    apply (algebraMap K E).injective
    simpa using hzero
  change w.val (algebraMap E L (algebraMap K E a)) ≠ 1
  rw [← IsScalarTower.algebraMap_apply K E L, w.property a]
  exact hva

/-- Regard `w` as an exact extension of its restriction to an intermediate
field. -/
def absoluteValueExtensionOverRestriction
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (w : AbsoluteValue L ℝ) (E : IntermediateField K L) :
    AbsoluteValueExtension
      (absoluteValueRestrictIntermediateField w E) L :=
  ⟨w, fun _ => rfl⟩

/-- The decomposition-field extension comparison: `w|Z_w` has exactly one
extension to `L`. -/
theorem decompositionField_unique_extension_over_decompositionField
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (w' : AbsoluteValueExtension
      (absoluteValueRestrictIntermediateField w.val
        (HilbertRamification.absoluteValueDecompositionField K w.val)) L) :
    w' = absoluteValueExtensionOverRestriction w.val
      (HilbertRamification.absoluteValueDecompositionField K w.val) := by
  let Z := HilbertRamification.absoluteValueDecompositionField K w.val
  let wZ := absoluteValueRestrictIntermediateField w.val Z
  let wLZ : AbsoluteValueExtension wZ L :=
    absoluteValueExtensionOverRestriction w.val Z
  have hwZ : wZ.IsNontrivial :=
    absoluteValueRestrictIntermediateField_isNontrivial vK hvK w Z
  rcases absoluteValueConjugacy wZ hwZ wLZ w' with ⟨σ, hσ⟩
  let σK : L ≃ₐ[K] L :=
    RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
      (K := K) (M := Z) σ
  have hfix : σK ∈ Z.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let z : Z := ⟨x, hx⟩
    simpa [σK, z,
      RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars]
      using σ.commutes z
  have hD : σK ∈ HilbertRamification.absoluteValueDecompositionGroup K w.val := by
    rw [← HilbertRamification.absoluteValueDecompositionField_fixingSubgroup_eq K w.val]
    exact hfix
  have hstab :
      absoluteValueExtensionConjugate vK w σK = w :=
    (HilbertRamification.mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      vK hvK w σK).mp hD
  apply Subtype.ext
  have hw' := congrArg Subtype.val hσ
  calc
    w'.val = (absoluteValueExtensionConjugate wZ wLZ σ).val := hw'
    _ = (absoluteValueExtensionConjugate vK w σK).val := rfl
    _ = w.val := congrArg Subtype.val hstab

end Valuations
end AlgebraicNumberTheory
