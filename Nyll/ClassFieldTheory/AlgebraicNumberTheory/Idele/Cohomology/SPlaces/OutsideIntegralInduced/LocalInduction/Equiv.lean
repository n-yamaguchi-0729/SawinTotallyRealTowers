/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.CompletionIntegers

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.LocalInduction.Action
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.LocalInduction.Spine
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.CompletionTransport
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalBlocks.Tensor

/-!
# Integral local induction equivalence

This leaf identifies the product of completed integer-unit groups with the
induced integer-unit module.
-/



@[expose] public section

open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section IntegralInduction

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (hvKna : IsNonarchimedean (vK : K → ℝ))
    (w : AbsoluteValueExtension vK L)

/-- The product of all local integer-unit groups from the canonical local tensor decomposition,
rewritten
as the induced integer-unit module at a chosen extension. -/
noncomputable def completionProductIntegerUnitsEquivInducedModule :
    let _ : Algebra K w.val.Completion :=
      LocalInductionInternal.extensionCompletionAlgebra vK w
    let _ : SMul K w.val.Completion :=
      LocalInductionInternal.extensionCompletionSMul vK w
    let _ : Algebra vK.Completion w.val.Completion :=
      LocalInductionInternal.completionAlgebra vK w
    let _ : Valued vK.Completion ℝ≥0 :=
      LocalInductionInternal.baseValued vK hvKna
    let _ : ValuativeRel vK.Completion :=
      LocalInductionInternal.baseValuativeRel vK hvKna
    let _ : Valued (LocalizedCompletion vK w) ℝ≥0 :=
      LocalInductionInternal.localizedValued vK w hvKna
    let _ : ValuativeRel (LocalizedCompletion vK w) :=
      LocalInductionInternal.localizedValuativeRel vK w hvKna
    let _ : Valuation.HasExtension
        (ValuativeRel.valuation vK.Completion)
        (ValuativeRel.valuation (LocalizedCompletion vK w)) :=
      LocalInductionInternal.valuationHasExtension vK w hvKna
    let _ : IsIntegralClosure
        𝒪[LocalizedCompletion vK w] 𝒪[vK.Completion] (LocalizedCompletion vK w) :=
      LocalInductionInternal.isIntegralClosure vK w hvK hvKna
    let _ : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.val) 𝒪[LocalizedCompletion vK w]ˣ :=
      decompositionGroupLocalizedIntegerUnitsAction
        (vK := vK) (hvK := hvK) (hvKna := hvKna) (w := w)
    (∀ w' : AbsoluteValueExtension vK L,
      (absoluteValueCompletionIntegers w'.val
        (absoluteValueExtension_isNonarchimedean vK hvKna w'))ˣ) ≃*
      CyclicCohomology.InducedModule
        (B := 𝒪[LocalizedCompletion vK w]ˣ)
        (absoluteValueDecompositionGroup K w.val) := by
  intro hBaseAlgebra hBaseSMul hCompletionAlgebra hBaseValued hBaseRel
    hLocalValued hLocalRel hExtension hClosure hIntegerAction
  let reindex :=
    Equiv.piCongrLeft'
      (fun w' : AbsoluteValueExtension vK L =>
        (absoluteValueCompletionIntegers w'.val
          (absoluteValueExtension_isNonarchimedean
            vK hvKna w'))ˣ)
      (rightCosetExtensionEquiv vK hvK w).symm
  let reindexMul :
      (∀ w' : AbsoluteValueExtension vK L,
        (absoluteValueCompletionIntegers w'.val
          (absoluteValueExtension_isNonarchimedean
            vK hvKna w'))ˣ) ≃*
        (∀ q : InducedRightCosets
            (absoluteValueDecompositionGroup K w.val),
          (absoluteValueCompletionIntegers
            (rightCosetExtensionEquiv vK hvK w q).val
            (absoluteValueExtension_isNonarchimedean
              vK hvKna
              (rightCosetExtensionEquiv vK hvK w q)))ˣ) :=
    { reindex with
      map_mul' := by
        intro x y
        funext q
        rfl }
  exact
    reindexMul.trans
      ((MulEquiv.piCongrRight fun q :
          InducedRightCosets (absoluteValueDecompositionGroup K w.val) =>
        Units.mapEquiv
          (rightCosetCompletionIntegersRingEquivLocalized
            vK hvK w hvKna q).toMulEquiv).trans
        (inducedRightCosetCoordinates
          (absoluteValueDecompositionGroup K w.val)).symm)

end IntegralInduction
