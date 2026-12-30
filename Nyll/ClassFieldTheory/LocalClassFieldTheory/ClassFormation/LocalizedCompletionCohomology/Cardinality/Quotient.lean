/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Cardinality.Trivial
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Algebra
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalBlocks.Induced
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Valuation.Completion.FiniteLocalization
public import Nyll.GaloisCohomology.Cyclic.Herbrand.HerbrandLowDegree.Core
public import Nyll.GaloisCohomology.Cyclic.Herbrand.Induced
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Finite
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Cardinality.H0
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Cardinality.HMinusOne
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldLocalization
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion

/-!
# Localized-units Herbrand quotient
-/



@[expose] public section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology
open CyclicCohomology.ProfiniteCohomology.Herbrand
open scoped TensorProduct

noncomputable section

namespace LocalClassFieldTheory

section LocalTateComparison

variable {k ell : Type}
    [Field k] [Field ell] [Algebra k ell]
    [FiniteDimensional k ell] [IsGalois k ell]

theorem localUnits_herbrandQuotient_eq_localDegree
    (vK : AbsoluteValue k ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK ell)
    (σ : ell ≃ₐ[k] ell)
    (hgen : ∀ τ : ell ≃ₐ[k] ell,
      τ ∈ Subgroup.zpowers σ)
    [ValuativeRel vK.Completion]
    [IsNonarchimedeanLocalField vK.Completion] :
    let hK : Algebra k w.val.Completion :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := k) w.val
    let _ : SMul k w.val.Completion := hK.toSMul
    let _ : Algebra vK.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra vK w.val w.property
    let _ : Algebra k (LocalizedCompletion vK w) :=
      localizedCompletionGlobalAlgebra vK w
    let _ : IsScalarTower k vK.Completion (LocalizedCompletion vK w) :=
      localizedCompletionIsScalarTower vK w
    let _ : FiniteDimensional vK.Completion
        (LocalizedCompletion vK w) :=
      localizedCompletionModuleFinite vK hvK w
    let _ : IsGalois vK.Completion
        (LocalizedCompletion vK w) :=
      HilbertRamification.algebraicLocalization_isGalois vK w
    let _ : Fintype (absoluteValueDecompositionGroup k w.val) :=
      Fintype.ofFinite _
    let _ : MulDistribMulAction (absoluteValueDecompositionGroup k w.val)
        (LocalizedCompletion vK w)ˣ :=
      decompositionGroupLocalUnitsAction vK hvK w
    let _ : Finite
        (HerbrandH0
          (absoluteValueDecompositionGroup k w.val)
          (LocalizedCompletion vK w)ˣ) :=
      localHerbrandH0Finite vK hvK w σ hgen
    let _ : Finite
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup k w.val)
          (LocalizedCompletion vK w)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup k w.val)
            σ hgen)) :=
      localHerbrandHMinusOneFinite
        vK hvK w σ hgen
    herbrandQuotient
        (G := absoluteValueDecompositionGroup k w.val)
        (A := (LocalizedCompletion vK w)ˣ)
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup k w.val)
          σ hgen) =
      (Module.finrank vK.Completion
        (LocalizedCompletion vK w) : ℚ) := by
  intro hK hSMulK hCompletion hGlobal hTower hFinite hGalois hFintype hAction
    hFiniteH0 hFiniteHMinusOne
  rw [herbrandQuotient_eq_card_ratio,
    localHerbrandH0_card_eq_localDegree
      vK hvK w σ hgen,
    localHerbrandHMinusOne_card_eq_one
      vK hvK w σ hgen, Nat.cast_one, div_one]


end LocalTateComparison

end LocalClassFieldTheory
