/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Algebra
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion

/-!
# A generator of a localized finite Galois group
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

universe u v

variable {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L]

/-- The canonical finite structure on the decomposition group used by the
localized low-degree cohomology calculations. -/
@[reducible]
noncomputable def localizedCompletionDecompositionGroupFintype
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) :
    Fintype (absoluteValueDecompositionGroup K w.val) :=
  Fintype.ofFinite _

/-- A generator of the localized Galois group induced by a chosen generator
of the global cyclic Galois group. -/
noncomputable def localizedCompletionGaloisGenerator
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let hK : Algebra K w.val.Completion :=
      AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let _ : SMul K w.val.Completion := hK.toSMul
    let _ : Algebra vK.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra vK w.val w.property
    LocalizedCompletion vK w ≃ₐ[vK.Completion]
      LocalizedCompletion vK w := by
  intro hK hSMulK hCompletion
  exact (decompositionGroupEquivAlgebraicLocalizationAut vK hvK w)
    (subgroupGeneratorOfGenerator (absoluteValueDecompositionGroup K w.val) σ hgen)

theorem localizedCompletionGaloisGenerator_generates
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let hK : Algebra K w.val.Completion :=
      AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let _ : SMul K w.val.Completion := hK.toSMul
    let _ : Algebra vK.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra vK w.val w.property
    ∀ τ : LocalizedCompletion vK w ≃ₐ[vK.Completion]
        LocalizedCompletion vK w,
      τ ∈ Subgroup.zpowers
        (localizedCompletionGaloisGenerator
          vK hvK w σ hgen) := by
  intro hK hSMulK hCompletion
  let H := absoluteValueDecompositionGroup K w.val
  let e :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let δ :=
    subgroupGeneratorOfGenerator H σ hgen
  intro τ
  rw [show localizedCompletionGaloisGenerator
      vK hvK w σ hgen = e δ from rfl]
  change τ ∈ Subgroup.zpowers (e.toMonoidHom δ)
  rw [← MonoidHom.map_zpowers e.toMonoidHom δ]
  refine ⟨e.symm τ, ?_, e.apply_symm_apply τ⟩
  exact subgroupGeneratorOfGenerator_generates
    H σ hgen (e.symm τ)

end LocalClassFieldTheory
