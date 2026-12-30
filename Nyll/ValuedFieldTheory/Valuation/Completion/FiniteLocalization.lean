/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Valuation.Completion.AbsoluteValueExtensions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Maps
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion

/-!
# Finite localizations inside metric completions

For a finite extension `L / K`, the localization `L K_v` inside
the metric completion `L_w` is already all of `L_w`.  The proof uses no
separability: the image of `K_v ⊗_K L` is finite-dimensional and closed,
but contains the dense copy of `L`.
-/

@[expose] public section

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

universe u v

open scoped TensorProduct

/-- The nontriviality convention supplies the corresponding
nontrivially normed field structure on `K_v`. -/
@[reducible] noncomputable def absoluteValueExtension_completionNontriviallyNormedField
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial) :
    NontriviallyNormedField vK.Completion :=
  NontriviallyNormedField.ofNormNeOne (by
    rcases AbsoluteValue.completionAbsoluteValue_isNontrivial vK hvK with
      ⟨x, hx0, hx1⟩
    exact ⟨x, hx0, hx1⟩)

/-- The completion `L_w` is a normed algebra over `K_v`: its scalar map is
the isometric completion map supplied by the valuation-extension theorem. -/
@[reducible] noncomputable def absoluteValueExtension_completionNormedAlgebra
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L) :
    letI := AbsoluteValue.completionAlgebra vK w.val w.property
    NormedAlgebra vK.Completion w.val.Completion := by
  letI := AbsoluteValue.completionAlgebra vK w.val w.property
  refine
    { __ := AbsoluteValue.completionAlgebra vK w.val w.property
      norm_smul_le := fun r x ↦ ?_ }
  rw [Algebra.smul_def, norm_mul,
    AbsoluteValue.completionAlgebra_algebraMap]
  rw [(AbsoluteValue.completionMap_isometry vK w.val w.property).norm_map_of_map_zero
    (map_zero (AbsoluteValue.completionMap vK w.val w.property))]

/-- Multiplication gives the canonical map `K_v ⊗_K L → L_w`. -/
noncomputable def absoluteValueExtension_localizationTensorHom
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L) :
    letI := AbsoluteValue.completionAlgebra vK w.val w.property
    vK.Completion ⊗[K] L →ₐ[vK.Completion] w.val.Completion := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
  letI : SMul K w.val.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.val w.property
  letI : IsScalarTower K vK.Completion w.val.Completion :=
    AbsoluteValue.completion_isScalarTower vK w.val w.property
  exact Algebra.TensorProduct.lift
    (Algebra.ofId vK.Completion w.val.Completion)
    (AbsoluteValue.toCompletionAlgHom (K := K) w.val)
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem absoluteValueExtension_localizationTensorHom_tmul
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L)
    (b : vK.Completion) (a : L) :
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    absoluteValueExtension_localizationTensorHom vK w (b ⊗ₜ[K] a) =
      algebraMap vK.Completion w.val.Completion b *
        AbsoluteValue.toCompletionAlgHom (K := K) w.val a := by
  intro sharedOwner1
  rfl

/-- For a finite extension, the canonical map `K_v ⊗_K L → L_w` is
surjective. -/
theorem absoluteValueExtension_localizationTensorHom_surjective
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI := AbsoluteValue.completionAlgebra vK w.val w.property
    Function.Surjective (absoluteValueExtension_localizationTensorHom vK w) := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
  let : SMul K w.val.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.val w.property
  let : NontriviallyNormedField vK.Completion :=
    absoluteValueExtension_completionNontriviallyNormedField vK hvK
  let : NormedAlgebra vK.Completion w.val.Completion :=
    absoluteValueExtension_completionNormedAlgebra vK w
  let : Module.Finite vK.Completion (vK.Completion ⊗[K] L) :=
    inferInstance
  let f := absoluteValueExtension_localizationTensorHom vK w
  let : Module.Finite vK.Completion f.toLinearMap.range :=
    Module.Finite.range f.toLinearMap
  have hrangeClosed : IsClosed (f.toLinearMap.range : Set w.val.Completion) :=
    Submodule.isClosed_of_finiteDimensional
      (𝕜 := vK.Completion) f.toLinearMap.range
  have hdense : DenseRange
      (AbsoluteValue.toCompletion w.val) :=
    AbsoluteValue.denseRange_toCompletion w.val
  have hrange : Set.range
      (AbsoluteValue.toCompletion w.val) ⊆
      (f.toLinearMap.range : Set w.val.Completion) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨1 ⊗ₜ[K] x, ?_⟩
    change f (1 ⊗ₜ[K] x) = _
    rw [absoluteValueExtension_localizationTensorHom_tmul]
    simp only [map_one,
      AbsoluteValue.toCompletionAlgHom, AlgHom.coe_mk, AbsoluteValue.toCompletion_apply,
      WithAbs.equiv_symm_apply, one_mul]
  change Function.Surjective f.toLinearMap
  rw [← f.toLinearMap.range_eq_top]
  apply top_unique
  intro x _
  have hx : x ∈ closure
      (Set.range (AbsoluteValue.toCompletion w.val)) := by
    rw [hdense.closure_range]
    trivial
  exact closure_minimal hrange hrangeClosed hx

/-- For a finite extension, the localization `L K_v` inside the
metric completion is the whole completion `L_w`. -/
theorem absoluteValueExtension_finiteLocalization_eq_top
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    AbsoluteValue.algebraicLocalization vK w.val w.property = ⊤ := by
  intro hK sharedOwner2 sharedOwner3
  let E := AbsoluteValue.algebraicLocalization vK w.val w.property
  apply top_unique
  intro y _
  obtain ⟨z, rfl⟩ :=
    absoluteValueExtension_localizationTensorHom_surjective vK hvK w y
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
      rw [absoluteValueExtension_localizationTensorHom_tmul]
      exact E.mul_mem (E.algebraMap_mem b)
        (AbsoluteValue.toAlgebraicLocalization vK w.val w.property x).property
  | add x y hx hy =>
      simpa only [map_add] using E.add_mem (hx trivial) (hy trivial)

end Valuations
end AlgebraicNumberTheory

namespace AlgebraicNumberTheory
namespace Valuations

universe u v

open scoped TensorProduct

/-- The algebraic localization of an extension inside the completion selected
by an extended absolute value. -/
abbrev LocalizedCompletion
    {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) :=
  AbsoluteValue.algebraicLocalization vK w.val w.property

variable {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The algebraic localization of a finite extension is finite-dimensional
over the completed base field. -/
theorem localizedCompletionModuleFinite
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let : Algebra vK.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra vK w.val w.property
    Module.Finite vK.Completion
      (AbsoluteValue.algebraicLocalization vK w.val w.property) := by
  intro hK sharedOwner2 sharedOwner3
  let : Module.Finite vK.Completion
      (vK.Completion ⊗[K] L) :=
    inferInstance
  let f :=
    absoluteValueExtension_localizationTensorHom vK w
  let : Module.Finite vK.Completion
      w.val.Completion :=
    Module.Finite.of_surjective f.toLinearMap
      (absoluteValueExtension_localizationTensorHom_surjective
        vK hvK w)
  exact FiniteDimensional.of_injective
    (AbsoluteValue.algebraicLocalization vK w.val w.property).val.toLinearMap
    (AbsoluteValue.algebraicLocalization vK w.val w.property).val.injective

/-- In finite degree the algebraic localization is canonically the whole
metric completion. -/
noncomputable def localizedCompletionEquivCompletion
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    AbsoluteValue.algebraicLocalization vK w.val w.property ≃ₐ[vK.Completion]
      w.val.Completion := by
  intro hK sharedOwner4 sharedOwner5
  exact
    (IntermediateField.equivOfEq
      (absoluteValueExtension_finiteLocalization_eq_top vK hvK w)).trans
      IntermediateField.topEquiv

@[simp]
theorem localizedCompletionEquivCompletion_coe
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (x : AbsoluteValue.algebraicLocalization vK w.val w.property) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    letI : SMul K w.val.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.val w.property
    localizedCompletionEquivCompletion vK hvK w x =
      (x : w.val.Completion) :=
  rfl

end Valuations
end AlgebraicNumberTheory

end
