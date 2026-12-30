/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalBlocks.Induced
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Adele.RestrictedAction
public import Nyll.ValuedFieldTheory.Valuation.Completion.TensorProductDecomposition
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.AbsoluteValueConjugacy
public import Mathlib.Algebra.Group.Pi.Units
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion

/-!
# The tensor-product realization of a local induced block

This file connects the induced module in `LocalBlock` with the actual local
factor of the scalar-extended adele algebra.  The natural Galois action on
`K_v ⊗[K] L` is conjugation on the second tensor factor. The completion tensor-product theorem
identifies this algebra with the product of the completions above `v`.

The first part records the natural tensor action and the canonical
identifications between completions at conjugate absolute values.  These
identifications are the concrete source of the induced-module covariance in
the induced local-block calculation.
-/

@[expose] public section

open scoped TensorProduct

noncomputable section

namespace LocalClassFieldTheory

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open CyclicCohomology

universe u v

variable {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [IsGalois K L]

/-- The local tensor algebra occurring as the factor of
`𝔸_K ⊗[K] L` at `v`. -/
abbrev LocalTensorAlgebra (vK : AbsoluteValue K ℝ) :=
  vK.Completion ⊗[K] L

/-- Galois conjugation on the second factor of the local tensor algebra. -/
noncomputable def localTensorConjugation
    (vK : AbsoluteValue K ℝ) (σ : L ≃ₐ[K] L) :
    LocalTensorAlgebra (L := L) vK ≃ₐ[vK.Completion]
      LocalTensorAlgebra (L := L) vK :=
  scalarTensorConjugation (K := K) (L := L) (A := vK.Completion) σ

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem localTensorConjugation_tmul
    (vK : AbsoluteValue K ℝ) (σ : L ≃ₐ[K] L)
    (b : vK.Completion) (x : L) :
    localTensorConjugation vK σ (b ⊗ₜ[K] x) =
      b ⊗ₜ[K] σ x :=
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in
theorem localTensorConjugation_one
    (vK : AbsoluteValue K ℝ)
    (z : LocalTensorAlgebra (L := L) vK) :
    localTensorConjugation vK (1 : L ≃ₐ[K] L) z = z :=
  scalarTensorConjugation_one (K := K) (L := L) (A := vK.Completion) z

omit [FiniteDimensional K L] [IsGalois K L] in
theorem localTensorConjugation_mul
    (vK : AbsoluteValue K ℝ) (σ τ : L ≃ₐ[K] L)
    (z : LocalTensorAlgebra (L := L) vK) :
    localTensorConjugation vK (σ * τ) z =
      localTensorConjugation vK σ
        (localTensorConjugation vK τ z) :=
  scalarTensorConjugation_mul (K := K) (L := L) (A := vK.Completion) σ τ z

/-- The natural Galois action on the unit group of the local tensor
algebra. -/
@[reducible]
noncomputable def localTensorUnitsAction
    (vK : AbsoluteValue K ℝ) :
    MulDistribMulAction
      (L ≃ₐ[K] L) (LocalTensorAlgebra (L := L) vK)ˣ where
  smul σ z :=
    Units.mapEquiv (localTensorConjugation vK σ).toMulEquiv z
  one_smul z := by
    apply Units.ext
    exact localTensorConjugation_one vK
      (z : LocalTensorAlgebra (L := L) vK)
  mul_smul σ τ z := by
    apply Units.ext
    exact localTensorConjugation_mul vK σ τ
      (z : LocalTensorAlgebra (L := L) vK)
  smul_mul σ x y := by
    apply Units.ext
    exact (localTensorConjugation vK σ).map_mul
      (x : LocalTensorAlgebra (L := L) vK)
      (y : LocalTensorAlgebra (L := L) vK)
  smul_one σ := by
    apply Units.ext
    exact (localTensorConjugation vK σ).map_one

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem localTensorUnitsAction_smul_coe
    (vK : AbsoluteValue K ℝ) (σ : L ≃ₐ[K] L)
    (z : (LocalTensorAlgebra (L := L) vK)ˣ) :
    letI := localTensorUnitsAction (K := K) (L := L) vK
    ((σ • z : (LocalTensorAlgebra (L := L) vK)ˣ) :
        LocalTensorAlgebra (L := L) vK) =
      localTensorConjugation vK σ
        (z : LocalTensorAlgebra (L := L) vK) :=
  rfl

/-- The isometric ring equivalence from the normed copy attached to
`w ∘ σ` to the normed copy attached to `w`. -/
noncomputable def conjugateWithAbsRingEquiv
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) :
    WithAbs (absoluteValueConjugate w σ) ≃+* WithAbs w :=
  WithAbs.congr
    (absoluteValueConjugate w σ) w σ.toRingEquiv

omit [FiniteDimensional K L] [IsGalois K L] in
theorem conjugateWithAbsRingEquiv_isometry
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) :
    Isometry (conjugateWithAbsRingEquiv w σ) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in
theorem conjugateWithAbsRingEquiv_symm_isometry
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) :
    Isometry (conjugateWithAbsRingEquiv w σ).symm := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
  change w (σ (σ⁻¹ x.ofAbs)) = w x.ofAbs
  exact congrArg w (σ.apply_symm_apply x.ofAbs)

/-- The canonical equivalence between the completions at `w ∘ σ` and
`w`, induced by `σ : L → L`. -/
noncomputable def conjugateCompletionRingEquiv
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) :
    (absoluteValueConjugate w σ).Completion ≃+*
      w.Completion :=
  (AbsoluteValue.Completion.equiv (absoluteValueConjugate w σ)).trans
    ((UniformSpace.Completion.mapRingEquiv
      (conjugateWithAbsRingEquiv w σ)
      (conjugateWithAbsRingEquiv_isometry w σ).continuous
      (conjugateWithAbsRingEquiv_symm_isometry w σ).continuous).trans
      (AbsoluteValue.Completion.equiv w).symm)

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem conjugateCompletionRingEquiv_toCompletion
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) (x : L) :
    conjugateCompletionRingEquiv w σ
        (AbsoluteValue.toCompletion
          (absoluteValueConjugate w σ) x) =
      AbsoluteValue.toCompletion w (σ x) := by
  simp only [conjugateCompletionRingEquiv, AbsoluteValue.toCompletion_apply,
    RingEquiv.trans_apply, AbsoluteValue.Completion.equiv_apply,
    AbsoluteValue.Completion.toCompletion_coe, UniformSpace.Completion.mapRingEquiv_apply,
    UniformSpace.Completion.map_coe (conjugateWithAbsRingEquiv_isometry w σ).uniformContinuous,
    AbsoluteValue.Completion.equiv_symm_apply, AbsoluteValue.Completion.ofCompletion_coe]
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Conjugation fixes the embedded completed base field. -/
theorem conjugateCompletionRingEquiv_completionMap
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L) (b : vK.Completion) :
    conjugateCompletionRingEquiv w.val σ
        (AbsoluteValue.completionMap vK
          (absoluteValueConjugate w.val σ)
          (absoluteValueConjugate_extends vK w σ) b) =
      AbsoluteValue.completionMap vK w.val w.property b := by
  have hcont := (AbsoluteValue.Completion.continuous_ofCompletion w.val).comp
    ((show Continuous (UniformSpace.Completion.map (conjugateWithAbsRingEquiv w.val σ)) from
      UniformSpace.Completion.continuous_map).comp
      (AbsoluteValue.Completion.continuous_toCompletion (absoluteValueConjugate w.val σ)))
  have hconj : Continuous (conjugateCompletionRingEquiv w.val σ) := by
    refine hcont.congr fun x => ?_
    simp only [Function.comp_apply, conjugateCompletionRingEquiv, RingEquiv.trans_apply,
      AbsoluteValue.Completion.equiv_apply, AbsoluteValue.Completion.equiv_symm_apply,
      UniformSpace.Completion.mapRingEquiv_apply]
  refine AbsoluteValue.Completion.induction_on b
    (isClosed_eq (hconj.comp (AbsoluteValue.completionMap_isometry vK
      (absoluteValueConjugate w.val σ) (absoluteValueConjugate_extends vK w σ)).continuous)
      (AbsoluteValue.completionMap_isometry vK w.val w.property).continuous) ?_
  intro x
  have hx : (x : vK.Completion) =
      algebraMap K vK.Completion (WithAbs.equiv vK x) := by
    rw [← AbsoluteValue.toCompletion_eq_algebraMap,
      AbsoluteValue.toCompletion_apply, RingEquiv.symm_apply_apply]
  rw [hx]
  rw [AbsoluteValue.completionMap_coe,
    AbsoluteValue.completionMap_coe]
  change
    conjugateCompletionRingEquiv w.val σ
        (AbsoluteValue.toCompletion
          (absoluteValueConjugate w.val σ)
          (algebraMap K L (WithAbs.equiv vK x))) =
      AbsoluteValue.toCompletion w.val
        (algebraMap K L (WithAbs.equiv vK x))
  rw [conjugateCompletionRingEquiv_toCompletion, σ.commutes]

omit [FiniteDimensional K L] [IsGalois K L] in
theorem conjugateCompletionRingEquiv_algebraMap
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L) (b : vK.Completion) :
    letI :
        Algebra vK.Completion
          (absoluteValueConjugate w.val σ).Completion :=
      AbsoluteValue.completionAlgebra vK
        (absoluteValueConjugate w.val σ)
        (absoluteValueConjugate_extends vK w σ)
    letI : Algebra vK.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra vK w.val w.property
    conjugateCompletionRingEquiv w.val σ
        (algebraMap vK.Completion
          (absoluteValueConjugate w.val σ).Completion b) =
      algebraMap vK.Completion w.val.Completion b :=
  conjugateCompletionRingEquiv_completionMap vK w σ b

/-- The conjugate-completion equivalence with its source indexed by the
corresponding element of `AbsoluteValueExtension`.  This wrapper keeps
dependent product components definitionally aligned. -/
noncomputable def conjugateExtensionCompletionRingEquiv
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L) :
    (absoluteValueExtensionConjugate vK w σ).val.Completion ≃+*
      w.val.Completion := by
  change
    (absoluteValueConjugate w.val σ).Completion ≃+*
      w.val.Completion
  exact conjugateCompletionRingEquiv w.val σ

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem conjugateExtensionCompletionRingEquiv_toCompletion
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L) (x : L) :
    conjugateExtensionCompletionRingEquiv vK w σ
        (AbsoluteValue.toCompletion
          (absoluteValueExtensionConjugate vK w σ).val x) =
      AbsoluteValue.toCompletion w.val (σ x) := by
  change
    conjugateCompletionRingEquiv w.val σ
        (AbsoluteValue.toCompletion
          (absoluteValueConjugate w.val σ) x) =
      AbsoluteValue.toCompletion w.val (σ x)
  exact conjugateCompletionRingEquiv_toCompletion w.val σ x

omit [FiniteDimensional K L] [IsGalois K L] in
theorem conjugateExtensionCompletionRingEquiv_algebraMap
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L) (b : vK.Completion) :
    let :
        Algebra vK.Completion
          (absoluteValueExtensionConjugate vK w σ).val.Completion :=
      AbsoluteValue.completionAlgebra vK
        (absoluteValueExtensionConjugate vK w σ).val
        (absoluteValueExtensionConjugate vK w σ).property
    let : Algebra vK.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra vK w.val w.property
    conjugateExtensionCompletionRingEquiv vK w σ
        (algebraMap vK.Completion
          (absoluteValueExtensionConjugate vK w σ).val.Completion b) =
      algebraMap vK.Completion w.val.Completion b := by
  intro conjugateCompletionAlgebra completionAlgebra
  let _ :
      Algebra vK.Completion
        (absoluteValueConjugate w.val σ).Completion := conjugateCompletionAlgebra
  change
    conjugateCompletionRingEquiv w.val σ
        (algebraMap vK.Completion
          (absoluteValueConjugate w.val σ).Completion b) =
      algebraMap vK.Completion w.val.Completion b
  exact conjugateCompletionRingEquiv_algebraMap vK w σ b

/-- Evaluation of the local tensor algebra in the chosen completion,
with codomain written in the algebraic-localization model used by
`LocalPlaceBlock`. -/
noncomputable def localTensorEvaluation
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    LocalTensorAlgebra (L := L) vK →ₐ[vK.Completion]
      LocalizedCompletion vK w := by
  intro hK sharedOwner2 sharedOwner3
  exact
    (localizedCompletionEquivCompletion vK hvK w).symm.toAlgHom.comp
      (absoluteValueExtension_localizationTensorHom vK w)

omit [IsGalois K L] in
@[simp]
theorem localTensorEvaluation_tmul
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (b : vK.Completion) (x : L) :
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    localTensorEvaluation vK hvK w (b ⊗ₜ[K] x) =
      algebraMap vK.Completion (LocalizedCompletion vK w) b *
        AbsoluteValue.toAlgebraicLocalization
          vK w.val w.property x := by
  intro hK sharedOwner2 sharedOwner3
  apply (localizedCompletionEquivCompletion vK hvK w).injective
  rw [map_mul]
  simp only [localTensorEvaluation, AlgHom.coe_comp, Function.comp_apply,
    absoluteValueExtension_localizationTensorHom_tmul]
  rfl

/-- Evaluation at the chosen extension is covariant for left
multiplication by the decomposition group.  This is the defining
covariance relation of the induced module, obtained directly from
the localization Galois-group equivalence. -/
theorem localTensorEvaluation_conjugation_decomposition
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (h : absoluteValueDecompositionGroup K w.val)
    (g : L ≃ₐ[K] L)
    (z : LocalTensorAlgebra (L := L) vK) :
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    localTensorEvaluation vK hvK w
        (localTensorConjugation vK (h.val * g) z) =
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK w h
        (localTensorEvaluation vK hvK w
          (localTensorConjugation vK g z)) := by
  intro hK sharedOwner2 sharedOwner3
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul b x =>
      rw [localTensorConjugation_tmul,
        localTensorConjugation_tmul,
        localTensorEvaluation_tmul,
        localTensorEvaluation_tmul,
        map_mul,
        (decompositionGroupEquivAlgebraicLocalizationAut
          vK hvK w h).commutes,
        localizationRamificationGroups_decompositionGroupEquiv_toLocalization]
      rfl

/-- The canonical orbit-evaluation map from local tensor units to the
induced local block.  Its covariance is exactly
`localTensorEvaluation_conjugation_decomposition`. -/
noncomputable def localTensorOrbitHom
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    let :=
      decompositionGroupLocalUnitsAction vK hvK w
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    (LocalTensorAlgebra (L := L) vK)ˣ →*
      LocalPlaceBlock vK hvK w := by
  intro sharedOwner1 hK sharedOwner3 sharedOwner4
  exact
    { toFun := fun z =>
        ⟨fun g =>
          Units.map
            (localTensorEvaluation vK hvK w).toMonoidHom
            (Units.map
              (localTensorConjugation vK g).toMonoidHom z),
          by
            intro h g
            apply Units.ext
            change
              localTensorEvaluation vK hvK w
                    (localTensorConjugation vK (h.val * g)
                      (z : LocalTensorAlgebra (L := L) vK)) =
                decompositionGroupEquivAlgebraicLocalizationAut
                  vK hvK w h
                  (localTensorEvaluation vK hvK w
                    (localTensorConjugation vK g
                      (z : LocalTensorAlgebra (L := L) vK)))
            exact
              localTensorEvaluation_conjugation_decomposition
                vK hvK w h g z⟩
      map_one' := by
        apply Subtype.ext
        funext g
        exact map_one ((Units.map (localTensorEvaluation vK hvK w).toMonoidHom).comp
          (Units.map (localTensorConjugation vK g).toMonoidHom))
      map_mul' := by
        intro x y
        apply Subtype.ext
        funext g
        exact map_mul ((Units.map (localTensorEvaluation vK hvK w).toMonoidHom).comp
          (Units.map (localTensorConjugation vK g).toMonoidHom)) x y }

/-- Orbit evaluation intertwines natural conjugation on the tensor
factor with right translation on the induced module. -/
theorem localTensorOrbitHom_smul
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (τ : L ≃ₐ[K] L)
    (z : (LocalTensorAlgebra (L := L) vK)ˣ) :
    let :=
      decompositionGroupLocalUnitsAction vK hvK w
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    let := localTensorUnitsAction (K := K) (L := L) vK
    localTensorOrbitHom vK hvK w (τ • z) =
      τ • localTensorOrbitHom vK hvK w z := by
  intro sharedOwner1 hK sharedOwner3 sharedOwner4 sharedOwner5
  apply Subtype.ext
  funext g
  apply Units.ext
  change
    localTensorEvaluation vK hvK w
        (localTensorConjugation vK g
          (localTensorConjugation vK τ
            (z : LocalTensorAlgebra (L := L) vK))) =
      localTensorEvaluation vK hvK w
        (localTensorConjugation vK (g * τ)
          (z : LocalTensorAlgebra (L := L) vK))
  rw [localTensorConjugation_mul]

/-- After transporting the completion at `w ∘ g` back to the chosen
completion at `w`, the corresponding component of the tensor-product decomposition is
evaluation of the `g`-conjugate tensor. -/
theorem conjugateExtensionCompletionRingEquiv_completionTensorDecomposition_left
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (g : L ≃ₐ[K] L)
    (z : LocalTensorAlgebra (L := L) vK) :
    let : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.val.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.val w'.property
    conjugateExtensionCompletionRingEquiv vK w g
        (completionTensorDecomposition_left (K := K) (L := L) vK hvK z
          (absoluteValueExtensionConjugate vK w g)) =
      absoluteValueExtension_localizationTensorHom vK w
        (localTensorConjugation vK g z) := by
  intro sharedOwner1
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      simpa only [map_add, Pi.add_apply] using
        congrArg₂ (· + ·) hx hy
  | tmul b x =>
      rw [completionTensorDecomposition_left_tmul_apply,
        map_mul,
        conjugateExtensionCompletionRingEquiv_algebraMap]
      change
        algebraMap vK.Completion w.val.Completion b *
            conjugateExtensionCompletionRingEquiv vK w g
              (AbsoluteValue.toCompletion
                (absoluteValueExtensionConjugate vK w g).val x) =
          absoluteValueExtension_localizationTensorHom vK w
            (localTensorConjugation vK g (b ⊗ₜ[K] x))
      rw [conjugateExtensionCompletionRingEquiv_toCompletion,
        localTensorConjugation_tmul,
        absoluteValueExtension_localizationTensorHom_tmul]
      change
        algebraMap vK.Completion w.val.Completion b *
            AbsoluteValue.toCompletion w.val (g x) =
          algebraMap vK.Completion w.val.Completion b *
            AbsoluteValue.toCompletion w.val (g x)
      rfl

section RightCosetCoordinates

universe uG uB

variable {G : Type uG} {B : Type uB}
    [Group G] [CommGroup B]
    (H : Subgroup G) [MulDistribMulAction H B]

/-- Right cosets `H \ G`, appropriate for the convention
`f (h * g) = h • f g` used by `InducedModule`. -/
abbrev InducedRightCosets :=
  Quotient (QuotientGroup.rightRel H)

/-- The element carrying the chosen representative of the right coset of
`g` to `g`. -/
noncomputable def rightCosetCoefficient (g : G) : H := by
  let q : InducedRightCosets H := Quotient.mk'' g
  refine ⟨g * (Quotient.out q)⁻¹, ?_⟩
  exact QuotientGroup.rightRel_apply.mp
    (Quotient.exact' (Quotient.out_eq' q))

@[simp]
theorem rightCosetCoefficient_mul_out (g : G) :
    (rightCosetCoefficient H g : G) *
        Quotient.out (Quotient.mk'' g :
          InducedRightCosets H) = g := by
  simp only [rightCosetCoefficient, inv_mul_cancel_right]

theorem rightCoset_mk_mul_left
    (h : H) (g : G) :
    (Quotient.mk'' (h.val * g) : InducedRightCosets H) =
      Quotient.mk'' g := by
  apply Quotient.sound'
  rw [QuotientGroup.rightRel_apply]
  simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left,
    one_mul] using H.inv_mem h.property

theorem rightCosetCoefficient_mul_left
    (h : H) (g : G) :
    rightCosetCoefficient H (h.val * g) =
      h * rightCosetCoefficient H g := by
  apply Subtype.ext
  simp only [rightCosetCoefficient, Subgroup.coe_mul]
  rw [rightCoset_mk_mul_left H h g]
  simp only [mul_assoc]

/-- Restriction to one representative of each right coset identifies an
induced module with a product indexed by `H \ G`.  No commutativity or
cyclicity assumption on `G` is used. -/
noncomputable def inducedRightCosetCoordinates :
    InducedModule (B := B) H ≃*
      (InducedRightCosets H → B) where
  toFun f q := f.val (Quotient.out q)
  invFun b := ⟨fun g =>
      rightCosetCoefficient H g •
        b (Quotient.mk'' g), by
    intro h g
    change
      rightCosetCoefficient H (h.val * g) •
          b (Quotient.mk'' (h.val * g)) =
        h •
          (rightCosetCoefficient H g •
            b (Quotient.mk'' g))
    rw [rightCosetCoefficient_mul_left H h g,
      rightCoset_mk_mul_left H h g, mul_smul]⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    change
      rightCosetCoefficient H g •
          f.val (Quotient.out
            (Quotient.mk'' g : InducedRightCosets H)) =
        f.val g
    calc
      rightCosetCoefficient H g •
          f.val (Quotient.out
            (Quotient.mk'' g : InducedRightCosets H)) =
          f.val ((rightCosetCoefficient H g : G) *
            Quotient.out
              (Quotient.mk'' g : InducedRightCosets H)) :=
        (f.property (rightCosetCoefficient H g)
          (Quotient.out
            (Quotient.mk'' g : InducedRightCosets H))).symm
      _ = f.val g := congrArg f.val
        (rightCosetCoefficient_mul_out H g)
  right_inv b := by
    funext q
    change
      rightCosetCoefficient H (Quotient.out q) •
          b (Quotient.mk'' (Quotient.out q)) =
        b q
    have hq :
        (Quotient.mk'' (Quotient.out q) :
          InducedRightCosets H) = q :=
      Quotient.out_eq' q
    rw [hq]
    have hc :
        rightCosetCoefficient H (Quotient.out q) = 1 := by
      apply Subtype.ext
      simp only [rightCosetCoefficient, hq, mul_inv_cancel, OneMemClass.coe_one]
    rw [hc, one_smul]
  map_mul' f g := by
    funext q
    rfl

@[simp]
theorem inducedRightCosetCoordinates_apply
    (f : InducedModule (B := B) H)
    (q : InducedRightCosets H) :
    inducedRightCosetCoordinates H f q =
      f.val (Quotient.out q) :=
  rfl

end RightCosetCoordinates

section ExtensionOrbit

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)

local notation "G" => L ≃ₐ[K] L

/-- The chosen representative of a right coset sends `w` to a well-defined
extension above `v`. -/
noncomputable def rightCosetExtension
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.val)) :
    AbsoluteValueExtension vK L :=
  absoluteValueExtensionConjugate vK w (Quotient.out q)

omit [FiniteDimensional K L] [IsGalois K L] in
include hvK in
theorem rightCosetExtension_eq_of_mk
    (g : G) :
    rightCosetExtension vK w
        (Quotient.mk'' g : InducedRightCosets
          (absoluteValueDecompositionGroup K w.val)) =
      absoluteValueExtensionConjugate vK w g := by
  let q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.val) := Quotient.mk'' g
  let h : absoluteValueDecompositionGroup K w.val :=
    rightCosetCoefficient (absoluteValueDecompositionGroup K w.val) g
  have hfix :
      absoluteValueExtensionConjugate vK w h.val = w :=
    (mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      vK hvK w h.val).mp h.property
  have hg :
      h.val * Quotient.out q = g :=
    rightCosetCoefficient_mul_out
      (absoluteValueDecompositionGroup K w.val) g
  apply Subtype.ext
  ext x
  change w.val (Quotient.out q x) = w.val (g x)
  rw [← hg]
  change w.val (Quotient.out q x) =
    w.val (h.val (Quotient.out q x))
  have hp :
      w.val (h.val (Quotient.out q x)) =
        w.val (Quotient.out q x) := by
    have hp' := congrArg
      (fun z : AbsoluteValueExtension vK L =>
        z.val (Quotient.out q x)) hfix
    change
      w.val (h.val (Quotient.out q x)) =
        w.val (Quotient.out q x) at hp'
    exact hp'
  exact hp.symm

/-- Transitivity of extensions, sharpened to the orbit equivalence
`H \ G ≃ {w' | w' ∣ v}`. -/
noncomputable def rightCosetExtensionEquiv :
    InducedRightCosets (absoluteValueDecompositionGroup K w.val) ≃
      AbsoluteValueExtension vK L := by
  apply Equiv.ofBijective (rightCosetExtension vK w)
  constructor
  · intro q r hqr
    have hmem :
        Quotient.out r * (Quotient.out q)⁻¹ ∈
          absoluteValueDecompositionGroup K w.val := by
      rw [mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
        vK hvK w]
      apply Subtype.ext
      ext x
      change
        w.val (Quotient.out r ((Quotient.out q)⁻¹ x)) =
          w.val x
      have hp :
          w.val (Quotient.out q ((Quotient.out q)⁻¹ x)) =
            w.val (Quotient.out r ((Quotient.out q)⁻¹ x)) := by
        have hp' := congrArg
          (fun z : AbsoluteValueExtension vK L =>
            z.val ((Quotient.out q)⁻¹ x)) hqr
        change
          w.val (Quotient.out q ((Quotient.out q)⁻¹ x)) =
            w.val (Quotient.out r ((Quotient.out q)⁻¹ x))
          at hp'
        exact hp'
      simpa using hp.symm
    have hout :
        (Quotient.mk'' (Quotient.out q) :
          InducedRightCosets
            (absoluteValueDecompositionGroup K w.val)) =
          Quotient.mk'' (Quotient.out r) := by
      apply Quotient.sound'
      exact QuotientGroup.rightRel_apply.mpr hmem
    calc
      q = Quotient.mk'' (Quotient.out q) :=
        (Quotient.out_eq' q).symm
      _ = Quotient.mk'' (Quotient.out r) := hout
      _ = r := Quotient.out_eq' r
  · intro w'
    obtain ⟨g, hg⟩ := absoluteValueConjugacy vK hvK w w'
    refine ⟨Quotient.mk'' g, ?_⟩
    exact (rightCosetExtension_eq_of_mk vK hvK w g).trans hg.symm

omit [FiniteDimensional K L] in
@[simp]
theorem rightCosetExtensionEquiv_apply
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.val)) :
    rightCosetExtensionEquiv vK hvK w q =
      absoluteValueExtensionConjugate
        vK w (Quotient.out q) :=
  rfl

end ExtensionOrbit

section ProductEquivalences

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)

/-- Reindex the product of all completion unit groups by the right cosets
of the decomposition group. -/
noncomputable def completionProductReindexRightCosets :
    (∀ w' : AbsoluteValueExtension vK L, w'.val.Completionˣ) ≃*
      (∀ q : InducedRightCosets
          (absoluteValueDecompositionGroup K w.val),
        ((rightCosetExtensionEquiv vK hvK w q).val.Completion)ˣ) := by
  let e :=
    Equiv.piCongrLeft'
      (fun w' : AbsoluteValueExtension vK L =>
        w'.val.Completionˣ)
      (rightCosetExtensionEquiv vK hvK w).symm
  exact
    { e with
      map_mul' := by
        intro x y
        funext q
        rfl }

/-- For a right coset, conjugation by its chosen representative identifies
the corresponding completion with the fixed completion at `w`. -/
noncomputable def rightCosetCompletionUnitsEquiv
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.val)) :
    ((rightCosetExtensionEquiv vK hvK w q).val.Completion)ˣ ≃*
      w.val.Completionˣ := by
  exact Units.mapEquiv
    (conjugateExtensionCompletionRingEquiv
      vK w (Quotient.out q)).toMulEquiv

omit [FiniteDimensional K L] in
@[simp]
theorem rightCosetCompletionUnitsEquiv_apply_coe
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.val))
    (z :
      ((rightCosetExtensionEquiv vK hvK w q).val.Completion)ˣ) :
    ((rightCosetCompletionUnitsEquiv vK hvK w q z :
        w.val.Completionˣ) : w.val.Completion) =
      conjugateExtensionCompletionRingEquiv
        vK w (Quotient.out q)
        (z :
          (rightCosetExtensionEquiv vK hvK w q).val.Completion) :=
  rfl

/-- The product supplied by the completion tensor-product decomposition, rewritten as one copy
of the
chosen local multiplicative group for every right coset. -/
noncomputable def completionProductUnitsEquivRightCosets :
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    (∀ w' : AbsoluteValueExtension vK L, w'.val.Completionˣ) ≃*
      (InducedRightCosets
          (absoluteValueDecompositionGroup K w.val) →
        (LocalizedCompletion vK w)ˣ) := by
  intro hK sharedOwner2 sharedOwner3
  exact
    (completionProductReindexRightCosets vK hvK w).trans
      ((MulEquiv.piCongrRight fun q : InducedRightCosets
          (absoluteValueDecompositionGroup K w.val) =>
        rightCosetCompletionUnitsEquiv vK hvK w q).trans
        (MulEquiv.piCongrRight fun _ : InducedRightCosets
            (absoluteValueDecompositionGroup K w.val) =>
          (Units.mapEquiv
            (localizedCompletionEquivCompletion
              vK hvK w).toMulEquiv).symm))

@[simp]
theorem completionProductUnitsEquivRightCosets_apply_coe
    (p : ∀ w' : AbsoluteValueExtension vK L,
      w'.val.Completionˣ)
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.val)) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    letI : SMul K w.val.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.val w.property
    ((completionProductUnitsEquivRightCosets vK hvK w p q :
        (LocalizedCompletion vK w)ˣ) :
      LocalizedCompletion vK w) =
      (localizedCompletionEquivCompletion vK hvK w).symm
        (conjugateExtensionCompletionRingEquiv
          vK w (Quotient.out q)
          ((p (rightCosetExtensionEquiv vK hvK w q) :
              (rightCosetExtensionEquiv vK hvK w q).val.Completionˣ) :
            (rightCosetExtensionEquiv vK hvK w q).val.Completion)) := by
  rfl

/-- The product of completions above `v` is the induced block from the
decomposition group.  This form is valid for an arbitrary finite Galois
extension; the decomposition group need not be normal. -/
noncomputable def completionProductUnitsEquivLocalPlaceBlock :
    let :=
      decompositionGroupLocalUnitsAction vK hvK w
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    (∀ w' : AbsoluteValueExtension vK L, w'.val.Completionˣ) ≃*
      LocalPlaceBlock vK hvK w := by
  intro sharedOwner1 hK sharedOwner3 sharedOwner4
  exact
    (completionProductUnitsEquivRightCosets vK hvK w).trans
      (inducedRightCosetCoordinates
        (absoluteValueDecompositionGroup K w.val)).symm

/-- Concrete tensor realization of the induced local block: the actual local unit group
`(K_v ⊗[K] L)ˣ` is multiplicatively equivalent to the induced block from
the decomposition group at a chosen extension `w`. -/
noncomputable def localTensorUnitsEquivLocalPlaceBlock :
    let :=
      decompositionGroupLocalUnitsAction vK hvK w
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    let : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.val.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.val w'.property
    (LocalTensorAlgebra (L := L) vK)ˣ ≃*
      LocalPlaceBlock vK hvK w := by
  intro sharedOwner1 hK sharedOwner3 sharedOwner4 sharedOwner5
  exact
    (localTensorUnitsEquivCompletionProduct vK hvK).trans
      (completionProductUnitsEquivLocalPlaceBlock vK hvK w)

/-- On the chosen representative of a right coset, the concrete
The tensor-product equivalence is the canonical orbit-evaluation map. -/
theorem localTensorUnitsEquivLocalPlaceBlock_apply_out_coe
    (z : (LocalTensorAlgebra (L := L) vK)ˣ)
    (q : InducedRightCosets
      (absoluteValueDecompositionGroup K w.val)) :
    let :=
      decompositionGroupLocalUnitsAction vK hvK w
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    let : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.val.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.val w'.property
    (((localTensorUnitsEquivLocalPlaceBlock vK hvK w z).val
        (Quotient.out q) :
          (LocalizedCompletion vK w)ˣ) :
      LocalizedCompletion vK w) =
      localTensorEvaluation vK hvK w
        (localTensorConjugation vK (Quotient.out q)
          (z : LocalTensorAlgebra (L := L) vK)) := by
  intro sharedOwner1 hK sharedOwner3 sharedOwner4 sharedOwner5
  have hcoord :
      inducedRightCosetCoordinates
          (absoluteValueDecompositionGroup K w.val)
          (localTensorUnitsEquivLocalPlaceBlock vK hvK w z) q =
        completionProductUnitsEquivRightCosets vK hvK w
          (localTensorUnitsEquivCompletionProduct vK hvK z) q := by
    change
      inducedRightCosetCoordinates
          (absoluteValueDecompositionGroup K w.val)
          ((inducedRightCosetCoordinates
            (absoluteValueDecompositionGroup K w.val)).symm
            (completionProductUnitsEquivRightCosets vK hvK w
              (localTensorUnitsEquivCompletionProduct vK hvK z))) q =
        completionProductUnitsEquivRightCosets vK hvK w
          (localTensorUnitsEquivCompletionProduct vK hvK z) q
    rw [MulEquiv.apply_symm_apply]
  have hval := congrArg
    (fun u : (LocalizedCompletion vK w)ˣ =>
      (u : LocalizedCompletion vK w)) hcoord
  change
    (((localTensorUnitsEquivLocalPlaceBlock vK hvK w z).val
        (Quotient.out q) :
          (LocalizedCompletion vK w)ˣ) :
      LocalizedCompletion vK w) =
      ((completionProductUnitsEquivRightCosets vK hvK w
          (localTensorUnitsEquivCompletionProduct vK hvK z) q :
            (LocalizedCompletion vK w)ˣ) :
        LocalizedCompletion vK w) at hval
  rw [hval,
    completionProductUnitsEquivRightCosets_apply_coe,
    localTensorUnitsEquivCompletionProduct_apply_coe]
  change
    (localizedCompletionEquivCompletion vK hvK w).symm
        (conjugateExtensionCompletionRingEquiv
          vK w (Quotient.out q)
          (completionTensorDecomposition_left (K := K) (L := L) vK hvK
            (z : LocalTensorAlgebra (L := L) vK)
            (absoluteValueExtensionConjugate
              vK w (Quotient.out q)))) =
      localTensorEvaluation vK hvK w
        (localTensorConjugation vK (Quotient.out q)
          (z : LocalTensorAlgebra (L := L) vK))
  rw [conjugateExtensionCompletionRingEquiv_completionTensorDecomposition_left]
  rfl

/-- The multiplicative equivalence obtained from the tensor-product decomposition is
literally the canonical orbit-evaluation homomorphism. -/
theorem localTensorUnitsEquivLocalPlaceBlock_eq_orbitHom_apply
    (z : (LocalTensorAlgebra (L := L) vK)ˣ) :
    let :=
      decompositionGroupLocalUnitsAction vK hvK w
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    let : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.val.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.val w'.property
    localTensorUnitsEquivLocalPlaceBlock vK hvK w z =
      localTensorOrbitHom vK hvK w z := by
  intro sharedOwner1 hK sharedOwner3 sharedOwner4 sharedOwner5
  apply
    (inducedRightCosetCoordinates
      (absoluteValueDecompositionGroup K w.val)).injective
  funext q
  apply Units.ext
  change
    (((localTensorUnitsEquivLocalPlaceBlock vK hvK w z).val
        (Quotient.out q) :
          (LocalizedCompletion vK w)ˣ) :
      LocalizedCompletion vK w) =
      localTensorEvaluation vK hvK w
        (localTensorConjugation vK (Quotient.out q)
          (z : LocalTensorAlgebra (L := L) vK))
  exact
    localTensorUnitsEquivLocalPlaceBlock_apply_out_coe
      vK hvK w z q

/-- Equivariant concrete form: the actual tensor local factor
and the induced local block are equivalent compatibly with the full
Galois action. -/
theorem localTensorUnitsEquivLocalPlaceBlock_smul
    (τ : L ≃ₐ[K] L)
    (z : (LocalTensorAlgebra (L := L) vK)ˣ) :
    let :=
      decompositionGroupLocalUnitsAction vK hvK w
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    let : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.val.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.val w'.property
    let := localTensorUnitsAction (K := K) (L := L) vK
    localTensorUnitsEquivLocalPlaceBlock vK hvK w (τ • z) =
      τ • localTensorUnitsEquivLocalPlaceBlock vK hvK w z := by
  intro sharedOwner1 hK sharedOwner3 sharedOwner4 sharedOwner5 sharedOwner6
  rw [localTensorUnitsEquivLocalPlaceBlock_eq_orbitHom_apply,
    localTensorUnitsEquivLocalPlaceBlock_eq_orbitHom_apply]
  exact localTensorOrbitHom_smul vK hvK w τ z

/-- The inverse of the induced local-block equivalence is equivariant as well. -/
theorem localTensorUnitsEquivLocalPlaceBlock_symm_smul
    (τ : L ≃ₐ[K] L)
    (f : LocalPlaceBlock vK hvK w) :
    let :=
      decompositionGroupLocalUnitsAction vK hvK w
    let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let := AbsoluteValue.completionAlgebra vK w.val w.property
    let : ∀ w' : AbsoluteValueExtension vK L,
        Algebra vK.Completion w'.val.Completion :=
      fun w' ↦ AbsoluteValue.completionAlgebra vK w'.val w'.property
    let := localTensorUnitsAction (K := K) (L := L) vK
    (localTensorUnitsEquivLocalPlaceBlock vK hvK w).symm
        (τ • f) =
      τ •
        (localTensorUnitsEquivLocalPlaceBlock vK hvK w).symm f := by
  intro sharedOwner1 hK sharedOwner3 sharedOwner4 sharedOwner5 sharedOwner6
  apply
    (localTensorUnitsEquivLocalPlaceBlock
      vK hvK w).injective
  rw [MulEquiv.apply_symm_apply,
    localTensorUnitsEquivLocalPlaceBlock_smul,
    MulEquiv.apply_symm_apply]

end ProductEquivalences

end LocalClassFieldTheory
