/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.NormUnitsBaseChange
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.ArchimedeanNormQuotient
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormApproximation.InfinitePlaces
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.LocalComponent
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion
public import Nyll.ValuedFieldTheory.Valuation.Completion.FiniteLocalization

/-!
# The norm image of an archimedean tensor factor

For a finite Galois extension `L / K`, the determinant-norm image on
`K_v ⊗[K] L` is the field-norm subgroup of any completion of `L` above
the infinite place `v`.  This is the archimedean counterpart of the
finite-place tensor-norm comparison.
-/



@[expose] public section

open scoped NumberField TensorProduct

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver
open NumberField

noncomputable section

universe u v

open LocalClassFieldTheory

open LocalFieldTheory

variable {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]

/-- The determinant-norm image on the actual archimedean tensor factor
is the field-norm subgroup of any completion above the base place. -/
theorem infiniteTensorNormSubgroup_eq_localNormSubgroup
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    let : w.val.LiesOver v.val :=
      ⟨congrArg (fun q : InfinitePlace K => q.val) hw⟩
    infiniteTensorNormSubgroup (K := K) (L := L) v =
      localNormSubgroup v.Completion w.Completion := by
  intro sharedOwner1
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.val
  let : SMul K u.val.Completion :=
    hL.toSMul
  let : Algebra v.val.Completion u.val.Completion :=
    AbsoluteValue.completionAlgebra v.val u.val u.property
  let : Algebra v.val.Completion w.val.Completion :=
    AbsoluteValue.completionAlgebra v.val w.val
      (infinitePlaceAbsoluteValueExtension v w hw).property
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion v.val u
  let : Module.Finite v.val.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
      v.val v.isNontrivial u
  let eVField :
      v.Completion ≃+* v.val.Completion :=
    (infinitePlaceCompletionAlgEquiv
      (K := K) v).toRingEquiv
  let eWField :
      w.Completion ≃+* w.val.Completion :=
    (infinitePlaceCompletionAlgEquiv
      (K := L) w).toRingEquiv
  let eVUnits :
      v.Completionˣ ≃* v.val.Completionˣ :=
    Units.mapEquiv eVField.toMulEquiv
  let eTensorUnits :
      (v.Completion ⊗[K] L)ˣ ≃*
        (LocalTensorAlgebra (L := L) v.val)ˣ :=
    infinitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v
  have hTensorNorm
      (z : (v.Completion ⊗[K] L)ˣ) :
      eVUnits
          (infiniteTensorDetNorm
            (K := K) (L := L) v z) =
        localTensorDetNorm
          (K := K) (L := L) v.val
          (eTensorUnits z) := by
    apply Units.ext
    change
      eVField
          (Algebra.norm v.Completion
            (z : v.Completion ⊗[K] L)) =
        Algebra.norm v.val.Completion
          (infinitePlaceLocalTensorAlgEquiv
            (K := K) (L := L) v
            (z : v.Completion ⊗[K] L))
    exact
      _root_.map_norm_tensorProduct_baseChange
        (K := K) (L := L)
        (infinitePlaceCompletionAlgEquiv
          (K := K) v).toAlgHom
        (z : v.Completion ⊗[K] L)
  have hTensorTransport :
      infiniteTensorNormSubgroup
          (K := K) (L := L) v =
        (localTensorNormSubgroup
          (K := K) (L := L) v.val).map
            eVUnits.symm.toMonoidHom := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine
        ⟨localTensorDetNorm
            (K := K) (L := L) v.val
            (eTensorUnits z),
          ⟨eTensorUnits z, rfl⟩, ?_⟩
      apply eVUnits.injective
      change
        eVUnits
            (eVUnits.symm
              (localTensorDetNorm
                (K := K) (L := L) v.val
                (eTensorUnits z))) =
          eVUnits
            (infiniteTensorDetNorm
              (K := K) (L := L) v z)
      rw [eVUnits.apply_symm_apply]
      exact (hTensorNorm z).symm
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨eTensorUnits.symm z, ?_⟩
      apply eVUnits.injective
      change
        eVUnits
            (infiniteTensorDetNorm
              (K := K) (L := L) v
              (eTensorUnits.symm z)) =
          eVUnits
            (eVUnits.symm
              (localTensorDetNorm
                (K := K) (L := L) v.val z))
      rw [hTensorNorm, eTensorUnits.apply_symm_apply,
        eVUnits.apply_symm_apply]
  let eLocalized :
      E ≃ₐ[v.val.Completion] w.val.Completion :=
    AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
      v.val v.isNontrivial u
  let eBase :
      v.val.Completion ≃+* v.Completion :=
    eVField.symm
  let eExtension :
      E ≃+* w.Completion :=
    eLocalized.toRingEquiv.trans eWField.symm
  have hLocalized (x : v.val.Completion) :
      eExtension (algebraMap v.val.Completion E x) =
        AbsoluteValue.completionMap v.val u.val u.property x := by
    change eWField.symm (eLocalized (algebraMap v.val.Completion E x)) = _
    rw [eLocalized.commutes]; rfl
  let : Algebra v.Completion w.Completion :=
    AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  have hCompatible :
      RingHom.comp
          (algebraMap v.Completion w.Completion)
          eBase =
        RingHom.comp eExtension
          (algebraMap v.val.Completion E) := by
    apply RingHom.ext
    intro x
    change algebraMap v.Completion w.Completion (eBase x) =
      eExtension (algebraMap v.val.Completion E x)
    rw [hLocalized, AbsoluteValue.Completion.algebraMap_apply_of_liesOver v.val w.val]; rfl
  have hNormTransport := localNormSubgroup_map_ringEquiv eBase eExtension hCompatible
  rw [hTensorTransport,
    localTensorNormSubgroup_eq_localNormSubgroup
      (K := K) (L := L) v.val u v.isNontrivial]
  exact hNormTransport
