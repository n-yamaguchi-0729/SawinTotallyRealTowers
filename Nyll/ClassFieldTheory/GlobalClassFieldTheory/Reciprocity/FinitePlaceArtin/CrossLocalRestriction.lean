/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.FinitePlaceModel

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.TowerRestriction
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.AdicCompletionComparison
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Algebra
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion
public import Nyll.ValuedFieldTheory.Valuation.Completion.FiniteLocalization

/-!
# Cross-base restriction of finite-place Artin homomorphisms

This module compares localized completions in a square of number fields with different base fields
and transports restriction through the corresponding decomposition groups.
-/



@[expose] public section

open scoped IsMulCommutative NNReal NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

universe uK uL uKp uLp uF uM uC uD uE uEp

variable {K : Type uK} {L : Type uL}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

private theorem finitePlaceArtinLocalizedCompletion_algebraMap
    {F : Type uF} {M : Type uM}
    [Field F] [NumberField F]
    [Field M] [NumberField M]
    [Algebra F M] [FiniteDimensional F M]
    (v : HeightOneSpectrum (𝓞 F))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv F v) M)
    (x : (NumberField.HeightOneSpectrum.adicAbv F v).Completion) :
    let vF := NumberField.HeightOneSpectrum.adicAbv F v
    let hvF : vF.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let hMF :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := F) w.val
    let : SMul F w.val.Completion := hMF.toSMul
    let : Algebra vF.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra vF w.val w.property
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vF w
    let U := finitePlaceExtensionEquivAbove
      (K := F) (L := M) v w
    let eF :
        vF.Completion ≃+* v.adicCompletion F :=
      (finitePlaceCompletionAlgEquiv v).toRingEquiv
    let eE :
        E ≃+* U.val.adicCompletion M :=
      (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
          vF hvF w).toRingEquiv.trans
        (finitePlaceExtensionAdicCompletionRingEquiv
          (K := F) (L := M) v w)
    eE (algebraMap vF.Completion E x) =
      finitePlaceAdicCompletionMap
        F M v U (eF x) := by
  intro vF hvF hMF sharedOwner4 sharedOwner5 E U eF eE
  change
    finitePlaceExtensionAdicCompletionRingEquiv
        (K := F) (L := M) v w
        (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
          vF hvF w (algebraMap vF.Completion E x)) =
      finitePlaceAdicCompletionMap
        F M v U
          (finitePlaceCompletionAlgEquiv v x)
  rw [
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
      vF hvF w).commutes]
  rw [←
    finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap
      F M v w]
  change
    finitePlaceExtensionAdicCompletionRingEquiv
        (K := F) (L := M) v w
        (algebraMap vF.Completion w.val.Completion x) =
      finitePlaceExtensionAdicCompletionRingEquiv
        (K := F) (L := M) v w
        (AbsoluteValue.completionMap vF w.val w.property
          ((finitePlaceCompletionAlgEquiv v).symm
            (finitePlaceCompletionAlgEquiv v x)))
  rw [
    (finitePlaceCompletionAlgEquiv v).symm_apply_apply,
    AbsoluteValue.completionAlgebra_algebraMap]

/-- The continuous ring homomorphism between base completions attached to a finite place lying above
another. -/
noncomputable def finitePlaceArtinRelativeCompletionRingHom
    {K' : Type uKp} [Field K'] [NumberField K']
    [Algebra K K']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v) :
    (NumberField.HeightOneSpectrum.adicAbv K v).Completion →+*
      (NumberField.HeightOneSpectrum.adicAbv K' W).Completion :=
  let eC :=
    (finitePlaceCompletionAlgEquiv v).toRingEquiv
  let eD :=
    (finitePlaceCompletionAlgEquiv W).toRingEquiv
  eD.symm.toRingHom.comp
    ((finitePlaceAdicCompletionMap
      K K' v ⟨W, hW⟩).comp eC.toRingHom)

/-- The finite-place map between the relative base completions is continuous. -/
theorem finitePlaceArtinRelativeCompletionRingHom_continuous
    {K' : Type uKp} [Field K'] [NumberField K']
    [Algebra K K']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v) :
    Continuous
      (finitePlaceArtinRelativeCompletionRingHom
        (K := K) (K' := K') v W hW) := by
  let eD :=
    (finitePlaceCompletionAlgEquiv W).toRingEquiv
  have hDsymm : Isometry eD.symm :=
    AddMonoidHomClass.isometry_of_norm eD.symm
      (finitePlaceCompletionAlgEquiv_symm_norm W)
  exact
    hDsymm.continuous.comp
      ((finitePlaceAdicCompletionMap_continuous
        K K' v ⟨W, hW⟩).comp
        (finitePlaceCompletionRingHom_isometry v).continuous)

/-- The localized completion at a finite place, with its completion-algebra
tower hidden behind one named type. -/
noncomputable abbrev finitePlaceArtinLocalizedCompletion
    (F : Type uF) (M : Type uM) [Field F] [NumberField F]
    [Field M] [NumberField M] [Algebra F M]
    (v : HeightOneSpectrum (𝓞 F))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv F v) M) : Type uM :=
  let vF := NumberField.HeightOneSpectrum.adicAbv F v
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vF w
  letI : Algebra vF.Completion E :=
    finitePlaceLocalArtinLocalizedAlgebra (K := F) (L := M) v w
  E

/-- The canonical map from the base completion into the localized completion,
with its construction tower confined to the definition body. -/
noncomputable def finitePlaceArtinLocalizedCompletionBaseRingHom
    (F : Type uF) (M : Type uM) [Field F] [NumberField F]
    [Field M] [NumberField M] [Algebra F M]
    (v : HeightOneSpectrum (𝓞 F))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv F v) M) :
    (NumberField.HeightOneSpectrum.adicAbv F v).Completion →+*
      finitePlaceArtinLocalizedCompletion F M v w := by
  let vF := NumberField.HeightOneSpectrum.adicAbv F v
  letI hwF :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := F) w.val
  letI : SMul F w.val.Completion := hwF.toSMul
  letI : Algebra vF.Completion w.val.Completion :=
    AbsoluteValue.completionAlgebra vF w.val w.property
  exact algebraMap vF.Completion
    (AlgebraicNumberTheory.Valuations.LocalizedCompletion vF w)

/-- The ring homomorphism between localized completions in a finite-place scalar tower. -/
noncomputable def finitePlaceArtinLocalizedCompletionRingHom
    {K' : Type uKp} {L' : Type uLp}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [NumberField L]
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w) :
    finitePlaceArtinLocalizedCompletion K L v w →+*
      finitePlaceArtinLocalizedCompletion K' L' W w' := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hvK' : vK'.IsNontrivial :=
    RayClass.adicAbv_isNontrivial W
  letI hwK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.val
  letI : SMul K w.val.Completion := hwK.toSMul
  letI : Algebra vK.Completion w.val.Completion :=
    AbsoluteValue.completionAlgebra vK w.val w.property
  letI hwK' :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K') w'.val
  letI : SMul K' w'.val.Completion := hwK'.toSMul
  letI : Algebra vK'.Completion w'.val.Completion :=
    AbsoluteValue.completionAlgebra vK' w'.val w'.property
  let U :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v w
  let U' :=
    finitePlaceExtensionEquivAbove
      (K := K') (L := L') W w'
  have hU'L : finitePlaceBelow (K := L) U'.val = U.val := by
    simpa only [
      U, U',
      finitePlaceExtensionEquivAbove_coe
    ] using hcentres
  let eE :
      AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w ≃+*
        U.val.adicCompletion L :=
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
        vK hvK w).toRingEquiv.trans
      (finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) v w)
  let eE' :
      AlgebraicNumberTheory.Valuations.LocalizedCompletion vK' w' ≃+*
        U'.val.adicCompletion L' :=
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
        vK' hvK' w').toRingEquiv.trans
      (finitePlaceExtensionAdicCompletionRingEquiv
        (K := K') (L := L') W w')
  exact
    eE'.symm.toRingHom.comp
      ((finitePlaceAdicCompletionMap
        L L' U.val ⟨U'.val, hU'L⟩).comp eE.toRingHom)

omit [IsAbelianGalois K L] in
/-- The localized-completion map agrees with the scalar-tower embedding on global elements. -/
theorem finitePlaceArtinLocalizedCompletion_towerPoint
    {K' : Type uKp} {L' : Type uLp}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [NumberField L]
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (x : (NumberField.HeightOneSpectrum.adicAbv K v).Completion) :
    finitePlaceArtinLocalizedCompletionBaseRingHom K' L' W w'
        (finitePlaceArtinRelativeCompletionRingHom
          (K := K) (K' := K') v W hW x) =
      finitePlaceArtinLocalizedCompletionRingHom
        (K := K) (L := L) (K' := K') (L' := L')
        v W w w' hcentres
        (finitePlaceArtinLocalizedCompletionBaseRingHom K L v w x) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hvK' : vK'.IsNontrivial :=
    RayClass.adicAbv_isNontrivial W
  let hwK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.val
  let : SMul K w.val.Completion := hwK.toSMul
  let : Algebra vK.Completion w.val.Completion :=
    AbsoluteValue.completionAlgebra vK w.val w.property
  let :=
    LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
  let hwK' :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K') w'.val
  let : SMul K' w'.val.Completion := hwK'.toSMul
  let : Algebra vK'.Completion w'.val.Completion :=
    AbsoluteValue.completionAlgebra vK' w'.val w'.property
  let :=
    LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK' w'
  let C := vK.Completion
  let D := vK'.Completion
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let E' := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK' w'
  let : Algebra C D :=
    (finitePlaceArtinRelativeCompletionRingHom
      (K := K) (K' := K') v W hW).toAlgebra
  let : Algebra E E' :=
    (finitePlaceArtinLocalizedCompletionRingHom
      (K := K) (L := L) (K' := K') (L' := L')
      v W w w' hcentres).toAlgebra
  let : Algebra C E' :=
    ((algebraMap D E').comp (algebraMap C D)).toAlgebra
  change algebraMap C E' x =
    algebraMap E E' (algebraMap C E x)
  let U :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v w
  let U' :=
    finitePlaceExtensionEquivAbove
      (K := K') (L := L') W w'
  have hU'L : finitePlaceBelow (K := L) U'.val = U.val := by
    simpa only [
      U, U',
      finitePlaceExtensionEquivAbove_coe
    ] using hcentres
  have hU'K :
      finitePlaceBelow (K := K) U'.val = v := by
    calc
      finitePlaceBelow (K := K) U'.val =
          finitePlaceBelow (K := K)
            (finitePlaceBelow (K := K') U'.val) := by
        rw [finitePlaceBelow_finitePlaceBelow]
      _ = finitePlaceBelow (K := K) W := by
        rw [U'.property]
      _ = v := hW
  let eC :
      C ≃+* v.adicCompletion K :=
    (finitePlaceCompletionAlgEquiv v).toRingEquiv
  let eD :
      D ≃+* W.adicCompletion K' :=
    (finitePlaceCompletionAlgEquiv W).toRingEquiv
  let eE :
      E ≃+* U.val.adicCompletion L :=
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
        vK hvK w).toRingEquiv.trans
      (finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) v w)
  let eE' :
      E' ≃+* U'.val.adicCompletion L' :=
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
        vK' hvK' w').toRingEquiv.trans
      (finitePlaceExtensionAdicCompletionRingEquiv
        (K := K') (L := L') W w')
  have hLowerBase (y : C) :
      eE (algebraMap C E y) =
        finitePlaceAdicCompletionMap
          K L v U (eC y) :=
    finitePlaceArtinLocalizedCompletion_algebraMap
      (F := K) (M := L) v w y
  have hUpperBase (y : D) :
      eE' (algebraMap D E' y) =
        finitePlaceAdicCompletionMap
          K' L' W U' (eD y) :=
    finitePlaceArtinLocalizedCompletion_algebraMap
      (F := K') (M := L') W w' y
  have hBaseMap (y : C) :
      eD (algebraMap C D y) =
        finitePlaceAdicCompletionMap
          K K' v ⟨W, hW⟩ (eC y) := by
    change
      eD (eD.symm
        (finitePlaceAdicCompletionMap
          K K' v ⟨W, hW⟩ (eC y))) =
        finitePlaceAdicCompletionMap
          K K' v ⟨W, hW⟩ (eC y)
    rw [eD.apply_symm_apply]
  apply eE'.injective
  calc
    eE' (algebraMap C E' x) =
        finitePlaceAdicCompletionMap
          K' L' W U'
          (finitePlaceAdicCompletionMap
            K K' v ⟨W, hW⟩ (eC x)) := by
      change eE' (algebraMap D E' (algebraMap C D x)) = _
      rw [hUpperBase, hBaseMap]
    _ =
        finitePlaceAdicCompletionMap
          K L' v ⟨U'.val, hU'K⟩ (eC x) :=
      finitePlaceAdicCompletionMap_comp
        K L' (M := K') v W U'.val hW U'.property hU'K (eC x)
    _ =
        finitePlaceAdicCompletionMap
          L L' U.val ⟨U'.val, hU'L⟩
          (finitePlaceAdicCompletionMap
            K L v U (eC x)) := by
      symm
      exact
        finitePlaceAdicCompletionMap_comp
          K L' (M := L) v U.val U'.val U.property hU'L hU'K (eC x)
    _ = eE' (algebraMap E E' (algebraMap C E x)) := by
      change
        _ =
          eE'
            (eE'.symm
              (finitePlaceAdicCompletionMap
                L L' U.val ⟨U'.val, hU'L⟩
                (eE (algebraMap C E x))))
      rw [eE'.apply_symm_apply, hLowerBase]

omit [IsAbelianGalois K L] in
private theorem finitePlaceArtinLocalizedCompletion_globalEmbedding
    {K' : Type uKp} {L' : Type uLp}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [NumberField L]
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (x : L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
    letI hwK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.val
    letI : SMul K w.val.Completion := hwK.toSMul
    letI : Algebra vK.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra vK w.val w.property
    letI hwK' :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K') w'.val
    letI : SMul K' w'.val.Completion := hwK'.toSMul
    letI : Algebra vK'.Completion w'.val.Completion :=
      AbsoluteValue.completionAlgebra vK' w'.val w'.property
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    let E' := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK' w'
    letI : Algebra E E' :=
      (finitePlaceArtinLocalizedCompletionRingHom
        (K := K) (L := L) (K' := K') (L' := L')
        v W w w' hcentres).toAlgebra
    algebraMap E E'
        (AbsoluteValue.toAlgebraicLocalization
          vK w.val w.property x) =
      AbsoluteValue.toAlgebraicLocalization
        vK' w'.val w'.property (algebraMap L L' x) := by
  intro vK vK'
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hvK' : vK'.IsNontrivial :=
    RayClass.adicAbv_isNontrivial W
  let hwK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.val
  let : SMul K w.val.Completion := hwK.toSMul
  let : Algebra vK.Completion w.val.Completion :=
    AbsoluteValue.completionAlgebra vK w.val w.property
  let hwK' :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K') w'.val
  let : SMul K' w'.val.Completion := hwK'.toSMul
  let : Algebra vK'.Completion w'.val.Completion :=
    AbsoluteValue.completionAlgebra vK' w'.val w'.property
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let E' := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK' w'
  let : Algebra E E' :=
    (finitePlaceArtinLocalizedCompletionRingHom
      (K := K) (L := L) (K' := K') (L' := L')
      v W w w' hcentres).toAlgebra
  let U :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v w
  let U' :=
    finitePlaceExtensionEquivAbove
      (K := K') (L := L') W w'
  have hU'L : finitePlaceBelow (K := L) U'.val = U.val := by
    simpa only [
      U, U',
      finitePlaceExtensionEquivAbove_coe
    ] using hcentres
  let eE :
      E ≃+* U.val.adicCompletion L :=
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
        vK hvK w).toRingEquiv.trans
      (finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) v w)
  let eE' :
      E' ≃+* U'.val.adicCompletion L' :=
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
        vK' hvK' w').toRingEquiv.trans
      (finitePlaceExtensionAdicCompletionRingEquiv
        (K := K') (L := L') W w')
  have hLowerConcrete :
      eE
          (AbsoluteValue.toAlgebraicLocalization
            vK w.val w.property x) =
        FinitePlace.embedding U.val x := by
    change
      finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) v w
          (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
            vK hvK w
            (AbsoluteValue.toAlgebraicLocalization
              vK w.val w.property x)) =
        FinitePlace.embedding U.val x
    rw [
      AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion_coe]
    change
      finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) v w
          (AbsoluteValue.toCompletion w.val x) =
        FinitePlace.embedding
          (finitePlaceExtensionCentre
            (K := K) (L := L) v w) x
    exact
      finitePlaceExtensionAdicCompletionRingEquiv_toCompletion
        (K := K) (L := L) v w x
  have hUpperConcrete :
      eE'
          (AbsoluteValue.toAlgebraicLocalization
            vK' w'.val w'.property (algebraMap L L' x)) =
        FinitePlace.embedding U'.val (algebraMap L L' x) := by
    change
      finitePlaceExtensionAdicCompletionRingEquiv
          (K := K') (L := L') W w'
          (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
            vK' hvK' w'
            (AbsoluteValue.toAlgebraicLocalization
              vK' w'.val w'.property (algebraMap L L' x))) =
        FinitePlace.embedding U'.val (algebraMap L L' x)
    rw [
      AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion_coe]
    change
      finitePlaceExtensionAdicCompletionRingEquiv
          (K := K') (L := L') W w'
          (AbsoluteValue.toCompletion w'.val (algebraMap L L' x)) =
        FinitePlace.embedding
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w')
          (algebraMap L L' x)
    exact
      finitePlaceExtensionAdicCompletionRingEquiv_toCompletion
        (K := K') (L := L') W w' (algebraMap L L' x)
  apply eE'.injective
  change
    eE'
        (eE'.symm
          (finitePlaceAdicCompletionMap
            L L' U.val ⟨U'.val, hU'L⟩
            (eE
              (AbsoluteValue.toAlgebraicLocalization
                vK w.val w.property x)))) =
      eE'
        (AbsoluteValue.toAlgebraicLocalization
          vK' w'.val w'.property (algebraMap L L' x))
  rw [eE'.apply_symm_apply, hLowerConcrete, hUpperConcrete]
  change
    finitePlaceAdicCompletionMap
        L L' U.val ⟨U'.val, hU'L⟩
        (x : U.val.adicCompletion L) =
      (algebraMap L L' x : U'.val.adicCompletion L')
  exact
    finitePlaceAdicCompletionMap_coe
      L L' U.val ⟨U'.val, hU'L⟩ x

/-- Localized automorphisms with the completion tower hidden behind one named
type. -/
noncomputable abbrev finitePlaceArtinLocalizedAutomorphism
    (F : Type uF) (M : Type uM) [Field F] [NumberField F]
    [Field M] [NumberField M] [Algebra F M]
    (v : HeightOneSpectrum (𝓞 F))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv F v) M) : Type uM :=
  let vF := NumberField.HeightOneSpectrum.adicAbv F v
  let E := finitePlaceArtinLocalizedCompletion F M v w
  letI : Algebra vF.Completion E :=
    finitePlaceLocalArtinLocalizedAlgebra (K := F) (L := M) v w
  E ≃ₐ[vF.Completion] E

/-- Local restriction together with its commutation law on the specified
embedding of completions. -/
noncomputable def finitePlaceCrossLocalRestrictionWithAction
    {K' : Type uKp} {L' : Type uLp}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [NumberField L]
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w) :
    { f : finitePlaceArtinLocalizedAutomorphism K' L' W w' →*
        finitePlaceArtinLocalizedAutomorphism K L v w //
      ∀ (τ : finitePlaceArtinLocalizedAutomorphism K' L' W w')
        (x : finitePlaceArtinLocalizedCompletion K L v w),
        finitePlaceArtinLocalizedCompletionRingHom v W w w' hcentres (f τ x) =
          τ (finitePlaceArtinLocalizedCompletionRingHom v W w w' hcentres x) } := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
  let C := vK.Completion
  let D := vK'.Completion
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let E' := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK' w'
  let : Algebra C E := finitePlaceLocalArtinLocalizedAlgebra v w
  let : Algebra D E' := finitePlaceLocalArtinLocalizedAlgebra W w'
  let : Algebra C D :=
    (finitePlaceArtinRelativeCompletionRingHom
      (K := K) (K' := K') v W hW).toAlgebra
  let : Algebra E E' :=
    (finitePlaceArtinLocalizedCompletionRingHom
      (K := K) (L := L) (K' := K') (L' := L') v W w w' hcentres).toAlgebra
  let : Algebra C E' :=
    ((finitePlaceArtinLocalizedCompletionBaseRingHom K' L' W w').comp
      (finitePlaceArtinRelativeCompletionRingHom v W hW)).toAlgebra
  let : IsScalarTower C D E' := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower C E E' :=
    IsScalarTower.of_algebraMap_eq' <| by
      apply RingHom.ext
      intro x
      exact finitePlaceArtinLocalizedCompletion_towerPoint v W hW w w' hcentres x
  let : FiniteDimensional C E := finitePlaceLocalArtinFiniteDimensional v w
  let : IsAbelianGalois C E := finitePlaceLocalArtinIsAbelianGalois v w
    (inferInstance : FiniteDimensional K L)
  let : Normal C E := (inferInstance : IsAbelianGalois C E).toIsGalois.to_normal
  refine ⟨(AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom C), ?_⟩
  intro τ x
  exact AlgEquiv.restrictNormal_commutes ((AlgEquiv.restrictScalarsHom C) τ) E x

/-- Restriction of localized automorphisms across a finite-place square with
different base fields. -/
noncomputable def finitePlaceCrossLocalRestrictionMonoidHom
    {K' : Type uKp} {L' : Type uLp}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [NumberField L]
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w) :
    finitePlaceArtinLocalizedAutomorphism K' L' W w' →*
      finitePlaceArtinLocalizedAutomorphism K L v w :=
  (finitePlaceCrossLocalRestrictionWithAction v W hW w w' hcentres).val

/-- The localized restriction commutes with the specified embedding of the
lower completion into the upper completion. -/
theorem finitePlaceCrossLocalRestrictionMonoidHom_commutes
    {K' : Type uKp} {L' : Type uLp}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [NumberField L]
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (τ : finitePlaceArtinLocalizedAutomorphism K' L' W w')
    (x : finitePlaceArtinLocalizedCompletion K L v w) :
    finitePlaceArtinLocalizedCompletionRingHom v W w w' hcentres
        (finitePlaceCrossLocalRestrictionMonoidHom v W hW w w' hcentres τ x) =
      τ (finitePlaceArtinLocalizedCompletionRingHom v W w w' hcentres x) := by
  exact (finitePlaceCrossLocalRestrictionWithAction v W hW w w' hcentres).property τ x

private theorem finitePlaceDecompositionEquiv_symm_action
    {F : Type uF} {M : Type uM}
    [Field F] [Field M] [Algebra F M] [IsGalois F M]
    (vF : AbsoluteValue F ℝ)
    (hvF : vF.IsNontrivial)
    (wF : AbsoluteValueExtension vF M)
    (tau :
      letI hwF :=
        AbsoluteValue.extensionCompletionAlgebra
          (K := F) wF.val
      letI : SMul F wF.val.Completion := hwF.toSMul
      letI : Algebra vF.Completion wF.val.Completion :=
        AbsoluteValue.completionAlgebra vF wF.val wF.property
      let E :=
        AlgebraicNumberTheory.Valuations.LocalizedCompletion vF wF
      E ≃ₐ[vF.Completion] E)
    (z : M) :
    let hwF :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := F) wF.val
    let : SMul F wF.val.Completion := hwF.toSMul
    let : Algebra vF.Completion wF.val.Completion :=
      AbsoluteValue.completionAlgebra vF wF.val wF.property
    let E :=
      AlgebraicNumberTheory.Valuations.LocalizedCompletion vF wF
    let e :
        absoluteValueDecompositionGroup F wF.val ≃*
          (E ≃ₐ[vF.Completion] E) :=
      decompositionGroupEquivAlgebraicLocalizationAut
        vF hvF wF
    let embedding : M →+* E :=
      AbsoluteValue.toAlgebraicLocalization vF wF.val wF.property
    embedding (((e.symm tau).val : M ≃ₐ[F] M) z) =
      tau (embedding z) := by
  intro hwF sharedOwner2 sharedOwner3 E e embedding
  calc
    embedding (((e.symm tau).val : M ≃ₐ[F] M) z) =
        e (e.symm tau) (embedding z) := by
      rw [
        localizationRamificationGroups_decompositionGroupEquiv_toLocalization]
    _ = tau (embedding z) := by
      rw [e.apply_symm_apply]

private theorem finitePlaceCrossDecompositionTransport_core
    {K : Type uK} {K' : Type uKp} {L : Type uL} {L' : Type uLp}
    {C : Type uC} {D : Type uD} {E : Type uE} {E' : Type uEp}
    [Field K] [Field K'] [Field L] [Field L']
    [Field C] [Field D] [Field E] [Field E']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra K L] [Algebra L L'] [IsScalarTower K L L']
    [Normal K L]
    [Algebra C E] [Algebra D E']
    (phiLower : (E ≃ₐ[C] E) → (L ≃ₐ[K] L))
    (phiUpper : (E' ≃ₐ[D] E') → (L' ≃ₐ[K'] L'))
    (restrict : (E' ≃ₐ[D] E') → (E ≃ₐ[C] E))
    (lowerEmbedding : L →+* E)
    (upperEmbedding : L' →+* E')
    (localEmbedding : E →+* E')
    (hEmbedding : ∀ z : L,
      localEmbedding (lowerEmbedding z) =
        upperEmbedding (algebraMap L L' z))
    (hUpperAction : ∀ (tau : E' ≃ₐ[D] E') (z : L'),
      upperEmbedding (phiUpper tau z) =
        tau (upperEmbedding z))
    (hLowerAction : ∀ (tau : E ≃ₐ[C] E) (z : L),
      tau (lowerEmbedding z) =
        lowerEmbedding (phiLower tau z))
    (hRestrict : ∀ (tau : E' ≃ₐ[D] E') (y : E),
      localEmbedding (restrict tau y) = tau (localEmbedding y))
    (tauUpper : E' ≃ₐ[D] E') :
    AlgEquiv.restrictNormalHom L
        (AlgEquiv.restrictScalarsHom K (phiUpper tauUpper)) =
      phiLower (restrict tauUpper) := by
  let tauLower := restrict tauUpper
  apply AlgEquiv.ext
  intro z
  apply (algebraMap L L').injective
  apply upperEmbedding.injective
  calc
    upperEmbedding
        (algebraMap L L'
          ((AlgEquiv.restrictNormalHom L
            (AlgEquiv.restrictScalarsHom K
              (phiUpper tauUpper))) z)) =
      upperEmbedding
        (phiUpper tauUpper (algebraMap L L' z)) := by
      exact congrArg upperEmbedding
        (AlgEquiv.restrictNormal_commutes
          (AlgEquiv.restrictScalarsHom K
            (phiUpper tauUpper)) L z)
    _ = tauUpper
        (upperEmbedding (algebraMap L L' z)) :=
      hUpperAction tauUpper (algebraMap L L' z)
    _ = tauUpper (localEmbedding (lowerEmbedding z)) :=
      congrArg tauUpper (hEmbedding z).symm
    _ = localEmbedding (tauLower (lowerEmbedding z)) :=
      (hRestrict tauUpper (lowerEmbedding z)).symm
    _ = localEmbedding (lowerEmbedding (phiLower tauLower z)) :=
      congrArg localEmbedding (hLowerAction tauLower z)
    _ = upperEmbedding
        (algebraMap L L' (phiLower tauLower z)) := by
      rw [hEmbedding]

/-- Restriction through the completed local square agrees with restriction of
the corresponding global decomposition-group automorphisms. -/
theorem finitePlaceCrossDecompositionTransport
    {K' : Type uKp} {L' : Type uLp}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [NumberField L]
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (tauUpper : finitePlaceArtinLocalizedAutomorphism K' L' W w') :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K))
        (finitePlaceLocalToGlobalMonoidHom
          (K := K') (L := L') W w' tauUpper) =
      finitePlaceLocalToGlobalMonoidHom
        (K := K) (L := L) v w
        (finitePlaceCrossLocalRestrictionMonoidHom
          (K := K) (L := L) (K' := K') (L' := L')
          v W hW w w' hcentres tauUpper) := by
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let hvK' : vK'.IsNontrivial :=
      RayClass.adicAbv_isNontrivial W
    let C := vK.Completion
    let D := vK'.Completion
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    let E' := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK' w'
    let : Algebra C E :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := L) v w
    let : Algebra D E' :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K') (L := L') W w'
    let dLower := finitePlaceLocalToGlobalMonoidHom (K := K) (L := L) v w
    let dUpper := finitePlaceLocalToGlobalMonoidHom (K := K') (L := L') W w'
    let lowerEmbedding : L →+* E :=
      AbsoluteValue.toAlgebraicLocalization vK w.val w.property
    let upperEmbedding : L' →+* E' :=
      AbsoluteValue.toAlgebraicLocalization vK' w'.val w'.property
    let localEmbedding := finitePlaceArtinLocalizedCompletionRingHom v W w w' hcentres
    let restrict := finitePlaceCrossLocalRestrictionMonoidHom v W hW w w' hcentres
    have hEmbedding := finitePlaceArtinLocalizedCompletion_globalEmbedding v W w w' hcentres
    have hRestrict := finitePlaceCrossLocalRestrictionMonoidHom_commutes v W hW w w' hcentres
    have hUpperAction
        (tau : E' ≃ₐ[D] E') (z : L') :
        upperEmbedding
            (dUpper tau z) =
          tau (upperEmbedding z) := by
      exact
        finitePlaceDecompositionEquiv_symm_action
          vK' hvK' w' tau z
    have hLowerAction
        (tau : E ≃ₐ[C] E) (z : L) :
        tau (lowerEmbedding z) =
          lowerEmbedding
            (dLower tau z) := by
      exact
        (finitePlaceDecompositionEquiv_symm_action
          vK hvK w tau z).symm
    exact
      finitePlaceCrossDecompositionTransport_core
        dLower dUpper restrict lowerEmbedding upperEmbedding localEmbedding
        hEmbedding hUpperAction hLowerAction hRestrict tauUpper

end Reciprocity
end GlobalClassFieldTheory
