/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.FinitePlaceModel

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Conjugation
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Algebra
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.GeneralTowerNaturality
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UniverseArtin
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Extension
public import Nyll.ValuedFieldTheory.Valuation.Completion.FiniteLocalization

/-!
# Restriction in a finite-place Artin tower

This module restricts finite-place extensions through an intermediate field and proves restriction
naturality for the corresponding global Artin homomorphisms.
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

universe uK uL uE

variable {K : Type uK} {L : Type uL}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- Restrict an extension of a finite place through an intermediate
field in a scalar tower. -/
def restrictFinitePlaceExtension
    {E : Type uE}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) E where
  val :=
    w.val.comp (f := algebraMap E L)
      (algebraMap E L).injective
  property x := by
    change
      w.val (algebraMap E L (algebraMap K E x)) =
        NumberField.HeightOneSpectrum.adicAbv K v x
    rw [← IsScalarTower.algebraMap_apply K E L]
    exact w.property x

omit [NumberField K] [FiniteDimensional K L]
    [IsAbelianGalois K L] in
/-- Completion maps compose along a scalar tower when the three
absolute values extend one another. -/
theorem absoluteValueCompletionMap_comp_of_isScalarTower
    {E : Type uE}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    (vK : AbsoluteValue K ℝ)
    (vE : AbsoluteValue E ℝ)
    (vL : AbsoluteValue L ℝ)
    (hKE : AbsoluteValue.Extends vK vE)
    (hEL : AbsoluteValue.Extends vE vL)
    (hKL : AbsoluteValue.Extends vK vL) :
    (AbsoluteValue.completionMap vE vL hEL).comp
        (AbsoluteValue.completionMap vK vE hKE) =
      AbsoluteValue.completionMap vK vL hKL := by
  apply RingHom.ext
  intro x
  have h := (AbsoluteValue.denseRange_toCompletion vK).equalizer
    ((AbsoluteValue.completionMap_isometry vE vL hEL).continuous.comp
      (AbsoluteValue.completionMap_isometry vK vE hKE).continuous)
    (AbsoluteValue.completionMap_isometry vK vL hKL).continuous
  apply congrFun (h ?_) x
  funext a
  change AbsoluteValue.completionMap vE vL hEL
      (AbsoluteValue.completionMap vK vE hKE (AbsoluteValue.toCompletion vK a)) =
    AbsoluteValue.completionMap vK vL hKL (AbsoluteValue.toCompletion vK a)
  simp only [AbsoluteValue.toCompletion_eq_algebraMap, AbsoluteValue.completionMap_coe,
    IsScalarTower.algebraMap_apply K E L]

/-- The completion map in a number-field tower restricts to the
corresponding algebraic localizations. -/
noncomputable def finitePlaceRestrictedLocalizedCompletionAlgHom
    {E : Type uE}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let wE :=
      restrictFinitePlaceExtension
        (K := K) (L := L) (E := E) v wL
    let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
    let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
    letI : Algebra vK.Completion EL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := E) v wE
    letI : Algebra vK.Completion LL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := L) v wL
    EL →ₐ[vK.Completion] LL := by
  intro vK
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let wE :=
    restrictFinitePlaceExtension
      (K := K) (L := L) (E := E) v wL
  letI hEK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wE.val
  letI : SMul K wE.val.Completion := hEK.toSMul
  letI : Algebra vK.Completion wE.val.Completion :=
    AbsoluteValue.completionAlgebra vK wE.val wE.property
  letI hLK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wL.val
  letI : SMul K wL.val.Completion := hLK.toSMul
  letI : Algebra vK.Completion wL.val.Completion :=
    AbsoluteValue.completionAlgebra vK wL.val wL.property
  let hwEL : AbsoluteValue.Extends wE.val wL.val := by
    intro x
    rfl
  letI : Algebra wE.val.Completion wL.val.Completion :=
    AbsoluteValue.completionAlgebra wE.val wL.val hwEL
  have hcompletion :
      (AbsoluteValue.completionMap wE.val wL.val hwEL).comp
          (AbsoluteValue.completionMap vK wE.val wE.property) =
        AbsoluteValue.completionMap vK wL.val wL.property :=
    absoluteValueCompletionMap_comp_of_isScalarTower
      (K := K) (L := L) (E := E)
      vK wE.val wL.val wE.property hwEL wL.property
  let completionAlgHom :
      wE.val.Completion →ₐ[vK.Completion]
        wL.val.Completion :=
    { __ := AbsoluteValue.completionMap wE.val wL.val hwEL
      commutes' := fun x => by
        change
          AbsoluteValue.completionMap wE.val wL.val hwEL
              (AbsoluteValue.completionMap
                vK wE.val wE.property x) =
            AbsoluteValue.completionMap
              vK wL.val wL.property x
        exact DFunLike.congr_fun hcompletion x }
  let EL :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
  let LL :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
  let eE :
      EL ≃ₐ[vK.Completion] wE.val.Completion :=
    AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
      vK hvK wE
  let eL :
      LL ≃ₐ[vK.Completion] wL.val.Completion :=
    AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
      vK hvK wL
  let localizationAlgHom :
      EL →ₐ[vK.Completion] LL :=
    eL.symm.toAlgHom.comp
      (completionAlgHom.comp eE.toAlgHom)
  exact localizationAlgHom

omit [IsAbelianGalois K L] in
/-- The restricted-localization map agrees with the original
number-field embedding on the intermediate field. -/
theorem finitePlaceRestrictedLocalizedCompletionAlgHom_toAlgebraicLocalization
    {E : Type uE}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : E) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let wE :=
      restrictFinitePlaceExtension
        (K := K) (L := L) (E := E) v wL
    let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
    let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
    letI : Algebra vK.Completion EL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := E) v wE
    letI : Algebra vK.Completion LL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := L) v wL
    finitePlaceRestrictedLocalizedCompletionAlgHom
        (K := K) (L := L) (E := E) v wL
        (AbsoluteValue.toAlgebraicLocalization
          vK wE.val wE.property x) =
      AbsoluteValue.toAlgebraicLocalization
        vK wL.val wL.property (algebraMap E L x) := by
  intro vK
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let wE :=
    restrictFinitePlaceExtension
      (K := K) (L := L) (E := E) v wL
  let hEK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wE.val
  let : SMul K wE.val.Completion := hEK.toSMul
  let : Algebra vK.Completion wE.val.Completion :=
    AbsoluteValue.completionAlgebra vK wE.val wE.property
  let hLK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wL.val
  let : SMul K wL.val.Completion := hLK.toSMul
  let : Algebra vK.Completion wL.val.Completion :=
    AbsoluteValue.completionAlgebra vK wL.val wL.property
  let hwEL : AbsoluteValue.Extends wE.val wL.val := by
    intro z
    rfl
  let : Algebra wE.val.Completion wL.val.Completion :=
    AbsoluteValue.completionAlgebra wE.val wL.val hwEL
  let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
  let eL :
      LL ≃ₐ[vK.Completion] wL.val.Completion :=
    AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
      vK hvK wL
  apply eL.injective
  change
    AbsoluteValue.completionMap wE.val wL.val hwEL
        (AbsoluteValue.toCompletion wE.val x) =
      AbsoluteValue.toCompletion wL.val
        (algebraMap E L x)
  rw [AbsoluteValue.toCompletion_eq_algebraMap,
    AbsoluteValue.completionMap_coe]

omit [NumberField K] [FiniteDimensional K L] [IsAbelianGalois K L] in
/-- A compatible embedding of algebraic localizations carries
restriction of decomposition-group elements to restriction of the
corresponding local automorphisms. -/
theorem decompositionGroupEquivAlgebraicLocalizationAut_restrict_of_commutes [IsGalois K L]
    {E : Type uE}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (wE : AbsoluteValueExtension vK E)
    (wL : AbsoluteValueExtension vK L) :
    let hEK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) wE.val
    let : SMul K wE.val.Completion := hEK.toSMul
    let : Algebra vK.Completion wE.val.Completion :=
      AbsoluteValue.completionAlgebra vK wE.val wE.property
    let hLK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) wL.val
    let : SMul K wL.val.Completion := hLK.toSMul
    let : Algebra vK.Completion wL.val.Completion :=
      AbsoluteValue.completionAlgebra vK wL.val wL.property
    let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
    let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
    ∀ (localizationEmbedding : EL →ₐ[vK.Completion] LL),
      let hELL : Algebra EL LL :=
        localizationEmbedding.toRingHom.toAlgebra
      let : SMul EL LL := hELL.toSMul
      let : IsScalarTower vK.Completion EL LL :=
        IsScalarTower.of_algebraMap_eq' (by
          apply RingHom.ext
          intro x
          exact (localizationEmbedding.commutes x).symm)
      let : FiniteDimensional vK.Completion EL :=
        AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
          vK hvK wE
      let : IsAbelianGalois vK.Completion EL :=
        LocalClassFieldTheory.localizedCompletion_isAbelianGalois
          vK hvK wE
      let eDE :
          absoluteValueDecompositionGroup K wE.val ≃*
            (EL ≃ₐ[vK.Completion] EL) :=
        decompositionGroupEquivAlgebraicLocalizationAut
          vK hvK wE
      let eDL :
          absoluteValueDecompositionGroup K wL.val ≃*
            (LL ≃ₐ[vK.Completion] LL) :=
        decompositionGroupEquivAlgebraicLocalizationAut
          vK hvK wL
      (∀ z : E,
        localizationEmbedding
            (AbsoluteValue.toAlgebraicLocalization
              vK wE.val wE.property z) =
          AbsoluteValue.toAlgebraicLocalization
            vK wL.val wL.property (algebraMap E L z)) →
        ∀ tauL : LL ≃ₐ[vK.Completion] LL,
          AlgEquiv.restrictNormalHom E
              ((eDL.symm tauL).val : L ≃ₐ[K] L) =
            ((eDE.symm
              (AlgEquiv.restrictNormalHom EL tauL)).val :
                E ≃ₐ[K] E) := by
  intro hEK sharedOwner2 sharedOwner3 hLK sharedOwner5 sharedOwner6 EL LL localizationEmbedding
    hELL smulELL towerELL finiteEL abelianEL eDE eDL hlocalization tauL
  let rhoL : absoluteValueDecompositionGroup K wL.val :=
    eDL.symm tauL
  let tauE := AlgEquiv.restrictNormalHom EL tauL
  let rhoE : absoluteValueDecompositionGroup K wE.val :=
    eDE.symm tauE
  change
    AlgEquiv.restrictNormalHom E
        (rhoL.val : L ≃ₐ[K] L) =
      (rhoE.val : E ≃ₐ[K] E)
  apply AlgEquiv.ext
  intro z
  apply (algebraMap E L).injective
  apply
    (AbsoluteValue.toAlgebraicLocalization
      vK wL.val wL.property).injective
  let u : EL :=
    AbsoluteValue.toAlgebraicLocalization
      vK wE.val wE.property z
  have hcommutes :
      tauL (localizationEmbedding u) =
        localizationEmbedding
          ((AlgEquiv.restrictNormalHom EL tauL) u) := by
    change
      tauL (algebraMap EL LL u) =
        algebraMap EL LL
          ((AlgEquiv.restrictNormalHom EL tauL) u)
    exact
      (AlgEquiv.restrictNormal_commutes
        tauL EL u).symm
  calc
    AbsoluteValue.toAlgebraicLocalization vK wL.val wL.property
        (algebraMap E L
          ((AlgEquiv.restrictNormalHom E
            (rhoL.val : L ≃ₐ[K] L)) z)) =
      AbsoluteValue.toAlgebraicLocalization vK wL.val wL.property
        ((rhoL.val : L ≃ₐ[K] L)
          (algebraMap E L z)) := by
            exact congrArg
              (AbsoluteValue.toAlgebraicLocalization
                vK wL.val wL.property)
              (AlgEquiv.restrictNormal_commutes
                (rhoL.val : L ≃ₐ[K] L) E z)
    _ = eDL rhoL
        (AbsoluteValue.toAlgebraicLocalization
          vK wL.val wL.property (algebraMap E L z)) := by
            rw [localizationRamificationGroups_decompositionGroupEquiv_toLocalization]
    _ = tauL
        (AbsoluteValue.toAlgebraicLocalization
          vK wL.val wL.property (algebraMap E L z)) := by
            rw [eDL.apply_symm_apply]
    _ = tauL
        (localizationEmbedding
          (AbsoluteValue.toAlgebraicLocalization
            vK wE.val wE.property z)) := by
            rw [hlocalization]
    _ = localizationEmbedding
        ((AlgEquiv.restrictNormalHom EL tauL)
          (AbsoluteValue.toAlgebraicLocalization
            vK wE.val wE.property z)) := by
            exact hcommutes
    _ = localizationEmbedding
        (tauE
          (AbsoluteValue.toAlgebraicLocalization
            vK wE.val wE.property z)) := by
            rfl
    _ = localizationEmbedding
        (eDE rhoE
          (AbsoluteValue.toAlgebraicLocalization
            vK wE.val wE.property z)) := by
            rw [eDE.apply_symm_apply]
    _ = localizationEmbedding
        (AbsoluteValue.toAlgebraicLocalization vK wE.val wE.property
          ((rhoE.val : E ≃ₐ[K] E) z)) := by
            rw [localizationRamificationGroups_decompositionGroupEquiv_toLocalization]
    _ = AbsoluteValue.toAlgebraicLocalization vK wL.val wL.property
        (algebraMap E L
          ((rhoE.val : E ≃ₐ[K] E) z)) := by
            rw [hlocalization]

/-- Restrict local automorphisms through an abelian intermediate field. -/
noncomputable def finitePlaceLocalRestrictionMonoidHom
    {E : Type uE}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let wE :=
      restrictFinitePlaceExtension
        (K := K) (L := L) (E := E) v wL
    let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
    let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
    let : Algebra vK.Completion EL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := E) v wE
    let : Algebra vK.Completion LL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := L) v wL
    (LL ≃ₐ[vK.Completion] LL) →*
      (EL ≃ₐ[vK.Completion] EL) := by
  intro vK wE EL LL sharedOwner5 sharedOwner6
  let localizationAlgHom :=
    finitePlaceRestrictedLocalizedCompletionAlgHom
      (K := K) (L := L) (E := E) v wL
  letI hELL : Algebra EL LL :=
    localizationAlgHom.toRingHom.toAlgebra
  letI : SMul EL LL := hELL.toSMul
  letI : IsScalarTower vK.Completion EL LL :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (localizationAlgHom.commutes x).symm)
  letI : FiniteDimensional vK.Completion EL :=
    finitePlaceLocalArtinFiniteDimensional (K := K) (L := E) v wE
  letI : IsAbelianGalois vK.Completion EL :=
    finitePlaceLocalArtinIsAbelianGalois (K := K) (L := E) v wE
      (inferInstance : FiniteDimensional K E)
  letI hGaloisEL : IsGalois vK.Completion EL :=
    (inferInstance :
      IsAbelianGalois vK.Completion EL).toIsGalois
  letI : Normal vK.Completion EL :=
    hGaloisEL.to_normal
  exact AlgEquiv.restrictNormalHom EL

omit [IsAbelianGalois K L] in
/-- Restriction of global decomposition-group elements agrees with
restriction of the corresponding automorphisms of algebraic
localizations, pointwise on local automorphisms. -/
theorem finitePlaceDecompositionTransport_restrict_tower_apply [IsGalois K L]
    {E : Type uE}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension (HeightOneSpectrum.adicAbv K v) L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let wE := restrictFinitePlaceExtension (E := E) v wL
    let LL := LocalizedCompletion vK wL
    letI : Algebra vK.Completion LL := finitePlaceLocalArtinLocalizedAlgebra v wL
    let dL := finitePlaceLocalToGlobalMonoidHom v wL
    let dE := finitePlaceLocalToGlobalMonoidHom v wE
    let restrict := finitePlaceLocalRestrictionMonoidHom (E := E) v wL
    ∀ tauL : Gal(LL/vK.Completion),
      AlgEquiv.restrictNormalHom E (dL tauL) = dE (restrict tauL) := by
  intro vK wE LL dL dE restrict tauL
  let hvK := RayClass.adicAbv_isNontrivial v
  let embedding := finitePlaceRestrictedLocalizedCompletionAlgHom (E := E) v wL
  have hLocalization :=
    finitePlaceRestrictedLocalizedCompletionAlgHom_toAlgebraicLocalization (E := E) v wL
  exact decompositionGroupEquivAlgebraicLocalizationAut_restrict_of_commutes
    (K := K) (L := L) (E := E) vK hvK wE wL embedding hLocalization tauL

omit [IsAbelianGalois K L] in
/-- Restriction of global decomposition-group elements agrees with
restriction of the corresponding automorphisms of algebraic
localizations. -/
theorem finitePlaceDecompositionTransport_restrict_tower [IsGalois K L]
    {E : Type uE}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension (HeightOneSpectrum.adicAbv K v) L) :
    let wE := restrictFinitePlaceExtension (E := E) v wL
    (AlgEquiv.restrictNormalHom E).comp (finitePlaceLocalToGlobalMonoidHom v wL) =
      (finitePlaceLocalToGlobalMonoidHom v wE).comp
        (finitePlaceLocalRestrictionMonoidHom (E := E) v wL) := by
  apply MonoidHom.ext
  exact finitePlaceDecompositionTransport_restrict_tower_apply (E := E) v wL

/-- Local Artin maps on localized completions commute with restriction
through an abelian intermediate field. -/
theorem finitePlaceLocalArtinMonoidHom_restrict_tower
    {E : Type uE}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    (finitePlaceLocalRestrictionMonoidHom
        (K := K) (L := L) (E := E) v wL).comp
        (finitePlaceLocalArtinMonoidHom
          (K := K) (L := L) v wL) =
      finitePlaceLocalArtinMonoidHom
        (K := K) (L := E) v
        (restrictFinitePlaceExtension
          (K := K) (L := L) (E := E) v wL) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let wE :=
    restrictFinitePlaceExtension
      (K := K) (L := L) (E := E) v wL
  let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
  let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
  let : Algebra vK.Completion EL :=
    finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := E) v wE
  let : Algebra vK.Completion LL :=
    finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := L) v wL
  let localizationAlgHom :=
    finitePlaceRestrictedLocalizedCompletionAlgHom
      (K := K) (L := L) (E := E) v wL
  let hELL : Algebra EL LL :=
    localizationAlgHom.toRingHom.toAlgebra
  let : SMul EL LL := hELL.toSMul
  let : IsScalarTower vK.Completion EL LL :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (localizationAlgHom.commutes x).symm)
  let : FiniteDimensional vK.Completion EL :=
    finitePlaceLocalArtinFiniteDimensional (K := K) (L := E) v wE
  let : IsAbelianGalois vK.Completion EL :=
    finitePlaceLocalArtinIsAbelianGalois (K := K) (L := E) v wE
      (inferInstance : FiniteDimensional K E)
  let hGaloisEL : IsGalois vK.Completion EL :=
    (inferInstance :
      IsAbelianGalois vK.Completion EL).toIsGalois
  let : Normal vK.Completion EL :=
    hGaloisEL.to_normal
  let : FiniteDimensional vK.Completion LL :=
    finitePlaceLocalArtinFiniteDimensional (K := K) (L := L) v wL
  let : IsAbelianGalois vK.Completion LL :=
    finitePlaceLocalArtinIsAbelianGalois (K := K) (L := L) v wL
      (inferInstance : FiniteDimensional K L)
  let : ValuativeRel vK.Completion :=
    finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField vK.Completion :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let eK :
      vK.Completionˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  change
    (AlgEquiv.restrictNormalHom EL).comp
        ((LocalClassFieldTheory.abelianLocalArtinMonoidHom
          vK.Completion LL).comp eK.symm.toMonoidHom) =
      (LocalClassFieldTheory.abelianLocalArtinMonoidHom
        vK.Completion EL).comp eK.symm.toMonoidHom
  rw [← MonoidHom.comp_assoc]
  exact congrArg (fun f : vK.Completionˣ →* Gal(EL/vK.Completion) =>
      f.comp eK.symm.toMonoidHom)
    (LocalClassFieldTheory.abelianLocalArtinMonoidHom_restrict_tower vK.Completion EL LL)


/-- Finite-place Artin homomorphisms attached to specified place
extensions commute with restriction through an abelian tower. -/
theorem finitePlaceArtinMonoidHomOfExtension_restrict_tower
    {E : Type uE}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    (AlgEquiv.restrictNormalHom E).comp
        (finitePlaceArtinMonoidHomOfExtension
          (K := K) (L := L) v wL) =
      finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := E) v
        (restrictFinitePlaceExtension
          (K := K) (L := L) (E := E) v wL) := by
  let wE :=
    restrictFinitePlaceExtension
      (K := K) (L := L) (E := E) v wL
  calc
    (AlgEquiv.restrictNormalHom E).comp
        (finitePlaceArtinMonoidHomOfExtension
          (K := K) (L := L) v wL) =
      (AlgEquiv.restrictNormalHom E).comp
        ((finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := L) v wL).comp
          (finitePlaceLocalArtinMonoidHom
            (K := K) (L := L) v wL)) :=
      congrArg
        (fun f => (AlgEquiv.restrictNormalHom E).comp f)
        (finitePlaceArtinMonoidHomOfExtension_factor
          (K := K) (L := L) v wL)
    _ =
        ((AlgEquiv.restrictNormalHom E).comp
          (finitePlaceLocalToGlobalMonoidHom
            (K := K) (L := L) v wL)).comp
          (finitePlaceLocalArtinMonoidHom
            (K := K) (L := L) v wL) := by
      rfl
    _ =
        ((finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := E) v wE).comp
          (finitePlaceLocalRestrictionMonoidHom
            (K := K) (L := L) (E := E) v wL)).comp
          (finitePlaceLocalArtinMonoidHom
            (K := K) (L := L) v wL) :=
      congrArg
        (fun f => f.comp
          (finitePlaceLocalArtinMonoidHom
            (K := K) (L := L) v wL))
        (finitePlaceDecompositionTransport_restrict_tower
          (K := K) (L := L) (E := E) v wL)
    _ =
        (finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := E) v wE).comp
          ((finitePlaceLocalRestrictionMonoidHom
            (K := K) (L := L) (E := E) v wL).comp
            (finitePlaceLocalArtinMonoidHom
              (K := K) (L := L) v wL)) := by
      rfl
    _ =
        (finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := E) v wE).comp
          (finitePlaceLocalArtinMonoidHom
            (K := K) (L := E) v wE) :=
      congrArg
        (fun f => (finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := E) v wE).comp f)
        (finitePlaceLocalArtinMonoidHom_restrict_tower
          (K := K) (L := L) (E := E) v wL)
    _ =
        finitePlaceArtinMonoidHomOfExtension
          (K := K) (L := E) v wE :=
      (finitePlaceArtinMonoidHomOfExtension_factor
        (K := K) (L := E) v wE).symm

/-- Finite local factors commute with restriction in an abelian
number-field tower. -/
theorem chosenFinitePlaceArtinMonoidHom_restrict_tower
    {E : Type uE}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K)) :
    (AlgEquiv.restrictNormalHom E).comp
        (chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := E) v := by
  let wL :=
    chosenFinitePlaceExtension
      (L := L) v
  let wE :=
    restrictFinitePlaceExtension
      (K := K) (L := L) (E := E) v wL
  calc
    (AlgEquiv.restrictNormalHom E).comp
        (chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := E) v wE :=
      finitePlaceArtinMonoidHomOfExtension_restrict_tower
        (K := K) (L := L) (E := E) v wL
    _ = chosenFinitePlaceArtinMonoidHom
        (K := K) (L := E) v :=
      finitePlaceArtinMonoidHomOfExtension_eq
        (K := K) (L := E) v wE
        (chosenFinitePlaceExtension
          (L := E) v)

end Reciprocity
end GlobalClassFieldTheory
