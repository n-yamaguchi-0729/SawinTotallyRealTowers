/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.SeparableClosureEmbedding
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.IntrinsicAbsoluteData
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.NormResidue

/-!
# Restriction naturality in a finite Galois tower

The fixed-separable-closure form of finite local reciprocity naturality is
transported here to an arbitrary tower `K ⊂ E ⊂ L`.  The two extensions are
realized compatibly in the chosen separable closure by first embedding `L`
and then restricting that embedding to `E`.  Abstract norm--residue
naturality then becomes the actual restriction homomorphism
`Gal(L/K) → Gal(E/K)`.
-/



@[expose] public section

noncomputable section

namespace LocalClassFieldTheory

universe u₁ u₂ u₃

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation LocalClassFieldTheory
open scoped IsMulCommutative

/-- Restrict the chosen top-field embedding to the intermediate field. -/
def towerLowerEmbedding
    (K : Type u₁) (E : Type u₂) (L : Type u₃)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    (iL : L →ₐ[K] SeparableClosure K) :
    E →ₐ[K] SeparableClosure K :=
  iL.comp (IsScalarTower.toAlgHom K E L)

private theorem towerEmbeddedFieldRange_le
    (K : Type u₁) (E : Type u₂) (L : Type u₃)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    (iL : L →ₐ[K] SeparableClosure K) :
    AlgHom.fieldRange (towerLowerEmbedding K E L iL) ≤
      AlgHom.fieldRange iL := by
  intro x hx
  rcases hx with ⟨y, rfl⟩
  exact ⟨algebraMap E L y, rfl⟩

private theorem towerEmbeddedAbstractExtension_field_le
    (K : Type u₁) (E : Type u₂) (L : Type u₃)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsGalois K E] [IsGalois K L]
    (iL : L →ₐ[K] SeparableClosure K) :
    (finiteGaloisAbstractExtensionOfEmbedding K L iL).field.toSubgroup ≤
      (finiteGaloisAbstractExtensionOfEmbedding K E
        (towerLowerEmbedding K E L iL)).field.toSubgroup := by
  change
    (closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange iL)).toSubgroup ≤
    (closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange (towerLowerEmbedding K E L iL))).toSubgroup
  change
    (AlgHom.fieldRange iL).fixingSubgroup ≤
      (AlgHom.fieldRange (towerLowerEmbedding K E L iL)).fixingSubgroup
  exact
    (AlgHom.fieldRange (towerLowerEmbedding K E L iL)).fixingSubgroup_le
      (towerEmbeddedFieldRange_le K E L iL)

private theorem towerRestrict_abstractQuotient_mk
    (K : Type u₁) (E : Type u₂) (L : Type u₃)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsGalois K E] [IsGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (sigma : (intrinsicAbstractBase K).toSubgroup) :
    AlgEquiv.restrictNormalHom E
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L iL (QuotientGroup.mk sigma)) =
      finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
        K E (towerLowerEmbedding K E L iL)
        (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma)) := by
  let iE := towerLowerEmbedding K E L iL
  apply AlgEquiv.ext
  intro x
  apply iE.injective
  calc
    iE ((AlgEquiv.restrictNormalHom E
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L iL (QuotientGroup.mk sigma))) x) =
        iL ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L iL (QuotientGroup.mk sigma)) (algebraMap E L x)) := by
      change
        iL (algebraMap E L
          ((AlgEquiv.restrictNormalHom E
            (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
              K L iL (QuotientGroup.mk sigma))) x)) =
          iL ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
            K L iL (QuotientGroup.mk sigma)) (algebraMap E L x))
      exact congrArg iL
        (AlgEquiv.restrictNormal_commutes
          (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
            K L iL (QuotientGroup.mk sigma)) E x)
    _ = sigma.val (iL (algebraMap E L x)) := by
      exact
        finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
          K L iL sigma (algebraMap E L x)
    _ = sigma.val (iE x) := rfl
    _ = iE
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K E iE
          (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma))) x) := by
      exact
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
          K E iE (Subgroup.inclusion le_rfl sigma) x).symm

private theorem towerRestrict_abstractAbelianization
    (K : Type u₁) (E : Type u₂) (L : Type u₃)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsGalois K E] [IsGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (z : Group.Abelianization
      (finiteGaloisAbstractExtensionOfEmbedding K L iL).extensionQuotient) :
    Group.Abelianization.map (AlgEquiv.restrictNormalHom E)
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L iL).abelianizationCongr z) =
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
        K E (towerLowerEmbedding K E L iL)).abelianizationCongr
        (normResidueNaturalityAbelianizedRestriction
          (intrinsicAbstractBase K) (intrinsicAbstractBase K)
          (finiteGaloisAbstractExtensionOfEmbedding
            K E (towerLowerEmbedding K E L iL)).field
          (finiteGaloisAbstractExtensionOfEmbedding K L iL).field
          (finiteGaloisAbstractExtensionOfEmbedding
            K E (towerLowerEmbedding K E L iL)).below
          (finiteGaloisAbstractExtensionOfEmbedding K L iL).below
          le_rfl (towerEmbeddedAbstractExtension_field_le K E L iL) z) := by
  let B := intrinsicAbstractBase K
  let EE := finiteGaloisAbstractExtensionOfEmbedding K E (towerLowerEmbedding K E L iL)
  let EL := finiteGaloisAbstractExtensionOfEmbedding K L iL
  let qE := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
    K E (towerLowerEmbedding K E L iL)
  let qL := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L iL
  let : (extensionSubgroup B EE.field EE.below).Normal := EE.normal
  let : (extensionSubgroup B EL.field EL.below).Normal := EL.normal
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨sigma, rfl⟩ := QuotientGroup.mk_surjective q
  change Group.Abelianization.map (AlgEquiv.restrictNormalHom E)
      (qL.abelianizationCongr (Group.Abelianization.of (QuotientGroup.mk sigma))) =
    qE.abelianizationCongr
      (normResidueNaturalityAbelianizedRestriction
        B B EE.field EL.field EE.below EL.below le_rfl
        (towerEmbeddedAbstractExtension_field_le K E L iL)
        (Group.Abelianization.of (QuotientGroup.mk sigma)))
  rw [Group.abelianizationCongr_of, Group.Abelianization.map_of,
    normResidueNaturalityAbelianizedRestriction_of_mk]
  exact (congrArg Group.Abelianization.of
    (towerRestrict_abstractQuotient_mk K E L iL sigma)).trans
      (Group.abelianizationCongr_of qE _).symm

/-- Norm–residue symbols commute with abelianized restriction in a finite
Galois tower with compatible embeddings. -/
theorem concreteNormResidueSymbol_restrict_tower
    (K : Type u₁) (E : Type u₂) (L : Type u₃)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsGalois K E] [IsGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (intrinsicAbsoluteGalois K))
    (v : ValuationData D (intrinsicAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (intrinsicAbsoluteUnits K))
    (a : Kˣ) :
    Group.Abelianization.map (AlgEquiv.restrictNormalHom E)
        (concreteNormResidueSymbolOfEmbedding K L iL D v hcf a) =
      concreteNormResidueSymbolOfEmbedding K E (towerLowerEmbedding K E L iL) D v hcf a := by
  let B := intrinsicAbstractBase K
  let BF := intrinsicFiniteAbstractBase K
  let EE :=
    finiteGaloisAbstractExtensionOfEmbedding K E
      (towerLowerEmbedding K E L iL)
  let EL := finiteGaloisAbstractExtensionOfEmbedding K L iL
  let qE :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
      K E (towerLowerEmbedding K E L iL)
  let qL :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L iL
  let xE :=
    embeddedBaseNormClass K E
      (towerLowerEmbedding K E L iL) a
  let xL := embeddedBaseNormClass K L iL a
  have hLE : EL.field.toSubgroup ≤ EE.field.toSubgroup :=
    towerEmbeddedAbstractExtension_field_le K E L iL
  let hEENormal : (extensionSubgroup B EE.field EE.below).Normal :=
    EE.normal
  let hELNormal : (extensionSubgroup B EL.field EL.below).Normal :=
    EL.normal
  let hEEFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below) :=
    EE.finite
  let hELFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EL.field EL.below) :=
    EL.finite
  let hBBFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B B le_rfl) := by
    have htop : extensionSubgroup B B le_rfl = ⊤ := by
      ext sigma
      constructor
      · intro _
        trivial
      · intro _
        exact sigma.property
    rw [htop]
    infer_instance
  let T : FiniteAbstractFieldExtension (intrinsicAbsoluteGalois K) := {
    field := BF
    base := BF
    below := le_rfl
    finiteQuotient := hBBFinite }
  let : (extensionSubgroup T.base.field EE.field EE.below).Normal := by
    change (extensionSubgroup B EE.field EE.below).Normal
    exact hEENormal
  let : (extensionSubgroup T.field.field EL.field EL.below).Normal := by
    change (extensionSubgroup B EL.field EL.below).Normal
    exact hELNormal
  let : Finite
      (T.base.field.toSubgroup ⧸
        extensionSubgroup T.base.field EE.field EE.below) := by
    change Finite (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below)
    exact hEEFinite
  let : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field EL.field EL.below) := by
    change Finite (B.toSubgroup ⧸ extensionSubgroup B EL.field EL.below)
    exact hELFinite
  have hnorm : finiteReciprocityNaturalityNormMap (intrinsicAbsoluteUnits K)
        B B EE.field EL.field EE.below EL.below le_rfl hLE xL = xE := by
    dsimp only [xL, xE, embeddedBaseNormClass]
    rw [finiteReciprocityNaturalityNormMap_finiteNormClass,
      relativeNorm_self]
  have hraw := D.normResidueNaturality_norm_restriction
    (intrinsicAbsoluteUnits K) v hcf
    T EE.field EL.field EE.below EL.below hLE
  have hrawa := DFunLike.congr_fun hraw xL
  change _ =
    D.normResidueSymbol (intrinsicAbsoluteUnits K) v hcf BF EE
      (finiteReciprocityNaturalityNormMap (intrinsicAbsoluteUnits K)
        B B EE.field EL.field EE.below EL.below le_rfl hLE xL) at hrawa
  rw [hnorm] at hrawa
  let zL :=
    D.normResidueSymbol (intrinsicAbsoluteUnits K) v hcf BF EL xL
  let zE :=
    D.normResidueSymbol (intrinsicAbsoluteUnits K) v hcf BF EE xE
  have hz : normResidueNaturalityAbelianizedRestriction
        B B EE.field EL.field EE.below EL.below le_rfl hLE
        (Additive.toMul zL) = Additive.toMul zE := by
    exact congrArg Additive.toMul hrawa
  rw [concreteNormResidueSymbolOfEmbedding_eq_abstract
      K L iL D v hcf a,
    concreteNormResidueSymbolOfEmbedding_eq_abstract
      K E (towerLowerEmbedding K E L iL) D v hcf a]
  change Group.Abelianization.map (AlgEquiv.restrictNormalHom E)
      (qL.abelianizationCongr (Additive.toMul zL)) =
    qE.abelianizationCongr (Additive.toMul zE)
  exact (towerRestrict_abstractAbelianization K E L iL (Additive.toMul zL)).trans
    (congrArg qE.abelianizationCongr hz)

/-- The actual finite local symbol commutes with abelianized restriction. -/
theorem localArtinMonoidHom_restrict_tower
    (K : Type u₁) (E : Type u₂) (L : Type u₃)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsGalois K E] [IsGalois K L]
    (a : Kˣ) :
    Group.Abelianization.map (AlgEquiv.restrictNormalHom E) (localArtinMonoidHom K L a) =
      localArtinMonoidHom K E a := by
  let iL := AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L
  rw [localArtinMonoidHom_eq_of_embedding K L iL,
    localArtinMonoidHom_eq_of_embedding K E (towerLowerEmbedding K E L iL)]
  exact concreteNormResidueSymbol_restrict_tower K E L iL
    (localResidueDatum K) (localHenselianValuation K)
    (separableClosureUnits_isClassFormation K) a

/-- In an abelian tower, the same restriction is an equality of actual
automorphisms. -/
theorem concreteNormResidueAutomorphism_restrict_tower
    (K : Type u₁) (E : Type u₂) (L : Type u₃)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (intrinsicAbsoluteGalois K))
    (v : ValuationData D (intrinsicAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (intrinsicAbsoluteUnits K))
    (a : Kˣ) :
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (concreteNormResidueSymbolOfEmbedding K L iL D v hcf a)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (concreteNormResidueSymbolOfEmbedding K E (towerLowerEmbedding K E L iL) D v hcf a) := by
  let z := concreteNormResidueSymbolOfEmbedding K L iL D v hcf a
  let s := (Group.Abelianization.equivOfComm (H := Gal(L / K))).symm z
  let e := Group.Abelianization.equivOfComm (H := Gal(E / K))
  let y := concreteNormResidueSymbolOfEmbedding K E (towerLowerEmbedding K E L iL) D v hcf a
  have hs : Group.Abelianization.of s = z :=
    (Group.Abelianization.equivOfComm (H := Gal(L / K))).apply_symm_apply z
  apply e.injective
  change Group.Abelianization.of (AlgEquiv.restrictNormalHom E s) = e (e.symm y)
  exact (Group.Abelianization.map_of (AlgEquiv.restrictNormalHom E) s).symm.trans
    ((congrArg (Group.Abelianization.map (AlgEquiv.restrictNormalHom E)) hs).trans
      ((concreteNormResidueSymbol_restrict_tower K E L iL D v hcf a).trans
        (e.apply_symm_apply y).symm))

/-- Pointwise restriction naturality for the canonical local Artin
automorphism in an arbitrary finite abelian tower. -/
theorem localArtinAutomorphism_restrict_tower
    (K : Type u₁) (E : Type u₂) (L : Type u₃)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (a : Kˣ) :
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (localArtinMonoidHom K L a)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (localArtinMonoidHom K E a) := by
  let iL := AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L
  rw [localArtinMonoidHom_eq_of_embedding K L iL,
    localArtinMonoidHom_eq_of_embedding K E
      (towerLowerEmbedding K E L iL)]
  exact
    concreteNormResidueAutomorphism_restrict_tower
      K E L iL
        (localResidueDatum K)
        (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K) a

/-- The actual finite abelian local Artin maps commute with the genuine
restriction homomorphism in every finite abelian tower `K ⊂ E ⊂ L`. -/
theorem abelianLocalArtinMonoidHom_restrict_tower
    (K : Type u₁) (E : Type u₂) (L : Type u₃)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L] :
    (AlgEquiv.restrictNormalHom E).comp
        (abelianLocalArtinMonoidHom K L) =
      abelianLocalArtinMonoidHom K E := by
  apply MonoidHom.ext
  intro a
  exact localArtinAutomorphism_restrict_tower K E L a

/-- When `L` is regarded as an `M`-algebra through the inverse of a
`K`-algebra equivalence, restriction from `L` to `M` is conjugation by that
equivalence. -/
theorem restrictNormalHom_eq_autCongr
    (K : Type u₁) (L : Type u₂) (M : Type u₃)
    [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    [Normal K M]
    (e : L ≃ₐ[K] M) :
    let : Algebra M L := e.symm.toRingHom.toAlgebra
    let : IsScalarTower K M L :=
      IsScalarTower.of_algebraMap_eq' (by
        apply RingHom.ext
        intro x
        exact (e.symm.commutes x).symm)
    (AlgEquiv.restrictNormalHom M :
        Gal(L / K) →* Gal(M / K)) =
      (AlgEquiv.autCongr e).toMonoidHom := by
  intro sharedOwner1 sharedOwner2
  apply MonoidHom.ext
  intro sigma
  apply AlgEquiv.ext
  intro x
  apply e.symm.injective
  calc
    e.symm ((AlgEquiv.restrictNormalHom M sigma) x) =
        sigma (e.symm x) := by
      exact AlgEquiv.restrictNormal_commutes sigma M x
    _ = e.symm ((AlgEquiv.autCongr e sigma) x) := by
      simp only [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

/-- The finite Artin map is transported by the actual conjugation of
automorphisms for any (K)-algebra equivalence of finite Galois extensions. -/
theorem localArtinMonoidHom_autCongr
    (K : Type u₁) (L : Type u₂) (M : Type u₃)
    [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [FiniteDimensional K M] [IsGalois K L] [IsGalois K M]
    (e : L ≃ₐ[K] M) (a : Kˣ) :
    (AlgEquiv.autCongr e).abelianizationCongr (localArtinMonoidHom K L a) =
      localArtinMonoidHom K M a := by
  let : Algebra M L := e.symm.toRingHom.toAlgebra
  let : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro x
    exact (e.symm.commutes x).symm)
  have h (z : Group.Abelianization Gal(L/K)) :
      (AlgEquiv.autCongr e).abelianizationCongr z =
        Group.Abelianization.map (AlgEquiv.restrictNormalHom M) z := by
    rw [restrictNormalHom_eq_autCongr K L M e]
    refine QuotientGroup.induction_on z fun σ => ?_
    exact (Group.abelianizationCongr_of (AlgEquiv.autCongr e) σ).trans
      (Group.Abelianization.map_of (AlgEquiv.autCongr e).toMonoidHom σ).symm
  rw [h]
  exact localArtinMonoidHom_restrict_tower K M L a

/-- Finite local Artin maps are natural under a `K`-algebra equivalence of
finite abelian extensions.  The Galois groups are identified by conjugating
automorphisms with that equivalence. -/
theorem abelianLocalArtinMonoidHom_autCongr
    (K : Type u₁) (L : Type u₂) (M : Type u₃)
    [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsAbelianGalois K L] [IsAbelianGalois K M]
    (e : L ≃ₐ[K] M) :
    (AlgEquiv.autCongr e).toMonoidHom.comp
        (abelianLocalArtinMonoidHom K L) =
      abelianLocalArtinMonoidHom K M := by
  let : Algebra M L := e.symm.toRingHom.toAlgebra
  let : IsScalarTower K M L :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (e.symm.commutes x).symm)
  rw [← restrictNormalHom_eq_autCongr K L M e]
  exact abelianLocalArtinMonoidHom_restrict_tower K M L

end LocalClassFieldTheory

namespace ClassFieldTheory

universe u₁ u₂ u₃

/-- Restriction of the canonical Artin map at the upper level is exactly the
canonical Artin map at the lower level of a finite abelian tower. -/
theorem finiteAbelianLocalArtinMap_restrict_tower
    (K : Type u₁) (E : Type u₂) (L : Type u₃)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (AlgEquiv.restrictNormalHom E).comp
        (LocalClassFieldTheory.abelianLocalArtinMap K L).toMonoidHom =
      (LocalClassFieldTheory.abelianLocalArtinMap K E).toMonoidHom := by
  rw [LocalClassFieldTheory.abelianLocalArtinMap_toMonoidHom K L,
    LocalClassFieldTheory.abelianLocalArtinMap_toMonoidHom K E]
  exact LocalClassFieldTheory.abelianLocalArtinMonoidHom_restrict_tower K E L

end ClassFieldTheory
