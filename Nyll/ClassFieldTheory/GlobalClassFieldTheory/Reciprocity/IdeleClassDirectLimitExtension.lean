/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitAbstractFixedField
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimit
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitFiniteEmbedding
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.NormComparison
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.Tower
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.Herbrand
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.ClassGroup
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.AbstractFixedFieldNorm
public import Nyll.ClassFieldTheory.Algebra.FiniteAbstractFixedField
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.GaloisExtensionQuotient
public import Nyll.GaloisCohomology.Kummer.Abstract.KummerDelta
public import Nyll.ValuedFieldTheory.Ramification.GaloisValuation.ClosedFixingSubgroup

/-!
# Finite extensions in the rational idele-class representation

The fixed representation of a finite abstract extension is compared with
the relative idele class group of its two actual fixed fields.
-/



@[expose] public section

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open LocalClassFieldTheory
open CyclicCohomology

attribute [local instance]
  rationalAbstractFixedFieldFiniteDimensional ideleClassDirectLimitSMul

/-- The tower idele class quotient carries its canonical commutative group structure. -/
noncomputable local instance
    rationalAbstractTowerClassGroupCommGroup
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra ℚ F] [Algebra F E] [Algebra ℚ E]
    [IsScalarTower ℚ F E]
    [FiniteDimensional ℚ F] [FiniteDimensional F E] :
    CommGroup (TowerRelativeIdeleGroup.ClassGroup ℚ F E) := by
  letI : CommGroup (TowerRelativeIdeleGroup ℚ F E) :=
    inferInstance
  exact
    QuotientGroup.Quotient.commGroup
      (TowerRelativeIdeleGroup.principalSubgroup ℚ F E)

private noncomputable instance
    rationalAbstractRelativeClassGroupCommGroup
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] :
    CommGroup (RelativeIdeleGroup.ClassGroup F E) := by
  letI : CommGroup (RelativeIdeleGroup F E) :=
    inferInstance
  exact
    QuotientGroup.Quotient.commGroup
      (RelativeIdeleGroup.principalSubgroup F E)

private noncomputable instance
    rationalAbstractRelativeClassGroupMul
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] :
    Mul (RelativeIdeleGroup.ClassGroup F E) :=
  (rationalAbstractRelativeClassGroupCommGroup F E).toMul

private noncomputable instance
    rationalAbstractRelativeClassGroupMulOneClass
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] :
    MulOneClass (RelativeIdeleGroup.ClassGroup F E) :=
  (rationalAbstractRelativeClassGroupCommGroup F E).toMulOneClass

/-- The coefficient representation attached to a finite abstract
extension is the existing relative idele class group of its two actual
fixed fields. The ordinary class of the upper field is transported directly
to that endpoint through the same relative-to-ordinary equivalence. -/
noncomputable def rationalAbstractExtensionIdeleClassEquiv
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K
    let E :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK
    let := hnormal
    let : FiniteDimensional ℚ F :=
      LocalClassFieldTheory.abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    let : FiniteDimensional F E :=
      LocalClassFieldTheory.abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
    let : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    let : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    let : NumberField F := NumberField.of_module_finite ℚ F
    let : NumberField E := NumberField.of_module_finite ℚ E
    (extensionFixedRepresentation (ideleClassRepresentation ℚ)
      K L hLK hnormal).V ≃+
      Additive (RelativeIdeleGroup.ClassGroup F E) := by
  intro F E sharedOwner3 sharedOwner4 sharedOwner5 sharedOwner6 sharedOwner7 sharedOwner8
    sharedOwner9
  let eFixed :
      Additive (IdeleClassGroup E) ≃+
        KummerTheory.ambientFixedAddSubgroup
          (ideleClassRepresentation ℚ) L :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional K L hLK
  exact
    ((extensionFixedRepresentationEquiv
      (ideleClassRepresentation ℚ) K L hLK hnormal).trans
        eFixed.symm).trans
      (MulEquiv.toAdditive
        (_root_.relativeIdeleClassBaseChangeMulEquiv (K := F) (L := E))).symm

/-- In the direct-limit fixed-part comparison, one absolute left-coset
action is the idele-class embedding selected by the corresponding
embedding into the canonical normal closure. -/
theorem rationalIdeleClassEquivFixed_relativeCosetAction_coe
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (c : RelativeIdeleGroup.ClassGroup ℚ K)
    (q :
      (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ))).toSubgroup ⧸
        extensionSubgroup
          (RamificationTheory.closedFixingSubgroup
            ℚ (SeparableClosure ℚ)
            (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
          (RamificationTheory.closedFixingSubgroup
            ℚ (SeparableClosure ℚ) K)
          (LocalClassFieldTheory.fixingSubgroupLeBase
            ℚ (SeparableClosure ℚ) K)) :
    (relativeCosetAction (ideleClassRepresentation ℚ)
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)
        (rationalIdeleClassEquivFixed K
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c))) q :
      (ideleClassRepresentation ℚ).V) =
    Additive.ofMul
      (rationalRelativeIdeleClassToDirectLimit
        (finiteIdeleClassNormalClosure ℚ K)
        (RelativeIdeleGroup.classEmbedding
          (rationalBaseFixingCosetEquivNormalClosure K q) c)) := by
  let hKN :
      K ≤ (finiteIdeleClassNormalClosure ℚ K :
        IntermediateField ℚ (SeparableClosure ℚ)) :=
    IntermediateField.le_normalClosure K
  refine Quotient.inductionOn q ?_
  intro σ
  have hembedding :
      rationalBaseFixingCosetEquivNormalClosure K
          (QuotientGroup.mk σ) =
        (AlgEquiv.restrictNormalHom
            (finiteIdeleClassNormalClosure ℚ K) σ.val).toAlgHom.comp
          (IntermediateField.inclusion
            hKN) := by
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    change
      σ.val (x : SeparableClosure ℚ) =
        (((AlgEquiv.restrictNormalHom
          (finiteIdeleClassNormalClosure ℚ K) σ.val)
            (IntermediateField.inclusion
              hKN x) :
            finiteIdeleClassNormalClosure ℚ K) :
          SeparableClosure ℚ)
    exact
      (AlgEquiv.restrictNormal_commutes σ.val
        (finiteIdeleClassNormalClosure ℚ K)
        (IntermediateField.inclusion
          hKN x)).symm
  rw [hembedding]
  change
    Additive.ofMul
        (σ.val •
          rationalIntermediateIdeleClassToDirectLimit K
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c)) =
      Additive.ofMul
        (rationalRelativeIdeleClassToDirectLimit
          (finiteIdeleClassNormalClosure ℚ K)
          (RelativeIdeleGroup.classEmbedding
            ((AlgEquiv.restrictNormalHom
                (finiteIdeleClassNormalClosure ℚ K) σ.val).toAlgHom.comp
              (IntermediateField.inclusion
                hKN)) c))
  let M := finiteIdeleClassNormalClosure ℚ K
  let i : K →ₐ[ℚ] M := IntermediateField.inclusion hKN
  let cM : RelativeIdeleGroup.ClassGroup ℚ M := RelativeIdeleGroup.classEmbedding i c
  let α := (AlgEquiv.restrictNormalHom M σ.val).toAlgHom
  let a : (ideleClassDirectLimit ℚ) → (ideleClassDirectLimit ℚ) :=
    (ideleClassDirectLimitSMul ℚ).smul σ.val
  have h₀ := rationalIntermediateIdeleClassToDirectLimit_baseChange K c
  have h₁ : a (rationalRelativeIdeleClassToDirectLimit M cM) =
      rationalRelativeIdeleClassToDirectLimit M (σ.val • cM) :=
    rationalRelativeIdeleClassToDirectLimit_smul M σ.val cM
  have h₂ : σ.val • cM = RelativeIdeleGroup.classEmbedding (α.comp i) c :=
    rationalRelativeIdeleClassEmbedding_smul_eq_classEmbedding hKN σ.val c
  apply congrArg Additive.ofMul
  exact (congrArg a h₀).trans
    (h₁.trans (congrArg (rationalRelativeIdeleClassToDirectLimit M) h₂))

/-- The abstract class-formation norm in the rational idele-class
direct limit is the ordinary relative idele-class norm, embedded at the
canonical normal closure. -/
theorem rationalIdeleClassEquivFixed_relativeNorm_coe
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (c : RelativeIdeleGroup.ClassGroup ℚ K) :
    (relativeNorm (ideleClassRepresentation ℚ)
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)
        (rationalIdeleClassEquivFixed K
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c))) :
      KummerTheory.ambientFixedAddSubgroup
        (ideleClassRepresentation ℚ)
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))).val =
      Additive.ofMul
        (rationalRelativeIdeleClassToDirectLimit
          (finiteIdeleClassNormalClosure ℚ K)
          (RelativeIdeleGroup.classInclusion
            ℚ (finiteIdeleClassNormalClosure ℚ K)
            (RelativeIdeleGroup.classNorm ℚ K c))) := by
  classical
  let : Algebra K (finiteIdeleClassNormalClosure ℚ K) :=
    (IntermediateField.inclusion
      (IntermediateField.le_normalClosure K)).toRingHom.toAlgebra
  let : IsScalarTower ℚ K (finiteIdeleClassNormalClosure ℚ K) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let Q :=
    (RamificationTheory.closedFixingSubgroup
        ℚ (SeparableClosure ℚ)
        (⊥ : IntermediateField ℚ (SeparableClosure ℚ))).toSubgroup ⧸
      extensionSubgroup
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)
  let := Fintype.ofFinite Q
  let term : Q → Additive (ideleClassDirectLimit ℚ) :=
    fun q =>
      (relativeCosetAction (ideleClassRepresentation ℚ)
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)
        (rationalIdeleClassEquivFixed K
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c))) q :
        Additive (ideleClassDirectLimit ℚ))
  have hterm (q : Q) :
      Additive.toMul (term q) =
        rationalRelativeIdeleClassToDirectLimit
          (finiteIdeleClassNormalClosure ℚ K)
          (RelativeIdeleGroup.classEmbedding
            (rationalBaseFixingCosetEquivNormalClosure K q) c) := by
    have h :=
      congrArg Additive.toMul
        (rationalIdeleClassEquivFixed_relativeCosetAction_coe
          K c q)
    exact h.trans (toMul_ofMul _)
  apply Additive.toMul.injective
  change
    Additive.toMul (∑ q : Q, term q) =
      rationalRelativeIdeleClassToDirectLimit
        (finiteIdeleClassNormalClosure ℚ K)
        (RelativeIdeleGroup.classInclusion
          ℚ (finiteIdeleClassNormalClosure ℚ K)
          (RelativeIdeleGroup.classNorm ℚ K c))
  rw [toMul_sum]
  calc
    ∏ q : Q,
        Additive.toMul (term q) =
        ∏ q : Q,
          rationalRelativeIdeleClassToDirectLimit
            (finiteIdeleClassNormalClosure ℚ K)
            (RelativeIdeleGroup.classEmbedding
              (rationalBaseFixingCosetEquivNormalClosure K q) c) := by
      apply Finset.prod_congr rfl
      intro q _
      exact hterm q
    _ =
        rationalRelativeIdeleClassToDirectLimit
          (finiteIdeleClassNormalClosure ℚ K)
          (∏ q : Q,
            RelativeIdeleGroup.classEmbedding
              (rationalBaseFixingCosetEquivNormalClosure K q) c) := by
      let g :=
        rationalRelativeIdeleClassToDirectLimit
          (finiteIdeleClassNormalClosure ℚ K)
      let f := fun q : Q =>
        RelativeIdeleGroup.classEmbedding
          (rationalBaseFixingCosetEquivNormalClosure K q) c
      have hmap (s : Finset Q) :
          g (s.prod f) =
            s.prod (fun q => g (f q)) := by
        induction s using Finset.induction_on with
        | empty =>
            exact g.map_one
        | @insert q s hqs ih =>
            rw [Finset.prod_insert hqs, Finset.prod_insert hqs,
              g.map_mul, ih]
      change
        (∏ q : Q, g (f q)) =
          g (∏ q : Q, f q)
      exact (hmap Finset.univ).symm
    _ =
        rationalRelativeIdeleClassToDirectLimit
          (finiteIdeleClassNormalClosure ℚ K)
          (∏ f : K →ₐ[ℚ] finiteIdeleClassNormalClosure ℚ K,
            RelativeIdeleGroup.classEmbedding f c) := by
      apply congrArg
        (rationalRelativeIdeleClassToDirectLimit
          (finiteIdeleClassNormalClosure ℚ K))
      exact
        Fintype.prod_equiv
          (rationalBaseFixingCosetEquivNormalClosure K)
          (fun q : Q =>
            RelativeIdeleGroup.classEmbedding
              (rationalBaseFixingCosetEquivNormalClosure K q) c)
          (fun f : K →ₐ[ℚ] finiteIdeleClassNormalClosure ℚ K =>
            RelativeIdeleGroup.classEmbedding f c)
          (fun _ => rfl)
    _ =
        rationalRelativeIdeleClassToDirectLimit
          (finiteIdeleClassNormalClosure ℚ K)
          (RelativeIdeleGroup.classInclusion
            ℚ (finiteIdeleClassNormalClosure ℚ K)
            (RelativeIdeleGroup.classNorm ℚ K c)) := by
      apply congrArg
        (rationalRelativeIdeleClassToDirectLimit
          (finiteIdeleClassNormalClosure ℚ K))
      have hnorm :
          RelativeIdeleGroup.classNorm ℚ K c =
            RelativeIdeleGroup.classNorm ℚ K c := by
        refine QuotientGroup.induction_on c ?_
        intro a
        rfl
      calc
        (∏ f : K →ₐ[ℚ] finiteIdeleClassNormalClosure ℚ K,
            RelativeIdeleGroup.classEmbedding f c) =
            RelativeIdeleGroup.classInclusion
              ℚ (finiteIdeleClassNormalClosure ℚ K)
              (RelativeIdeleGroup.classNorm ℚ K c) :=
          (RelativeIdeleGroup.classInclusion_ideleClassNorm_eq_prod_embeddings
            c).symm
        _ =
            RelativeIdeleGroup.classInclusion
              ℚ (finiteIdeleClassNormalClosure ℚ K)
              (RelativeIdeleGroup.classNorm ℚ K c) := by
          rw [hnorm]

/-- For a finite abstract rational field, the abstract norm to the base
has the ordinary relative idele-class norm as its underlying direct-limit
class.  The two closed-subgroup indices are transported through their
actual fixed fields; no new norm is introduced. -/
theorem
    rationalAbstractFixedFieldIdeleClassEquivFixed_normToBase_coe
    (H : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H (le_baseField H))]
    (c : RelativeIdeleGroup.ClassGroup ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H)) :
    (normToBase (ideleClassRepresentation ℚ) H
        (rationalAbstractFixedFieldIdeleClassEquivFixed H
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ)
              (L := LocalClassFieldTheory.abstractFixedField
                ℚ (SeparableClosure ℚ) H) c))) :
      KummerTheory.ambientFixedAddSubgroup
        (ideleClassRepresentation ℚ)
        (baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))).val =
      Additive.ofMul
        (rationalRelativeIdeleClassToDirectLimit
          (finiteIdeleClassNormalClosure ℚ
            (LocalClassFieldTheory.abstractFixedField
              ℚ (SeparableClosure ℚ) H))
          (RelativeIdeleGroup.classInclusion
            ℚ
            (finiteIdeleClassNormalClosure ℚ
              (LocalClassFieldTheory.abstractFixedField
                ℚ (SeparableClosure ℚ) H))
            (RelativeIdeleGroup.classNorm ℚ
              (LocalClassFieldTheory.abstractFixedField
                ℚ (SeparableClosure ℚ) H) c))) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H
  let : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H hfinite
  let x :
      KummerTheory.ambientFixedAddSubgroup
        (ideleClassRepresentation ℚ)
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) F) :=
    rationalIdeleClassEquivFixed F
      (Additive.ofMul
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) c))
  let x' :
      KummerTheory.ambientFixedAddSubgroup
        (ideleClassRepresentation ℚ) H :=
    rationalAbstractFixedFieldIdeleClassEquivFixed H
      (Additive.ofMul
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) c))
  have hx : x.val = x'.val := by
    simpa only [x, x', F] using
      (rationalAbstractFixedFieldIdeleClassEquivFixed_coe H
        (Additive.ofMul
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := F) c))).symm
  have htransport :=
    LocalClassFieldTheory.relativeNorm_coe_eq_of_closedSubgroup_eq
      (ideleClassRepresentation ℚ)
      (RamificationTheory.closedFixingSubgroup
        ℚ (SeparableClosure ℚ)
        (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
      (baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
      (RamificationTheory.closedFixingSubgroup
        ℚ (SeparableClosure ℚ) F)
      H
      (LocalClassFieldTheory.fixingSubgroupLeBase
        ℚ (SeparableClosure ℚ) F)
      (le_baseField H)
      (LocalClassFieldTheory.closedFixingSubgroup_bot_eq_baseField
        ℚ (SeparableClosure ℚ))
      (LocalClassFieldTheory.closedFixingSubgroup_abstractFixedField_eq
        ℚ (SeparableClosure ℚ) H)
      x x' hx
  exact htransport.symm.trans
    (rationalIdeleClassEquivFixed_relativeNorm_coe F c)

section AbstractFixedFieldOrdinaryNorm

variable
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))

local instance rationalFiniteAbstractField_quotient_finite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H.field (le_baseField H.field)) :=
  H.finite

/-- Pulling the abstract base norm of an actual fixed-field idele class
back through the distinguished rational fixed-part equivalence is the
ordinary idele-class norm of that class. -/
theorem
    rationalAbstractFixedFieldNormToBase_eq_ordinaryIdeleClassNorm
    (c : Additive
      (IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))) :
    rationalIdeleClassEquivBaseFixed.symm
        (normToBase (ideleClassRepresentation ℚ) H.field
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            H.field c)) =
      Additive.ofMul
        (_root_.ideleClassNorm ℚ
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field)
          (Additive.toMul c)) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let d : RelativeIdeleGroup.ClassGroup ℚ F :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := F)).symm (Additive.toMul c)
  have hc :
      _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) d =
        Additive.toMul c := by
    simpa only [d] using
      ((_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := F)).apply_symm_apply
        (Additive.toMul c))
  have hcoe :
      (normToBase (ideleClassRepresentation ℚ) H.field
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            H.field c) :
        KummerTheory.ambientFixedAddSubgroup
          (ideleClassRepresentation ℚ)
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))).val =
        Additive.ofMul
          (rationalRelativeIdeleClassToDirectLimit
            (finiteIdeleClassNormalClosure ℚ F)
            (RelativeIdeleGroup.classInclusion ℚ
              (finiteIdeleClassNormalClosure ℚ F)
              (RelativeIdeleGroup.classNorm
                ℚ F d))) := by
    have h :=
      rationalAbstractFixedFieldIdeleClassEquivFixed_normToBase_coe
        H.field d
    have hcAdd :
        Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := F) d) =
          c := by
      simpa only [ofMul_toMul] using congrArg Additive.ofMul hc
    let f (c' : Additive (IdeleClassGroup F)) :=
      (normToBase (ideleClassRepresentation ℚ) H.field
        (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c')).val
    exact (congrArg f hcAdd.symm).trans h
  have hordinary :
      _root_.ideleClassNorm ℚ F (Additive.toMul c) =
        RelativeIdeleGroup.classNorm ℚ F d := by
    rw [← hc]
    exact
      ordinaryIdeleClassNorm_relativeIdeleClassBaseChange d
  have hbase :=
    rationalIdeleClassEquivBaseFixed_coe
      (finiteIdeleClassNormalClosure ℚ F)
      (_root_.ideleClassNorm ℚ F (Additive.toMul c))
  have hcoe' := hcoe.trans
    (congrArg
      (fun x : IdeleClassGroup ℚ =>
        Additive.ofMul
          (rationalRelativeIdeleClassToDirectLimit
            (finiteIdeleClassNormalClosure ℚ F)
            (RelativeIdeleGroup.classInclusion ℚ
              (finiteIdeleClassNormalClosure ℚ F) x)))
      hordinary.symm)
  apply rationalIdeleClassEquivBaseFixed.injective
  calc
    rationalIdeleClassEquivBaseFixed
        (rationalIdeleClassEquivBaseFixed.symm
          (normToBase (ideleClassRepresentation ℚ) H.field
            (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c))) =
      normToBase (ideleClassRepresentation ℚ) H.field
        (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c) :=
      rationalIdeleClassEquivBaseFixed.apply_symm_apply _
    _ = rationalIdeleClassEquivBaseFixed
        (Additive.ofMul
          (_root_.ideleClassNorm ℚ F (Additive.toMul c))) := by
      apply Subtype.ext
      exact hcoe'.trans hbase.symm

end AbstractFixedFieldOrdinaryNorm

end Reciprocity
end GlobalClassFieldTheory
