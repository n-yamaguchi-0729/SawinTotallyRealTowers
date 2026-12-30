/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicPrincipalProduct
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicIdeleValueTopology
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicZHatBaseChange
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitExtension
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormOneCompact
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.IdeleClassNorm
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Degree.Valuation
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Degree.Fields
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleNorm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.TowerBaseChange
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.MathlibTopologyComparison
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.StandardNorm
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicNormOneCorrection
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormCore
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalNorm
public import Nyll.ClassFieldTheory.Algebra.FiniteAbstractFixedField
public import Nyll.GaloisCohomology.Cyclic.NormKernelVanishing
public import Nyll.GaloisCohomology.Kummer.Abstract.KummerDelta

/-!
# The cyclotomic valuation on idele classes

The cyclotomic idele value is trivial on principal ideles, so it descends
to the ordinary idele class group.  Its restriction to the compact
norm-one idele class group still has dense image in `ZHat`; compactness
therefore upgrades density to surjectivity.

For a number field `K`, the defining normalization gives the exact
identity

`f_K v_K(c) = v_ℚ(N_{K/ℚ} c)`.

Surjectivity of `v_K` then identifies the image of the actual
idele-class norm with `f_K ZHat`.  For the actual fixed field attached
to a finite abstract field, the already constructed cyclotomic
base-change theorem identifies `f_K` with the residue degree.  This
supplies the norm-range field of the concrete henselian valuation data.
-/



@[expose] public section

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open KummerTheory

attribute [local instance] rationalAbstractFixedFieldFiniteDimensional


/-- Principal rational ideles lie in the kernel of the cyclotomic value. -/
theorem rationalCyclotomicZHatIdeleValue_principalSubgroup_le_ker :
    IdeleGroup.principalSubgroup ℚ ≤
      rationalCyclotomicZHatIdeleValue.toMonoidHom.ker := by
  rintro _ ⟨x, rfl⟩
  exact rationalCyclotomicZHatIdeleValue_principalIdele_eq_one x

/-- The rational cyclotomic value descended continuously through
`C_ℚ = I_ℚ / ℚˣ`. -/
noncomputable def rationalCyclotomicZHatIdeleClassValueContinuousMul :
    IdeleClassGroup ℚ →ₜ* Multiplicative ZHat :=
  IdeleGroup.liftContinuousToStandardClass ℚ
    rationalCyclotomicZHatIdeleValue
    rationalCyclotomicZHatIdeleValue_principalSubgroup_le_ker

/-- Evaluation of the descended rational value on an idele class
represented by an idele. -/
@[simp]
theorem rationalCyclotomicZHatIdeleClassValueContinuousMul_mk
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleClassValueContinuousMul
        (IdeleGroup.toStandardClass ℚ a) =
      rationalCyclotomicZHatIdeleValue a :=
  IdeleGroup.liftContinuousToStandardClass_toStandardClass ℚ
    rationalCyclotomicZHatIdeleValue
    rationalCyclotomicZHatIdeleValue_principalSubgroup_le_ker a

/-- The rational cyclotomic value on idele classes, in continuous
additive notation. -/
noncomputable def rationalCyclotomicZHatIdeleClassValueContinuous :
    Additive (IdeleClassGroup ℚ) →ₜ+ ZHat where
  __ := MonoidHom.toAdditiveLeft
    rationalCyclotomicZHatIdeleClassValueContinuousMul.toMonoidHom
  continuous_toFun := continuous_toAdd.comp
    (rationalCyclotomicZHatIdeleClassValueContinuousMul.continuous_toFun.comp
      continuous_toMul)

/-- Evaluation of the additive rational class value on a representative. -/
@[simp]
theorem rationalCyclotomicZHatIdeleClassValueContinuous_mk
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          (IdeleGroup.toStandardClass ℚ a)) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue a) := by
  change
    Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleClassValueContinuousMul
          (IdeleGroup.toStandardClass ℚ a)) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue a)
  rw [rationalCyclotomicZHatIdeleClassValueContinuousMul_mk]

section Standard

universe u v

variable (K : Type u) [Field K] [NumberField K]

/-- The rational cyclotomic class value of the standard norm to the rationals. -/
noncomputable def standardCyclotomicIdeleClassNormValue :
    Additive (NumberField.IdeleClassGroup (𝓞 K) K) →+ ZHat :=
  rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom.comp
    (MonoidHom.toAdditive (NumberField.IdeleClassGroup.norm ℚ K))

theorem standardCyclotomicIdeleClassNormValue_apply (c : Additive (IdeleClassGroup K)) :
    standardCyclotomicIdeleClassNormValue K c =
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul (NumberField.IdeleClassGroup.norm ℚ K c.toMul)) :=
  rfl

/-- The rational norm value is divisible by the original intersection degree. -/
theorem standardCyclotomicIdeleClassNormValue_mem_range
    (c : Additive (NumberField.IdeleClassGroup (𝓞 K) K)) :
    standardCyclotomicIdeleClassNormValue K c ∈
      (zHatMulNat (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range := by
  obtain ⟨a, ha⟩ := IdeleGroup.toStandardClass_surjective K c.toMul
  have hc : c = Additive.ofMul (IdeleGroup.toStandardClass K a) :=
    Additive.toMul.injective ha.symm
  rw [hc, standardCyclotomicIdeleClassNormValue_apply, toMul_ofMul,
    _root_.ideleClassNorm_mk,
    rationalCyclotomicZHatIdeleClassValueContinuous_mk]
  exact cyclotomicZHatNormComposite_mem_mulNat_range K (Additive.ofMul a)

/-- The normalized cyclotomic valuation of standard idele classes on the original field. -/
noncomputable def standardCyclotomicIdeleClassValue :
    Additive (NumberField.IdeleClassGroup (𝓞 K) K) →+ ZHat :=
  (zHatDivide (cyclotomicZHatIntersectionDegree K)
    (cyclotomicZHatIntersectionDegree_pos K)).toAddMonoidHom.comp
    ((standardCyclotomicIdeleClassNormValue K).codRestrict
      (zHatMulNat (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range
      (standardCyclotomicIdeleClassNormValue_mem_range K))

/-- The standard class valuation is continuous for the principal-quotient topology. -/
theorem standardCyclotomicIdeleClassValue_continuous :
    Continuous (standardCyclotomicIdeleClassValue K) := by
  have hraw : Continuous (standardCyclotomicIdeleClassNormValue K) :=
    rationalCyclotomicZHatIdeleClassValueContinuous.continuous_toFun.comp
      (continuous_ofMul.comp
        ((NumberField.IdeleClassGroup.norm_continuous ℚ K).comp continuous_toMul))
  exact (zHatDivide (cyclotomicZHatIntersectionDegree K)
      (cyclotomicZHatIntersectionDegree_pos K)).continuous_toFun.comp
    (hraw.subtype_mk (standardCyclotomicIdeleClassNormValue_mem_range K))

/-- Multiplication by the cyclotomic intersection degree recovers the actual norm value. -/
theorem cyclotomicZHatIntersectionDegree_nsmul_standardIdeleClassValue
    (c : Additive (NumberField.IdeleClassGroup (𝓞 K) K)) :
    cyclotomicZHatIntersectionDegree K • standardCyclotomicIdeleClassValue K c =
      standardCyclotomicIdeleClassNormValue K c :=
  zHatMulNat_zHatDivide (cyclotomicZHatIntersectionDegree K)
    (cyclotomicZHatIntersectionDegree_pos K) _

/-- The standard valuation has the normalized cyclotomic value of the original idele. -/
theorem standardCyclotomicIdeleClassValue_toStandardClass (a : IdeleGroup K) :
    standardCyclotomicIdeleClassValue K (Additive.ofMul (IdeleGroup.toStandardClass K a)) =
      normalizedCyclotomicZHatIdeleValue K (Additive.ofMul a) := by
  apply zHatMulNat_injective (cyclotomicZHatIntersectionDegree_pos K)
  change cyclotomicZHatIntersectionDegree K • standardCyclotomicIdeleClassValue K
        (Additive.ofMul (IdeleGroup.toStandardClass K a)) =
      cyclotomicZHatIntersectionDegree K • normalizedCyclotomicZHatIdeleValue K (Additive.ofMul a)
  rw [cyclotomicZHatIntersectionDegree_nsmul_standardIdeleClassValue,
    standardCyclotomicIdeleClassNormValue_apply, toMul_ofMul, _root_.ideleClassNorm_mk,
    rationalCyclotomicZHatIdeleClassValueContinuous_mk,
    cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue]
  rfl

/-- Compactness of norm-one classes makes the standard cyclotomic valuation surjective. -/
theorem standardCyclotomicIdeleClassValue_surjective :
    Function.Surjective (standardCyclotomicIdeleClassValue K) := by
  let f := fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
    standardCyclotomicIdeleClassValue K (Additive.ofMul c.val)
  have hf : Continuous f := (standardCyclotomicIdeleClassValue_continuous K).comp
    (continuous_ofMul.comp continuous_subtypeVal)
  have hdense : DenseRange f := by
    apply (normalizedCyclotomicZHatIdeleValue_denseRange K).mono
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := exists_normOneIdele_same_normalizedCyclotomicZHatIdeleValue K a.toMul
    let c : IdeleClassGroup.normOneSubgroup (K := K) :=
      ⟨IdeleGroup.toStandardClass K b.val,
        (IdeleClassGroup.mk_mem_normOneSubgroup_iff b.val).2 b.property⟩
    refine ⟨c, ?_⟩
    exact (standardCyclotomicIdeleClassValue_toStandardClass K b.val).trans hb
  have hclosed : IsClosed (Set.range f) := (isCompact_range hf).isClosed
  intro z
  have hz : z ∈ Set.range f := by
    rw [← hclosed.closure_eq, hdense.closure_range]
    exact Set.mem_univ z
  obtain ⟨c, hc⟩ := hz
  exact ⟨Additive.ofMul c.val, hc⟩

/-- The standard cyclotomic class valuation scales by the two intersection
degrees under the actual norm in any finite tower. -/
theorem standardCyclotomicIdeleClassValue_norm
    (L : Type v) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (c : NumberField.IdeleClassGroup (𝓞 L) L) :
    cyclotomicZHatIntersectionDegree K • standardCyclotomicIdeleClassValue K
        (Additive.ofMul (NumberField.IdeleClassGroup.norm K L c)) =
      cyclotomicZHatIntersectionDegree L •
        standardCyclotomicIdeleClassValue L (Additive.ofMul c) := by
  simp only [cyclotomicZHatIntersectionDegree_nsmul_standardIdeleClassValue,
    standardCyclotomicIdeleClassNormValue_apply, toMul_ofMul]
  exact congrArg (fun d => rationalCyclotomicZHatIdeleClassValueContinuous (Additive.ofMul d))
    (ordinaryIdeleClassNorm_tower ℚ K L c)

end Standard

variable (K : Type) [Field K] [NumberField K]

/-- The normalized class valuation bundled as a continuous additive homomorphism. -/
noncomputable def normalizedCyclotomicZHatIdeleClassValueContinuous :
    Additive (IdeleClassGroup K) →ₜ+ ZHat where
  __ := standardCyclotomicIdeleClassValue K
  continuous_toFun := standardCyclotomicIdeleClassValue_continuous K

@[simp]
theorem normalizedCyclotomicZHatIdeleClassValueContinuous_mk
    (a : IdeleGroup K) :
    normalizedCyclotomicZHatIdeleClassValueContinuous K
        (Additive.ofMul (IdeleGroup.toStandardClass K a)) =
      normalizedCyclotomicZHatIdeleValue K (Additive.ofMul a) :=
  standardCyclotomicIdeleClassValue_toStandardClass K a

/-- The chosen local-factor product on the actual cyclotomic
`ZHat`-compositum kills every principal idele.  This is the
number-field form of the cyclotomic principal-idele formula: after restricting
to the rational
cyclotomic factor, norm--restriction turns the assertion into the
rational principal-idele product formula, and that restriction is
injective. -/
@[simp]
theorem
    infiniteGlobalArtinMonoidHom_numberFieldCyclotomicZHatCompositum_principalIdele
    (x : Kˣ) :
    infiniteGlobalArtinMonoidHom K
        (numberFieldCyclotomicZHatCompositum K)
        (IdeleGroup.principalIdele K x) =
      1 := by
  apply numberFieldCyclotomicZHatCompositumRestriction_injective K
  rw [
    numberFieldCyclotomicZHatCompositumRestriction_infiniteGlobalArtinMonoidHom,
    IdeleGroup.norm_principalIdele]
  apply rationalCyclotomicZHatFieldGalEquivZHat.injective
  simpa only [
    rationalCyclotomicZHatIdeleValue_apply,
    map_one] using
    (rationalCyclotomicZHatIdeleValue_principalIdele_eq_one
      (Units.map (Algebra.norm ℚ) x))

/-- The genuine infinite Artin map of the cyclotomic
`ZHat`-compositum, descended to the idele class group. -/
noncomputable def
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom :
    IdeleClassGroup K →*
      Gal(numberFieldCyclotomicZHatCompositum K / K) :=
  IdeleGroup.liftToStandardClass K
    (infiniteGlobalArtinMonoidHom K
      (numberFieldCyclotomicZHatCompositum K)).toMonoidHom
    (by
      rintro _ ⟨x, rfl⟩
      exact
        infiniteGlobalArtinMonoidHom_numberFieldCyclotomicZHatCompositum_principalIdele
          K x)

/-- Evaluation of the descended compositum Artin map on an idele
representative. -/
@[simp]
theorem
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom_mk
    (a : IdeleGroup K) :
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom K
        (IdeleGroup.toStandardClass K a) =
      infiniteGlobalArtinMonoidHom K
        (numberFieldCyclotomicZHatCompositum K) a := by
  rw [numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom]
  exact IdeleGroup.liftToStandardClass_toStandardClass K _ _ a

/-- In the rational cyclotomic Galois coordinate, the genuine
idele-class Artin symbol over `K` is exactly `f_K` times the normalized
cyclotomic valuation. -/
theorem
    numberFieldCyclotomicZHatCompositumIdeleClassArtin_coordinate
    (c : IdeleClassGroup K) :
    Multiplicative.toAdd
        (rationalCyclotomicZHatFieldGalEquivZHat
          (numberFieldCyclotomicZHatCompositumRestriction K
            (numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom
              K c))) =
      cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul c) := by
  obtain ⟨a, rfl⟩ :=
    IdeleGroup.toStandardClass_surjective K c
  rw [
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom_mk,
    numberFieldCyclotomicZHatCompositumRestriction_infiniteGlobalArtinMonoidHom,
    normalizedCyclotomicZHatIdeleClassValueContinuous_mk]
  change
    cyclotomicZHatNormComposite K (Additive.ofMul a) =
      cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleValue K (Additive.ofMul a)
  exact
    (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue
      K (Additive.ofMul a)).symm

/-- The kernel of the genuine Artin map to the cyclotomic
`ZHat`-compositum is the zero fibre of the normalized cyclotomic
idele-class valuation. -/
@[simp]
theorem
    numberFieldCyclotomicZHatCompositumIdeleClassArtin_eq_one_iff
    (c : IdeleClassGroup K) :
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom K c =
        1 ↔
      normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul c) =
        0 := by
  constructor
  · intro hc
    have hcoordinate :=
      numberFieldCyclotomicZHatCompositumIdeleClassArtin_coordinate K c
    rw [hc] at hcoordinate
    have hcoordinate' :
        0 =
        cyclotomicZHatIntersectionDegree K •
          normalizedCyclotomicZHatIdeleClassValueContinuous K
            (Additive.ofMul c) := by
      simpa only [map_one, toAdd_one] using hcoordinate
    apply
      zHatMulNat_injective
        (cyclotomicZHatIntersectionDegree_pos K)
    change
      cyclotomicZHatIntersectionDegree K •
          normalizedCyclotomicZHatIdeleClassValueContinuous K
            (Additive.ofMul c) =
        cyclotomicZHatIntersectionDegree K • (0 : ZHat)
    simpa only [smul_zero] using hcoordinate'.symm
  · intro hc
    apply numberFieldCyclotomicZHatCompositumRestriction_injective K
    apply rationalCyclotomicZHatFieldGalEquivZHat.injective
    apply Multiplicative.ext
    have hcoordinate :=
      numberFieldCyclotomicZHatCompositumIdeleClassArtin_coordinate K c
    rw [hc, smul_zero] at hcoordinate
    simpa only [map_one, toAdd_one] using hcoordinate

/-- Use the rational algebra structure expected by the imported finite-layer
API throughout this block.  Fixing it before the first finite-layer binder
keeps the parameter and every restriction target definitionally aligned. -/
noncomputable local instance
    cyclotomicIdeleClassValuation_rationalCyclotomicZHatFieldAlgebra :
    Algebra ℚ rationalCyclotomicZHatField :=
  DivisionRing.toRatAlgebra

/-- The canonical number-field structure used by every finite-layer
idele-class declaration below.  Keeping this witness opaque prevents the
module-finiteness construction from being rebuilt along distinct paths. -/
private theorem
    numberFieldCyclotomicZHatFiniteLayerNumberField
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    NumberField
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) :=
  NumberField.of_module_finite K
    (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)

attribute [local instance]
  numberFieldCyclotomicZHatFiniteLayerNumberField

/-- A finite-layer Artin map together with its principal-idele and restriction
identities. -/
structure NumberFieldCyclotomicZHatFiniteLayerArtinData
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Type where
  /-- The genuine global Artin map of the finite layer. -/
  toMonoidHom :
    IdeleGroup K →*
      Gal(numberFieldCyclotomicZHatFiniteLayerInCompositum K E / K)
  /-- The finite-layer Artin map is trivial on principal ideles. -/
  principal (x : Kˣ) :
    toMonoidHom (IdeleGroup.principalIdele K x) = 1
  /-- Restriction of the compositum Artin map is the finite-layer Artin map. -/
  restriction (a : IdeleGroup K) :
    AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
        (infiniteGlobalArtinMonoidHom K
          (numberFieldCyclotomicZHatCompositum K) a) =
      toMonoidHom a

/-- Restricting the compositum Artin symbol to a finite layer gives its
global Artin symbol. -/
theorem
    rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_restriction
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (a : IdeleGroup K) :
    AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
        (infiniteGlobalArtinMonoidHom K
          (numberFieldCyclotomicZHatCompositum K) a) =
      globalArtinMonoidHom
        (K := K)
        (L :=
          numberFieldCyclotomicZHatFiniteLayerInCompositum K E) a := by
  let Ω := numberFieldCyclotomicZHatCompositum K
  let P : IntermediateField K Ω := numberFieldCyclotomicZHatFiniteLayerInCompositum K E
  have h := restrictNormalHom_infiniteGlobalArtinMonoidHom_of_intermediateField
    K Ω a P (numberFieldCyclotomicZHatFiniteLayerNumberField K E)
    (numberFieldCyclotomicZHatFiniteLayerInCompositum_isAbelianGalois K E)
  with_reducible exact h

/-- Principal ideles have trivial global Artin symbol in each finite
cyclotomic layer over the number field. -/
theorem
    rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_principalIdele
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (x : Kˣ) :
    globalArtinMonoidHom
        (K := K)
        (L :=
          numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
        (IdeleGroup.principalIdele K x) =
      1 := by
  have hprojection := rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_restriction
    K E (IdeleGroup.principalIdele K x)
  calc
    globalArtinMonoidHom
          (K := K)
          (L :=
            numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
          (IdeleGroup.principalIdele K x) =
        AlgEquiv.restrictNormalHom
          (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
          (infiniteGlobalArtinMonoidHom K
            (numberFieldCyclotomicZHatCompositum K)
            (IdeleGroup.principalIdele K x)) :=
      hprojection.symm
    _ = AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) 1 := by
      rw [
        infiniteGlobalArtinMonoidHom_numberFieldCyclotomicZHatCompositum_principalIdele]
    _ = 1 := map_one
      (AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E))

/-- The actual finite-layer Artin map and the identities inherited from the
cyclotomic compositum Artin map. -/
noncomputable def
    numberFieldCyclotomicZHatFiniteLayerArtinData
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    NumberFieldCyclotomicZHatFiniteLayerArtinData K E where
  toMonoidHom :=
    globalArtinMonoidHom
      (K := K)
      (L := numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
  principal :=
    rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_principalIdele
      K E
  restriction :=
    rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_restriction
      K E

/-- The chosen finite-layer global Artin map, kept opaque so every descended
idele-class declaration shares the same dependent instance data. -/
noncomputable def
    numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IdeleGroup K →*
      Gal(numberFieldCyclotomicZHatFiniteLayerInCompositum K E / K) :=
  (numberFieldCyclotomicZHatFiniteLayerArtinData K E).toMonoidHom

/-- Every finite cyclotomic layer over a number field inherits the
principal-idele product formula from the full cyclotomic
`ZHat`-compositum. -/
@[simp]
theorem
    globalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_principalIdele
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (x : Kˣ) :
    numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E
        (IdeleGroup.principalIdele K x) =
      1 := by
  exact
    (numberFieldCyclotomicZHatFiniteLayerArtinData K E).principal x

/-- Principal ideles lie in the kernel of the finite-layer Artin map. -/
theorem
    numberFieldCyclotomicZHatFiniteLayer_principalSubgroup_le_ker
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IdeleGroup.principalSubgroup K ≤
      (numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E).ker := by
  rintro _ ⟨x, rfl⟩
  exact
    globalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_principalIdele
      K E x

/-- The actual chosen-local-factor Artin map of a finite cyclotomic
layer, descended through `C_K = I_K / Kˣ`. -/
noncomputable def
    numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IdeleClassGroup K →*
      Gal(numberFieldCyclotomicZHatFiniteLayerInCompositum K E / K) := by
  exact
    IdeleGroup.liftToStandardClass K
      (numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E)
      (numberFieldCyclotomicZHatFiniteLayer_principalSubgroup_le_ker K E)

/-- Evaluation of the descended finite-layer Artin map on an idele
representative. -/
@[simp]
theorem
    numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom_mk
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (a : IdeleGroup K) :
    numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom K E
        (IdeleGroup.toStandardClass K a) =
      numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E a := by
  rw [numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom]
  exact
    IdeleGroup.liftToStandardClass_toStandardClass K
      (numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E)
      (numberFieldCyclotomicZHatFiniteLayer_principalSubgroup_le_ker K E) a

/-- Restriction of the descended Artin map of the full cyclotomic
compositum to a finite cyclotomic layer is the descended finite-layer
chosen-local-factor Artin map. -/
theorem
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom_restrict
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    (AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)).comp
        (numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom K) =
      numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom K E := by
  apply MonoidHom.ext
  intro c
  obtain ⟨a, rfl⟩ :=
    IdeleGroup.toStandardClass_surjective K c
  rw [
    MonoidHom.comp_apply,
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom_mk,
    numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom_mk]
  exact
    (numberFieldCyclotomicZHatFiniteLayerArtinData K E).restriction a

/-- The descended rational class value has dense image already on the
compact norm-one idele class group. -/
theorem
    rationalCyclotomicZHatIdeleClassValue_normOne_denseRange :
    DenseRange
      (fun c : IdeleClassGroup.normOneSubgroup (K := ℚ) =>
        rationalCyclotomicZHatIdeleClassValueContinuous
          (Additive.ofMul (c : IdeleClassGroup ℚ))) := by
  have hToAdd :
      Function.Surjective
        (Multiplicative.toAdd :
          Multiplicative ZHat → ZHat) :=
    fun z => ⟨Multiplicative.ofAdd z, rfl⟩
  have hidele :
      DenseRange
        (fun b : IdeleGroup.normOneSubgroup (K := ℚ) =>
          Multiplicative.toAdd
            (rationalCyclotomicZHatIdeleValue
              (b : IdeleGroup ℚ))) :=
    hToAdd.denseRange.comp
      rationalCyclotomicZHatIdeleValue_normOne_denseRange
      continuous_toAdd
  apply hidele.mono
  rintro z ⟨b, rfl⟩
  let c : IdeleClassGroup.normOneSubgroup (K := ℚ) :=
    ⟨IdeleGroup.toStandardClass ℚ
        (b : IdeleGroup ℚ),
      (IdeleClassGroup.mk_mem_normOneSubgroup_iff
        (b : IdeleGroup ℚ)).2 b.property⟩
  refine ⟨c, ?_⟩
  simp only [c,
    rationalCyclotomicZHatIdeleClassValueContinuous_mk]

/-- Compactness upgrades the dense rational norm-one image to
surjectivity. -/
theorem
    rationalCyclotomicZHatIdeleClassValue_normOne_surjective :
    Function.Surjective
      (fun c : IdeleClassGroup.normOneSubgroup (K := ℚ) =>
        rationalCyclotomicZHatIdeleClassValueContinuous
          (Additive.ofMul (c : IdeleClassGroup ℚ))) := by
  let f :=
    fun c : IdeleClassGroup.normOneSubgroup (K := ℚ) =>
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul (c : IdeleClassGroup ℚ))
  have hf : Continuous f := by
    exact
      (rationalCyclotomicZHatIdeleClassValueContinuous.continuous_toFun).comp
        (continuous_ofMul.comp continuous_subtypeVal)
  have hclosed : IsClosed (Set.range f) :=
    (isCompact_range hf).isClosed
  have hdense : DenseRange f := by
    simpa only [f] using
      rationalCyclotomicZHatIdeleClassValue_normOne_denseRange
  intro z
  have hz : z ∈ closure (Set.range f) := by
    rw [hdense.closure_range]
    trivial
  rwa [hclosed.closure_eq] at hz

/-- The rational cyclotomic idele-class value is surjective. -/
theorem rationalCyclotomicZHatIdeleClassValue_surjective :
    Function.Surjective
      rationalCyclotomicZHatIdeleClassValueContinuous := by
  intro z
  obtain ⟨c, hc⟩ :=
    rationalCyclotomicZHatIdeleClassValue_normOne_surjective z
  exact ⟨Additive.ofMul (c : IdeleClassGroup ℚ), hc⟩

/-- The normalized class value has dense image already on the compact
norm-one idele class group. -/
theorem normalizedCyclotomicZHatIdeleClassValue_normOne_denseRange :
    DenseRange
      (fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
        normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul (c : IdeleClassGroup K))) := by
  apply
    (normalizedCyclotomicZHatIdeleValue_normOne_denseRange K).mono
  rintro z ⟨b, rfl⟩
  let c : IdeleClassGroup.normOneSubgroup (K := K) :=
    ⟨IdeleGroup.toStandardClass K
        (b : IdeleGroup K),
      (IdeleClassGroup.mk_mem_normOneSubgroup_iff
        (b : IdeleGroup K)).2 b.property⟩
  refine ⟨c, ?_⟩
  simp only [c,
    normalizedCyclotomicZHatIdeleClassValueContinuous_mk]

/-- Compactness upgrades the dense normalized norm-one image to
surjectivity. -/
theorem normalizedCyclotomicZHatIdeleClassValue_normOne_surjective :
    Function.Surjective
      (fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
        normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul (c : IdeleClassGroup K))) := by
  let f :=
    fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
      normalizedCyclotomicZHatIdeleClassValueContinuous K
        (Additive.ofMul (c : IdeleClassGroup K))
  have hf : Continuous f := by
    exact
      (normalizedCyclotomicZHatIdeleClassValueContinuous K).continuous_toFun.comp
        (continuous_ofMul.comp continuous_subtypeVal)
  have hclosed : IsClosed (Set.range f) :=
    (isCompact_range hf).isClosed
  have hdense : Dense (Set.range f) := by
    change DenseRange f
    simpa only [f] using
      (normalizedCyclotomicZHatIdeleClassValue_normOne_denseRange K)
  intro z
  have hz : z ∈ closure (Set.range f) := by
    rw [hdense.closure_eq]
    trivial
  rwa [hclosed.closure_eq] at hz

/-- The normalized cyclotomic idele-class value is surjective. -/
theorem normalizedCyclotomicZHatIdeleClassValue_surjective :
    Function.Surjective
      (normalizedCyclotomicZHatIdeleClassValueContinuous K) := by
  intro z
  obtain ⟨c, hc⟩ :=
    normalizedCyclotomicZHatIdeleClassValue_normOne_surjective K z
  exact ⟨Additive.ofMul (c : IdeleClassGroup K), hc⟩

/-- The normalized cyclotomic class value has full value group. -/
@[simp]
theorem normalizedCyclotomicZHatIdeleClassValue_range :
    AddMonoidHom.range (G := Additive (IdeleClassGroup K)) (N := ZHat)
        (normalizedCyclotomicZHatIdeleClassValueContinuous K).toAddMonoidHom =
      (⊤ : AddSubgroup ZHat) :=
  AddMonoidHom.range_eq_top_of_surjective
    (G := Additive (IdeleClassGroup K)) (N := ZHat)
    (normalizedCyclotomicZHatIdeleClassValueContinuous K).toAddMonoidHom
    (normalizedCyclotomicZHatIdeleClassValue_surjective K)

/-- The rational cyclotomic class value has full value group. -/
@[simp]
theorem rationalCyclotomicZHatIdeleClassValue_range :
    AddMonoidHom.range (G := Additive (IdeleClassGroup ℚ)) (N := ZHat)
        rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom =
      (⊤ : AddSubgroup ZHat) :=
  AddMonoidHom.range_eq_top_of_surjective
    (G := Additive (IdeleClassGroup ℚ)) (N := ZHat)
    rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom
    rationalCyclotomicZHatIdeleClassValue_surjective

/-- The defining normalized-value identity after descent to idele
classes:

`f_K v_K(c) = v_ℚ(N_{K/ℚ} c)`. -/
theorem
    cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
    (c : Additive (IdeleClassGroup K)) :
    cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleClassValueContinuous K c =
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          (_root_.ideleClassNorm ℚ K
            (Additive.toMul c))) := by
  obtain ⟨a, ha⟩ :=
    IdeleGroup.toStandardClass_surjective K (Additive.toMul c)
  have hc :
      c =
        Additive.ofMul
          (IdeleGroup.toStandardClass K a) := by
    apply Additive.ext
    exact ha.symm
  rw [hc, normalizedCyclotomicZHatIdeleClassValueContinuous_mk,
    toMul_ofMul,
    _root_.ideleClassNorm_mk,
    rationalCyclotomicZHatIdeleClassValueContinuous_mk]
  simpa only [cyclotomicZHatNormComposite_apply] using
    (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue
      K (Additive.ofMul a))

/-- Exact image of the actual idele-class norm under the rational
cyclotomic value. -/
theorem rationalCyclotomicZHatIdeleClassNormComposite_range :
    AddMonoidHom.range (G := Additive (IdeleClassGroup K)) (N := ZHat)
        (standardCyclotomicIdeleClassNormValue K) =
      nsmulImage (⊤ : AddSubgroup ZHat)
        (cyclotomicZHatIntersectionDegree K) := by
  ext z
  constructor
  · rintro ⟨c, rfl⟩
    rw [mem_nsmulImage_iff]
    refine
      ⟨normalizedCyclotomicZHatIdeleClassValueContinuous K c,
        AddSubgroup.mem_top _, ?_⟩
    simpa only [
      standardCyclotomicIdeleClassNormValue_apply] using
      (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
        K c)
  · rw [mem_nsmulImage_iff]
    rintro ⟨x, _hx, hx⟩
    obtain ⟨c, hc⟩ :=
      normalizedCyclotomicZHatIdeleClassValue_surjective K x
    refine ⟨c, ?_⟩
    calc
      standardCyclotomicIdeleClassNormValue K c =
          cyclotomicZHatIntersectionDegree K •
            normalizedCyclotomicZHatIdeleClassValueContinuous K c := by
        simpa only [
          standardCyclotomicIdeleClassNormValue_apply] using
          (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
            K c).symm
      _ =
          cyclotomicZHatIntersectionDegree K • x := by
        rw [hc]
      _ = z := hx

/-- Restriction of the normalized class value to the compact norm-one
idele class group. -/
noncomputable def normalizedCyclotomicZHatNormOneIdeleClassValue :
    Additive (IdeleClassGroup.normOneSubgroup (K := K)) →+ ZHat :=
  ((normalizedCyclotomicZHatIdeleClassValueContinuous K).toAddMonoidHom).comp
      (MonoidHom.toAdditive
        (IdeleClassGroup.normOneSubgroup (K := K)).subtype)

/-- The normalized norm-one class value remains surjective. -/
theorem normalizedCyclotomicZHatNormOneIdeleClassValue_surjective :
    Function.Surjective
      (normalizedCyclotomicZHatNormOneIdeleClassValue K) := by
  intro z
  obtain ⟨c, hc⟩ :=
    normalizedCyclotomicZHatIdeleClassValue_normOne_surjective K z
  refine ⟨Additive.ofMul c, ?_⟩
  change
    normalizedCyclotomicZHatIdeleClassValueContinuous K
        (Additive.ofMul (c : IdeleClassGroup K)) =
      z
  exact hc

/-- The rational class value composed with the actual class norm,
restricted to norm-one idele classes.  The codomain restriction in
`normOneNorm` is supplied by preservation of the absolute idele norm. -/
noncomputable def rationalCyclotomicZHatNormOneIdeleClassNormComposite :
    Additive (IdeleClassGroup.normOneSubgroup (K := K)) →+ ZHat :=
  (rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom).comp
      (MonoidHom.toAdditive
        ((IdeleClassGroup.normOneSubgroup (K := ℚ)).subtype.comp
          (NumberField.IdeleClassGroup.normOneNorm ℚ K)))

/-- The normalized identity restricted to the actual norm-one class
norm. -/
theorem
    cyclotomicZHatIntersectionDegree_nsmul_normalizedNormOneIdeleClassValue
    (c : Additive
      (IdeleClassGroup.normOneSubgroup (K := K))) :
    cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatNormOneIdeleClassValue K c =
      rationalCyclotomicZHatNormOneIdeleClassNormComposite K c := by
  change
    cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul
            ((Additive.toMul c :
                IdeleClassGroup.normOneSubgroup (K := K)) :
              IdeleClassGroup K)) =
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          ((NumberField.IdeleClassGroup.normOneNorm ℚ K
              (Additive.toMul c) :
            IdeleClassGroup.normOneSubgroup (K := ℚ)) :
            IdeleClassGroup ℚ))
  rw [NumberField.IdeleClassGroup.normOneNorm_apply]
  exact
    cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
      K
      (Additive.ofMul
        ((Additive.toMul c :
            IdeleClassGroup.normOneSubgroup (K := K)) :
          IdeleClassGroup K))

/-- The exact cyclotomic image of the actual class norm is already
attained on norm-one idele classes. -/
theorem
    rationalCyclotomicZHatNormOneIdeleClassNormComposite_range :
    (rationalCyclotomicZHatNormOneIdeleClassNormComposite K).range =
      nsmulImage (⊤ : AddSubgroup ZHat)
        (cyclotomicZHatIntersectionDegree K) := by
  ext z
  constructor
  · rintro ⟨c, rfl⟩
    rw [mem_nsmulImage_iff]
    refine
      ⟨normalizedCyclotomicZHatNormOneIdeleClassValue K c,
        AddSubgroup.mem_top _, ?_⟩
    exact
      cyclotomicZHatIntersectionDegree_nsmul_normalizedNormOneIdeleClassValue
        K c
  · rw [mem_nsmulImage_iff]
    rintro ⟨x, _hx, hx⟩
    obtain ⟨c, hc⟩ :=
      normalizedCyclotomicZHatNormOneIdeleClassValue_surjective K x
    refine ⟨c, ?_⟩
    calc
      rationalCyclotomicZHatNormOneIdeleClassNormComposite K c =
          cyclotomicZHatIntersectionDegree K •
            normalizedCyclotomicZHatNormOneIdeleClassValue K c :=
        (cyclotomicZHatIntersectionDegree_nsmul_normalizedNormOneIdeleClassValue
          K c).symm
      _ =
          cyclotomicZHatIntersectionDegree K • x := by
        rw [hc]
      _ = z := hx

/-- The rational cyclotomic class valuation transported to the
distinguished base fixed part of the absolute idele-class
representation. -/
noncomputable def rationalCyclotomicZHatValuation :
    KummerTheory.ambientFixedAddSubgroup
        (ideleClassRepresentation ℚ)
        (ClassFormation.baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) →+
      ZHat :=
  (rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom).comp
      rationalIdeleClassEquivBaseFixed.symm.toAddMonoidHom

/-- The transported rational cyclotomic valuation is surjective. -/
theorem rationalCyclotomicZHatValuation_surjective :
    Function.Surjective rationalCyclotomicZHatValuation := by
  intro z
  obtain ⟨c, hc⟩ :=
    rationalCyclotomicZHatIdeleClassValue_surjective z
  refine ⟨rationalIdeleClassEquivBaseFixed c, ?_⟩
  change
    rationalCyclotomicZHatIdeleClassValueContinuous
        (rationalIdeleClassEquivBaseFixed.symm
          (rationalIdeleClassEquivBaseFixed c)) =
      z
  rw [rationalIdeleClassEquivBaseFixed.symm_apply_apply]
  exact hc

/-- The value group of the transported rational valuation is all of
`ZHat`. -/
@[simp]
theorem rationalCyclotomicZHatValuation_range :
    rationalCyclotomicZHatValuation.range =
      (⊤ : AddSubgroup ZHat) :=
  AddMonoidHom.range_eq_top_of_surjective
    rationalCyclotomicZHatValuation
    rationalCyclotomicZHatValuation_surjective

/-- Every integral profinite value belongs to the transported rational
cyclotomic valuation range. -/
theorem rationalCyclotomicZHatValuation_integer_mem_range
    (m : ℤ) :
    (Int.castRingHom ZHat) m ∈
      rationalCyclotomicZHatValuation.range := by
  rw [rationalCyclotomicZHatValuation_range]
  exact AddSubgroup.mem_top _

/-- The canonical quotient map for the transported rational cyclotomic
valuation is bijective at every positive level. -/
theorem
    rationalCyclotomicZHatValuation_canonicalValueQuotientMap_bijective
    (n : ℕ) (hn : 0 < n) :
    Function.Bijective
      (canonicalValueQuotientMap
        rationalCyclotomicZHatValuation.range n hn) := by
  rw [rationalCyclotomicZHatValuation_range]
  exact canonicalValueQuotientMap_top_bijective n hn

section AbstractFixedFieldNormRange

variable
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))

local instance rationalCyclotomicFiniteAbstractFieldQuotientFinite :
    Finite
      ((ClassFormation.baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (ClassFormation.baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H.field (ClassFormation.le_baseField H.field)) :=
  H.finite

/-- For the actual number field fixed by a finite abstract field, the
actual idele-class norm has cyclotomic image equal to the
residue-degree multiples of `ZHat`. -/
theorem
    rationalCyclotomicZHatIdeleClassNormComposite_abstractFixedField_range :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    let : FiniteDimensional ℚ F :=
      rationalAbstractFixedFieldFiniteDimensional H.field
    let : NumberField F :=
      NumberField.of_module_finite ℚ F
    AddMonoidHom.range (G := Additive (IdeleClassGroup F)) (N := ZHat)
        (standardCyclotomicIdeleClassNormValue F) =
      nsmulImage (⊤ : AddSubgroup ZHat)
        (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
  intro F hfinite hnumberField
  have hdegree :=
    cyclotomicZHatIntersectionDegree_abstractFixedField_eq_residueDegree H
  rw [rationalCyclotomicZHatIdeleClassNormComposite_range]
  exact
    congrArg
      (fun n : ℕ => nsmulImage (⊤ : AddSubgroup ZHat) n)
      hdegree

/-- Exact norm-range identity after transport from the actual
fixed-field idele class group to the abstract fixed part. -/
theorem rationalCyclotomicZHatValuation_normToBase_range :
    (rationalCyclotomicZHatValuation.comp
      (normToBase (ideleClassRepresentation ℚ) H.field)).range =
      nsmulImage rationalCyclotomicZHatValuation.range
        (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let eF :=
    rationalAbstractFixedFieldIdeleClassEquivFixed H.field
  have heval
      (c : Additive (IdeleClassGroup F)) :
      (rationalCyclotomicZHatValuation.comp
          (normToBase (ideleClassRepresentation ℚ) H.field))
          (eF c) =
        standardCyclotomicIdeleClassNormValue F c := by
    change
      rationalCyclotomicZHatIdeleClassValueContinuous
          (rationalIdeleClassEquivBaseFixed.symm
            (normToBase (ideleClassRepresentation ℚ) H.field
              (eF c))) =
        rationalCyclotomicZHatIdeleClassValueContinuous
          (Additive.ofMul
            (_root_.ideleClassNorm ℚ F
              (Additive.toMul c)))
    exact congrArg
      rationalCyclotomicZHatIdeleClassValueContinuous
      (rationalAbstractFixedFieldNormToBase_eq_ordinaryIdeleClassNorm
        H c)
  have htransport :
      (rationalCyclotomicZHatValuation.comp
        (normToBase (ideleClassRepresentation ℚ) H.field)).range =
        AddMonoidHom.range (G := Additive (IdeleClassGroup F)) (N := ZHat)
          (standardCyclotomicIdeleClassNormValue F) := by
    let f := rationalCyclotomicZHatValuation.comp
      (normToBase (ideleClassRepresentation ℚ) H.field)
    have hcomp : f.comp eF.toAddMonoidHom = standardCyclotomicIdeleClassNormValue F :=
      AddMonoidHom.ext heval
    change f.range = _
    rw [← hcomp]
    symm
    rw [AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.mpr eF.surjective,
      ← AddMonoidHom.range_eq_map]
  calc
    (rationalCyclotomicZHatValuation.comp
        (normToBase (ideleClassRepresentation ℚ) H.field)).range =
        AddMonoidHom.range (G := Additive (IdeleClassGroup F)) (N := ZHat)
          (standardCyclotomicIdeleClassNormValue F) :=
      htransport
    _ =
        nsmulImage (⊤ : AddSubgroup ZHat)
          (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
      simpa only [F] using
        (rationalCyclotomicZHatIdeleClassNormComposite_abstractFixedField_range
          H)
    _ =
        nsmulImage rationalCyclotomicZHatValuation.range
          (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
      rw [rationalCyclotomicZHatValuation_range]

end AbstractFixedFieldNormRange

attribute [local instance] rationalCyclotomicFiniteAbstractFieldQuotientFinite

/-- The concrete henselian valuation data on the absolute rational
idele-class representation, with cyclotomic degree data. -/
noncomputable def rationalCyclotomicIdeleClassValuationData :
    ValuationData
      rationalCyclotomicDegreeData
      (ideleClassRepresentation ℚ) where
  toAddMonoidHom :=
    rationalCyclotomicZHatValuation
  integers_mem :=
    rationalCyclotomicZHatValuation_integer_mem_range
  canonical_value_quotient_bijective :=
    rationalCyclotomicZHatValuation_canonicalValueQuotientMap_bijective
  norm_range := by
    intro H
    exact rationalCyclotomicZHatValuation_normToBase_range H

/-- Transporting an actual fixed-field idele class into the rational
absolute representation and then taking the base norm gives its
ordinary idele-class norm cyclotomic value. -/
theorem rationalCyclotomicZHatValuation_normToBase_fixed_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (c : Additive
      (IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))) :
    rationalCyclotomicZHatValuation
        (normToBase (ideleClassRepresentation ℚ) H.field
          (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c)) =
      standardCyclotomicIdeleClassNormValue
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field) c := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  change
    rationalCyclotomicZHatIdeleClassValueContinuous
        (rationalIdeleClassEquivBaseFixed.symm
          (normToBase (ideleClassRepresentation ℚ) H.field
            (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c))) =
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          (_root_.ideleClassNorm ℚ F
            (Additive.toMul c)))
  exact congrArg
    rationalCyclotomicZHatIdeleClassValueContinuous
    (rationalAbstractFixedFieldNormToBase_eq_ordinaryIdeleClassNorm
      H c)

/-- Under the genuine fixed-field idele-class comparison, the
valuation used by abstract reciprocity is exactly the normalized
cyclotomic idele-class value of that fixed field. -/
@[simp]
theorem
    rationalCyclotomicIdeleClassValuationData_valuationAt_fixed_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (c : Additive
      (IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))) :
    ((rationalCyclotomicIdeleClassValuationData.valuationAt H
        (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c) :
          rationalCyclotomicIdeleClassValuationData.valueGroup) :
        ZHat) =
      normalizedCyclotomicZHatIdeleClassValueContinuous
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field) c := by
  have hdegree :=
    cyclotomicZHatIntersectionDegree_abstractFixedField_eq_residueDegree
      H
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  apply
    zHatMulNat_injective
      (H.residueDegree rationalCyclotomicDegreeData).pos
  calc
    (H.residueDegree rationalCyclotomicDegreeData : ℕ) •
          ((rationalCyclotomicIdeleClassValuationData.valuationAt H
              (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c) :
                rationalCyclotomicIdeleClassValuationData.valueGroup) :
            ZHat) =
        rationalCyclotomicIdeleClassValuationData.normCompositeAt H
          (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c) := by
      exact
        rationalCyclotomicIdeleClassValuationData.residueDegree_nsmul_dividedAt
          H
          (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c)
    _ =
        standardCyclotomicIdeleClassNormValue F c :=
      rationalCyclotomicZHatValuation_normToBase_fixed_apply H c
    _ =
        cyclotomicZHatIntersectionDegree F •
          normalizedCyclotomicZHatIdeleClassValueContinuous F c := by
      simpa only [
        standardCyclotomicIdeleClassNormValue_apply] using
        (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
          F c).symm
    _ =
        (H.residueDegree rationalCyclotomicDegreeData : ℕ) •
          normalizedCyclotomicZHatIdeleClassValueContinuous F c := by
      exact
        congrArg
          (fun n : ℕ =>
            n • normalizedCyclotomicZHatIdeleClassValueContinuous F c)
          hdegree

end Reciprocity
end GlobalClassFieldTheory
