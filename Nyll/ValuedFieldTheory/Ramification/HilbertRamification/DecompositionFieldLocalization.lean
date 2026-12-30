/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.LocalizationDensity
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldExtension
public import Nyll.ValuedFieldTheory.Valuation.Completion.ExtensionInvariants
public import Mathlib.FieldTheory.SeparableClosure
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Nonarchimedean
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Theory.AbsoluteValues
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ResidueField

/-!
# Decomposition-field value and residue comparison

This file identifies the decomposition field with the literal intersection
`L ∩ K_v` inside the algebraic localization `L_w`.  It then records the
canonical residue-field isomorphism and equality of absolute-value ranges in
the nonarchimedean case.
-/



@[expose] public section

noncomputable section

universe u v

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

section LocalizationGalois

variable [IsGalois K L]
variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
  (w : AbsoluteValueExtension vK L)

local instance extensionCompletionBaseAlgebra : Algebra K w.val.Completion :=
  AbsoluteValue.extensionCompletionAlgebra (K := K) w.val

local instance extensionCompletionBaseSMul : SMul K w.val.Completion :=
  (AbsoluteValue.extensionCompletionAlgebra (K := K) w.val).toSMul

local instance extensionCompletionAlgebra : Algebra vK.Completion w.val.Completion :=
  AbsoluteValue.completionAlgebra vK w.val w.property

local instance localizationBaseAlgebra : Algebra K (localization vK w) :=
  ((algebraMap vK.Completion (localization vK w)).comp
    (algebraMap K vK.Completion)).toAlgebra

local instance localizationScalarTower :
    IsScalarTower K vK.Completion (localization vK w) :=
  IsScalarTower.of_algebraMap_eq' (by
    ext x
    rfl)

/-- The dense copy of `L` in the localization, as a `K`-algebra embedding
for the scalar tower `K → K_v → L_w`. -/
def decompositionField_toLocalizationAlgHom :
    L →ₐ[K] localization vK w where
  __ := toLocalization vK w
  commutes' x := AbsoluteValue.toAlgebraicLocalization_algebraMap vK w.val w.property x

omit [IsGalois K L] in
/-- The localization is generated over `K_v` by the subtype-valued copy of
`L`, not only by its ambient-completion representatives. -/
theorem decompositionField_localization_adjoin_range_eq_top :
    IntermediateField.adjoin vK.Completion
      (Set.range (toLocalization vK w)) = ⊤ := by
  let E := localization vK w
  apply IntermediateField.lift_injective E
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  change IntermediateField.adjoin vK.Completion
      (Subtype.val '' Set.range (toLocalization vK w)) =
    AbsoluteValue.algebraicLocalization vK w.val w.property
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨toLocalization vK w x, ⟨x, rfl⟩, rfl⟩

omit hvK in
/-- Every generator coming from `L` is separable over `K_v`. -/
theorem decompositionField_toLocalization_isSeparable (x : L) :
    IsSeparable vK.Completion (toLocalization vK w x) := by
  have hx : IsSeparable K
      (decompositionField_toLocalizationAlgHom vK w x) :=
    (Algebra.IsSeparable.isSeparable K x).map
      (decompositionField_toLocalizationAlgHom vK w)
      (decompositionField_toLocalizationAlgHom vK w).injective
  exact IsSeparable.tower_top vK.Completion hx

omit hvK in
/-- Every generator coming from `L` has its `K_v`-minimal polynomial split
inside the localization. -/
theorem decompositionField_toLocalization_minpoly_splits (x : L) :
    ((minpoly vK.Completion (toLocalization vK w x)).map
      (algebraMap vK.Completion (localization vK w))).Splits := by
  let i := decompositionField_toLocalizationAlgHom vK w
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hsK : ((minpoly K x).map
      (algebraMap K (localization vK w))).Splits := by
    have hi : i.toRingHom.comp (algebraMap K L) =
        algebraMap K (localization vK w) := i.comp_algebraMap
    have hs := (Normal.splits (F := K) (K := L) inferInstance x).map
      i.toRingHom
    simpa only [Polynomial.map_map, hi] using hs
  have hsTower : (((minpoly K x).map (algebraMap K vK.Completion)).map
      (algebraMap vK.Completion (localization vK w))).Splits := by
    simpa only [Polynomial.map_map,
      IsScalarTower.algebraMap_eq K vK.Completion (localization vK w)] using hsK
  have hdvd : minpoly vK.Completion (toLocalization vK w x) ∣
      (minpoly K x).map (algebraMap K vK.Completion) := by
    have h := minpoly.dvd_map_of_isScalarTower K vK.Completion
      (toLocalization vK w x)
    have hmin : minpoly K (toLocalization vK w x) = minpoly K x :=
      minpoly.algHom_eq i i.injective x
    rwa [hmin] at h
  exact hsTower.of_dvd
    (Polynomial.map_ne_zero
      (Polynomial.map_ne_zero (minpoly.ne_zero hxint)))
    ((Polynomial.map_dvd_map' _).mpr hdvd)

omit hvK in
/-- The algebraic localization of a Galois extension is normal over the
completed base field, with no finite-degree hypothesis. -/
theorem decompositionField_localization_normal :
    Normal vK.Completion (localization vK w) := by
  let : Algebra.IsAlgebraic vK.Completion (localization vK w) :=
    AbsoluteValue.algebraicLocalization_isAlgebraic vK w.val w.property
  rw [normal_iff]
  intro z
  refine ⟨Algebra.IsIntegral.isIntegral z, ?_⟩
  apply IntermediateField.splits_of_mem_adjoin
      (F := vK.Completion) (K := localization vK w)
      (L := localization vK w)
      (S := Set.range (toLocalization vK w))
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    exact ⟨(decompositionField_toLocalization_isSeparable vK w x).isIntegral,
      decompositionField_toLocalization_minpoly_splits vK w x⟩
  · rw [decompositionField_localization_adjoin_range_eq_top vK w]
    trivial

omit hvK in
/-- The algebraic localization of a Galois extension is separable over the
completed base field, with no finite-degree hypothesis. -/
theorem decompositionField_localization_separable :
    Algebra.IsSeparable vK.Completion (localization vK w) := by
  let S := Set.range (toLocalization vK w)
  have hS : Algebra.IsSeparable vK.Completion
      (IntermediateField.adjoin vK.Completion S) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable
      (F := vK.Completion) (E := localization vK w)).mpr fun y hy => by
      rcases hy with ⟨x, rfl⟩
      exact decompositionField_toLocalization_isSeparable vK w x
  let : Algebra.IsSeparable vK.Completion
      (IntermediateField.adjoin vK.Completion S) := hS
  refine ⟨fun z => ?_⟩
  have hz : z ∈ IntermediateField.adjoin vK.Completion S := by
    rw [decompositionField_localization_adjoin_range_eq_top vK w]
    trivial
  exact IntermediateField.isSeparable_of_mem_isSeparable vK.Completion
    (localization vK w) hz

omit hvK in
/-- The algebraic localization of a Galois extension is Galois over `K_v`.
This permits the fixed-field argument in infinite degree. -/
theorem algebraicLocalization_isGalois :
    IsGalois vK.Completion (localization vK w) :=
  isGalois_iff.mpr
    ⟨decompositionField_localization_separable vK w,
      decompositionField_localization_normal vK w⟩

/-- The copy of `K_v` as an actual subfield of the algebraic localization. -/
abbrev decompositionField_completionImageSubfield :
    Subfield (localization vK w) :=
  (algebraMap vK.Completion (localization vK w)).fieldRange

include hvK

/-- The decomposition-field extension comparison, comap form: an element of `L` lies in the
decomposition field exactly when its image in `L_w` belongs to the embedded
copy of `K_v`. -/
theorem decompositionField_decompositionField_eq_completionImage_comap :
    (decompositionField_completionImageSubfield vK w).comap
        (toLocalization vK w) =
      (absoluteValueDecompositionField K w.val).toSubfield := by
  let : IsGalois vK.Completion (localization vK w) :=
    algebraicLocalization_isGalois vK w
  ext x
  change toLocalization vK w x ∈
      Set.range (algebraMap vK.Completion (localization vK w)) ↔
    x ∈ absoluteValueDecompositionField K w.val
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed,
    mem_absoluteValueDecompositionField_iff]
  constructor
  · intro hfixed σ hσ
    let δ : absoluteValueDecompositionGroup K w.val := ⟨σ, hσ⟩
    apply (toLocalization vK w).injective
    calc
      toLocalization vK w (σ x) =
          decompositionGroupEquivAlgebraicLocalizationAut vK hvK w δ
            (toLocalization vK w x) :=
        (localizationRamificationGroups_decompositionGroupEquiv_toLocalization
          vK hvK w δ x).symm
      _ = toLocalization vK w x := hfixed _
  · intro hZ τ
    let δ : absoluteValueDecompositionGroup K w.val :=
      (decompositionGroupEquivAlgebraicLocalizationAut vK hvK w).symm τ
    have hδ : ((δ : L ≃ₐ[K] L) x) = x := hZ δ δ.property
    calc
      τ (toLocalization vK w x) =
          decompositionGroupEquivAlgebraicLocalizationAut vK hvK w δ
            (toLocalization vK w x) := by
        rw [MulEquiv.apply_symm_apply]
      _ = toLocalization vK w ((δ : L ≃ₐ[K] L) x) :=
        localizationRamificationGroups_decompositionGroupEquiv_toLocalization
          vK hvK w δ x
      _ = toLocalization vK w x := congrArg (toLocalization vK w) hδ

/-- The decomposition-field extension comparison, literal intersection form inside `L_w`:
the image of `Z_w` is the infimum of the images of `L` and `K_v`. -/
theorem decompositionField_decompositionField_image_eq_intersection :
    (toLocalization vK w).fieldRange ⊓
        decompositionField_completionImageSubfield vK w =
      (absoluteValueDecompositionField K w.val).toSubfield.map
        (toLocalization vK w) := by
  calc
    (toLocalization vK w).fieldRange ⊓
        decompositionField_completionImageSubfield vK w =
      decompositionField_completionImageSubfield vK w ⊓
        (toLocalization vK w).fieldRange := by rw [inf_comm]
    _ = ((decompositionField_completionImageSubfield vK w).comap
        (toLocalization vK w)).map (toLocalization vK w) :=
      (Subfield.map_comap_eq (toLocalization vK w)
        (decompositionField_completionImageSubfield vK w)).symm
    _ = (absoluteValueDecompositionField K w.val).toSubfield.map
        (toLocalization vK w) := by
      rw [decompositionField_decompositionField_eq_completionImage_comap
        vK hvK w]

omit hvK

omit [IsGalois K L] in
/-- Nonarchimedeanness passes from the exact base valuation to its extension
`w`; this uses only the bounded-natural-number definition. -/
theorem absoluteValueExtension_nonarchimedean_of_base
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue w.val := by
  rcases hv with ⟨C, hC⟩
  refine ⟨C, fun n => ?_⟩
  have hext := w.property (n : K)
  simpa using hext.trans_le (hC n)

omit [IsGalois K L] in
/-- Nonarchimedeanness also passes to the restriction of `w` to `Z_w`. -/
theorem decompositionField_decompositionField_nonarchimedean
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.val
        (absoluteValueDecompositionField K w.val)) := by
  rcases absoluteValueExtension_nonarchimedean_of_base vK w hv with ⟨C, hC⟩
  exact ⟨C, fun n => by simpa using hC n⟩

/-- The norm absolute value on `K_v` is nonarchimedean whenever `v` is. -/
theorem decompositionField_completion_nonarchimedean
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (AbsoluteValue.completionAbsoluteValue vK) :=
  (AbsoluteValue.isNonarchimedean_iff_bounded_nat
    (AbsoluteValue.completionAbsoluteValue vK)).1
    (AbsoluteValue.completionAbsoluteValue_isNonarchimedean vK
      ((AbsoluteValue.isNonarchimedean_iff_bounded_nat vK).2 hv))

/-- Completion does not enlarge the range of a nonarchimedean absolute
value.  This provides the value-group equality used in the decomposition-field extension
comparison. -/
theorem decompositionField_completionAbsoluteValue_range_eq
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    Set.range (AbsoluteValue.completionAbsoluteValue vK) = Set.range vK :=
  AbsoluteValue.completionAbsoluteValue_range_eq vK
    ((AbsoluteValue.isNonarchimedean_iff_bounded_nat vK).2 hv)

include hvK

/-- The decomposition-field extension comparison, value-group form: `w|Z_w` and `v` have literally
the same range in `ℝ`. -/
theorem decompositionField_decompositionField_valueRange_eq
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    Set.range
        (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.val
          (absoluteValueDecompositionField K w.val)) =
      Set.range vK := by
  let Z := absoluteValueDecompositionField K w.val
  let wZ := AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.val Z
  let aE := AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.val w.property
  apply Set.Subset.antisymm
  · rintro r ⟨z, rfl⟩
    have hz : (z : L) ∈ Z.toSubfield := z.property
    rw [← decompositionField_decompositionField_eq_completionImage_comap
      vK hvK w] at hz
    rcases hz with ⟨y, hy⟩
    have hvalue : wZ z = AbsoluteValue.completionAbsoluteValue vK y := by
      calc
        wZ z = aE (toLocalization vK w (z : L)) :=
          (AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.val
            w.property
            (z : L)).symm
        _ = aE (algebraMap vK.Completion (localization vK w) y) := by
          rw [hy]
        _ = AbsoluteValue.completionAbsoluteValue vK y :=
          AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.val w.property y
    rw [hvalue]
    exact (Set.ext_iff.mp
      (decompositionField_completionAbsoluteValue_range_eq vK hv)
      (AbsoluteValue.completionAbsoluteValue vK y)).mp ⟨y, rfl⟩
  · rintro r ⟨x, rfl⟩
    refine ⟨algebraMap K Z x, ?_⟩
    change w.val (algebraMap Z L (algebraMap K Z x)) = vK x
    rw [← IsScalarTower.algebraMap_apply K Z L, w.property x]

omit hvK

/-- The valuation subring of the nonarchimedean base absolute value. -/
abbrev decompositionField_baseValuationSubring
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    _root_.ValuationSubring K :=
  absoluteValueValuationSubring vK hv

/-- The valuation subring of `w|Z_w`. -/
abbrev decompositionField_decompositionFieldValuationSubring
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    _root_.ValuationSubring (absoluteValueDecompositionField K w.val) :=
  absoluteValueValuationSubring
    (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.val
      (absoluteValueDecompositionField K w.val))
    (decompositionField_decompositionField_nonarchimedean vK w hv)

/-- The canonical local homomorphism between the two valuation subrings in
the decomposition-field extension comparison. -/
def decompositionField_decompositionField_integerMap
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    decompositionField_baseValuationSubring vK hv →+*
      decompositionField_decompositionFieldValuationSubring vK w hv := by
  let Z := absoluteValueDecompositionField K w.val
  let AK := decompositionField_baseValuationSubring vK hv
  let AZ := decompositionField_decompositionFieldValuationSubring vK w hv
  apply RingHom.codRestrict ((algebraMap K Z).comp AK.subtype) AZ
  intro x
  rw [mem_absoluteValueValuationSubring_iff]
  change w.val (algebraMap Z L (algebraMap K Z x)) ≤ 1
  rw [← IsScalarTower.algebraMap_apply K Z L, w.property]
  exact (mem_absoluteValueValuationSubring_iff
    vK hv x).mp x.property

omit [IsGalois K L] in
@[simp] theorem decompositionField_decompositionField_integerMap_apply
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK)
    (x : decompositionField_baseValuationSubring vK hv) :
    ((decompositionField_decompositionField_integerMap vK w hv x :
        decompositionField_decompositionFieldValuationSubring vK w hv) :
      absoluteValueDecompositionField K w.val) =
      algebraMap K (absoluteValueDecompositionField K w.val) (x : K) :=
  rfl

/-- The valuation-ring map in the decomposition-field extension comparison is local. -/
instance decompositionField_decompositionField_integerMap_isLocalHom
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    IsLocalHom (decompositionField_decompositionField_integerMap vK w hv) where
  map_nonunit x hx := by
    rw [← IsLocalRing.notMem_maximalIdeal] at hx ⊢
    intro hxmax
    apply hx
    have hxabs : vK (x : K) < 1 :=
      (absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
        vK hv x).mp hxmax
    rw [absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one]
    rw [decompositionField_decompositionField_integerMap_apply]
    change w.val (algebraMap
      (absoluteValueDecompositionField K w.val) L
      (algebraMap K (absoluteValueDecompositionField K w.val) (x : K))) < 1
    rw [← IsScalarTower.algebraMap_apply K
      (absoluteValueDecompositionField K w.val) L, w.property]
    exact hxabs

/-- The induced canonical map of actual residue fields. -/
def decompositionField_decompositionField_residueMap
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    IsLocalRing.ResidueField (decompositionField_baseValuationSubring vK hv) →+*
      IsLocalRing.ResidueField
        (decompositionField_decompositionFieldValuationSubring vK w hv) :=
  IsLocalRing.ResidueField.map
    (decompositionField_decompositionField_integerMap vK w hv)

include hvK

/-- The canonical residue-field map in the decomposition-field extension comparison is surjective.
The proof chooses a representative in `K_v`, then approximates
it modulo the maximal ideal by an element of `K`. -/
theorem decompositionField_decompositionField_residueMap_surjective
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    Function.Surjective
      (decompositionField_decompositionField_residueMap vK w hv) := by
  let Z := absoluteValueDecompositionField K w.val
  let AK := decompositionField_baseValuationSubring vK hv
  let AZ := decompositionField_decompositionFieldValuationSubring vK w hv
  let f := decompositionField_decompositionField_integerMap vK w hv
  let aK := AbsoluteValue.completionAbsoluteValue vK
  let aE := AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.val w.property
  let vId : AbsoluteValueExtension vK K := ⟨vK, fun _ => rfl⟩
  intro q
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective q
  have hzmem : ((z : Z) : L) ∈ Z.toSubfield := (z : Z).property
  rw [← decompositionField_decompositionField_eq_completionImage_comap
    vK hvK w] at hzmem
  rcases hzmem with ⟨y, hy⟩
  have hzle :
      (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.val Z)
        (z : Z) ≤ 1 :=
    (mem_absoluteValueValuationSubring_iff
      _ (decompositionField_decompositionField_nonarchimedean vK w hv) _).mp
        z.property
  have hyle : aK y ≤ 1 := by
    calc
      aK y = aE (algebraMap vK.Completion (localization vK w) y) :=
        (AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.val w.property y).symm
      _ = aE (toLocalization vK w ((z : Z) : L)) := by rw [hy]
      _ = w.val ((z : Z) : L) :=
        AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.val w.property
          _
      _ ≤ 1 := hzle
  obtain ⟨x, hx⟩ :=
    (AbsoluteValue.denseRange_toCompletion vId.val).exists_dist_lt
      y (show (0 : ℝ) < 1 by norm_num)
  have hclose : aK (y - algebraMap K vK.Completion x) < 1 := by
    change ‖y - AbsoluteValue.toCompletion vId.val x‖ < 1
    simpa only [dist_eq_norm] using hx
  have hstrong : LubinTate.Valuations.StrongTriangle aK :=
    LubinTate.Valuations.strong_triangle_of_nonarchimedean aK
      (decompositionField_completion_nonarchimedean vK hv)
  have hxle : aK (algebraMap K vK.Completion x) ≤ 1 := by
    calc
      aK (algebraMap K vK.Completion x) =
          aK (y + -(y - algebraMap K vK.Completion x)) := by
        congr 1
        ring
      _ ≤ max (aK y) (aK (-(y - algebraMap K vK.Completion x))) :=
        hstrong _ _
      _ = max (aK y) (aK (y - algebraMap K vK.Completion x)) := by
        rw [AbsoluteValue.map_neg]
      _ ≤ 1 := max_le hyle hclose.le
  have hxbase : vK x ≤ 1 := by
    rw [← AbsoluteValue.completionAbsoluteValue_coe vK x]
    exact hxle
  let xA : AK :=
    ⟨x, (mem_absoluteValueValuationSubring_iff
      vK hv x).mpr hxbase⟩
  refine ⟨IsLocalRing.residue AK xA, ?_⟩
  change IsLocalRing.ResidueField.map f (IsLocalRing.residue AK xA) =
    IsLocalRing.residue AZ z
  rw [IsLocalRing.ResidueField.map_residue]
  rw [(open ValuationTheory.DiscreteValuationField.ResidueField in
    residue_eq_residue_iff_sub_mem_maximalIdeal)]
  rw [absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one]
  calc
    (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.val Z)
        (((f xA : AZ) : Z) - (z : Z)) =
      aE (toLocalization vK w
        ((((f xA : AZ) : Z) - (z : Z) : Z) : L)) :=
        (AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.val
          w.property _).symm
    _ = aE (algebraMap vK.Completion (localization vK w)
        (algebraMap K vK.Completion x - y)) := by
      congr 1
      rw [map_sub (algebraMap vK.Completion (localization vK w))]
      dsimp [f]
      dsimp [xA]
      rw [map_sub, AbsoluteValue.toAlgebraicLocalization_algebraMap, ← hy]
    _ = aK (algebraMap K vK.Completion x - y) :=
      AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.val w.property _
    _ = aK (y - algebraMap K vK.Completion x) := by
      rw [← AbsoluteValue.map_neg]
      congr 1
      ring
    _ < 1 := hclose

/-- The decomposition-field extension comparison, residue-field form: the canonical residue map
is an
isomorphism of the actual residue fields. -/
def decompositionField_decompositionField_residueFieldEquiv
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    IsLocalRing.ResidueField (decompositionField_baseValuationSubring vK hv) ≃+*
      IsLocalRing.ResidueField
        (decompositionField_decompositionFieldValuationSubring vK w hv) :=
  ValuationTheory.DiscreteValuationField.ResidueField.ringEquivOfSurjective
    (decompositionField_decompositionField_integerMap vK w hv)
    (decompositionField_decompositionField_residueMap_surjective vK hvK w hv)

@[simp] theorem decompositionField_decompositionField_residueFieldEquiv_apply
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK)
    (x : IsLocalRing.ResidueField
      (decompositionField_baseValuationSubring vK hv)) :
    decompositionField_decompositionField_residueFieldEquiv vK hvK w hv x =
      decompositionField_decompositionField_residueMap vK w hv x :=
  rfl

omit hvK

end LocalizationGalois

end HilbertRamification
