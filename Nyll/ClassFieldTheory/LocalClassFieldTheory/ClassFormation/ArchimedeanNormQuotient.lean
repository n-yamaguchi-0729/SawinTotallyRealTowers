/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.NormUnitsBaseChange
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.ArchimedeanHilbert90
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Adele.InfinitePlaceTensorBlock
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.NumberField.Completion.Ramification
public import Mathlib.RingTheory.Complex
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldLocalization
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Theory.AbsoluteValues

/-!
# The real/complex norm quotient

At a ramified infinite place the local extension is `ℂ/ℝ`.  Its norm
subgroup consists exactly of the positive real units, so the sign map
identifies the norm quotient with `ℤˣ`, a group of order two.
-/



@[expose] public section

open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

noncomputable section

namespace LocalClassFieldTheory

universe u v w z

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open NumberField

section NormComparisons

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- An infinite place above another one, written in the absolute-value
extension format used by the algebraic-localization API. -/
def infinitePlaceAbsoluteValueExtension
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    AbsoluteValueExtension v.val L :=
  ⟨w.val, fun x =>
    congrArg
      (fun q : InfinitePlace K => q.val x) hw⟩

/-- The underlying absolute-value completion of a real infinite place
is the real numbers. -/
def absoluteCompletionRingEquivReal
    (v : InfinitePlace K) (hv : v.IsReal) :
    v.val.Completion ≃+* ℝ :=
  InfinitePlace.Completion.ringEquivRealOfIsReal hv

/-- The underlying absolute-value completion of a complex infinite
place is the complex numbers. -/
def absoluteCompletionRingEquivComplex
    (v : InfinitePlace K) (hv : v.IsComplex) :
    v.val.Completion ≃+* ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex hv

omit [NumberField K] [NumberField L] [FiniteDimensional K L]
    [IsGalois K L] in
/-- For an infinite place, the absolute-value decomposition
group is the ordinary Galois stabilizer of that place. -/
theorem absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer
    (w : InfinitePlace L) :
    absoluteValueDecompositionGroup K w.val =
      MulAction.stabilizer (L ≃ₐ[K] L) w := by
  ext σ
  constructor
  · intro hσ
    have hσi :
        σ⁻¹ ∈ absoluteValueDecompositionGroup K w.val :=
      (absoluteValueDecompositionGroup K w.val).inv_mem hσ
    rw [mem_absoluteValueDecompositionGroup_iff_equivalent,
      LubinTate.Valuations.equivalentAbsoluteValues_iff_isEquiv] at hσi
    rw [MulAction.mem_stabilizer_iff]
    apply
      (InfinitePlace.eq_iff_isEquiv
        (w := σ • w) (v := w)).2
    exact hσi
  · intro hσ
    rw [MulAction.mem_stabilizer_iff] at hσ
    have hσi :
        σ⁻¹ ∈ absoluteValueDecompositionGroup K w.val := by
      rw [mem_absoluteValueDecompositionGroup_iff_equivalent,
        LubinTate.Valuations.equivalentAbsoluteValues_iff_isEquiv]
      exact
        (InfinitePlace.eq_iff_isEquiv
          (w := σ • w) (v := w)).1 hσ
    simpa using
      (absoluteValueDecompositionGroup K w.val).inv_mem hσi

/-- Compatibility of a square of ring equivalences is symmetric. -/
theorem ringEquiv_compat_symm
    {K : Type u} {L : Type v} {K' : Type w} {L' : Type z}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L)) :
    RingHom.comp (algebraMap K L) eK.symm =
      RingHom.comp eL.symm (algebraMap K' L') := by
  ext x
  apply eL.injective
  have hx := DFunLike.congr_fun he (eK.symm x)
  simpa using hx.symm

/-- A compatible pair of field equivalences induces a map of norm
quotients. -/
def normQuotientMapOfRingEquiv
    {K : Type u} {L : Type v} {K' : Type w} {L' : Type z}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L)) :
    NormQuotient K L →* NormQuotient K' L' :=
  normQuotientLift
    ((normClass K' L').comp
      (Units.mapEquiv eK.toMulEquiv).toMonoidHom)
    (by
      rintro x ⟨y, rfl⟩
      rw [MonoidHom.mem_ker]
      change
        normClass K' L'
          (Units.mapEquiv eK.toMulEquiv
            (normUnits K L y)) = 1
      rw [normUnits_map_ringEquiv eK eL he]
      exact mk_normUnits_eq_one K' L'
        (Units.mapEquiv eL.toMulEquiv y))

/-- Transporting a norm class through compatible field equivalences agrees
with transporting its representative unit. -/
@[simp]
theorem normQuotientMapOfRingEquiv_normClass
    {K : Type u} {L : Type v} {K' : Type w} {L' : Type z}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L))
    (x : Kˣ) :
    normQuotientMapOfRingEquiv eK eL he
        (normClass K L x) =
      normClass K' L'
        (Units.mapEquiv eK.toMulEquiv x) :=
  normQuotientLift_normClass _ _ x

/-- Norm quotients are invariant under compatible equivalences of the
base and extension fields. -/
def normQuotientEquivOfRingEquiv
    {K : Type u} {L : Type v} {K' : Type w} {L' : Type z}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L)) :
    NormQuotient K L ≃* NormQuotient K' L' where
  toFun := normQuotientMapOfRingEquiv eK eL he
  invFun :=
    normQuotientMapOfRingEquiv eK.symm eL.symm
      (ringEquiv_compat_symm eK eL he)
  left_inv q := by
    refine NormQuotient.inductionOn
      (motive := fun q =>
        normQuotientMapOfRingEquiv eK.symm eL.symm
            (ringEquiv_compat_symm eK eL he)
            (normQuotientMapOfRingEquiv eK eL he q) =
          q)
      q ?_
    intro x
    rw [normQuotientMapOfRingEquiv_normClass,
      normQuotientMapOfRingEquiv_normClass]
    congr 1
    exact (Units.mapEquiv eK.toMulEquiv).symm_apply_apply x
  right_inv q := by
    refine NormQuotient.inductionOn
      (motive := fun q =>
        normQuotientMapOfRingEquiv eK eL he
            (normQuotientMapOfRingEquiv eK.symm eL.symm
              (ringEquiv_compat_symm eK eL he) q) =
          q)
      q ?_
    intro x
    rw [normQuotientMapOfRingEquiv_normClass,
      normQuotientMapOfRingEquiv_normClass]
    congr 1
    exact (Units.mapEquiv eK.toMulEquiv).apply_symm_apply x
  map_mul' := fun x y =>
    map_mul (normQuotientMapOfRingEquiv eK eL he) x y

/-- A one-element acting group has trivial degree-zero Herbrand
cohomology. -/
theorem herbrandH0_card_eq_one_of_group_card_eq_one
    {G A : Type*}
    [Group G] [Fintype G]
    [CommGroup A] [MulDistribMulAction G A]
    (hG : Nat.card G = 1) :
    Nat.card (HerbrandH0 G A) = 1 := by
  let : Subsingleton G :=
    (Nat.card_eq_one_iff_unique.mp hG).1
  let : Subsingleton (HerbrandH0 G A) :=
    herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup
      (G := G) (A := A) (by
        intro a ha
        refine ⟨a, ?_⟩
        rw [tateNormHom_apply]
        unfold tateNorm
        classical
        have huniv : (Finset.univ : Finset G) = {1} := by
          ext g
          simp only [Subsingleton.elim g 1, Finset.mem_univ, Finset.mem_singleton]
        rw [huniv]
        simp only [Finset.prod_singleton, one_smul])
  exact Nat.card_unique

/-- At a complex place above a real place, the completion norm quotient
is the concrete quotient for `ℂ/ℝ`. -/
def infiniteCompletionNormQuotientEquivRealComplex
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hv : v.IsReal) (hwc : w.IsComplex) :
    let _ : w.val.LiesOver v.val :=
      ⟨congrArg (fun q : InfinitePlace K => q.val) hw⟩
    let _ : Algebra v.Completion w.Completion :=
      AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    NormQuotient v.Completion w.Completion ≃*
      NormQuotient ℝ ℂ := by
  intro placeLiesOver completionAlgebra
  have :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding w)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      w hv
  exact
    normQuotientEquivOfRingEquiv
      (InfinitePlace.Completion.ringEquivRealOfIsReal hv)
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc)
      (by
        apply RingHom.ext
        intro x
        change (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x : ℂ) =
          InfinitePlace.Completion.extensionEmbedding w
            (algebraMap v.Completion w.Completion x)
        rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply]
        exact (NumberField.ComplexEmbedding.LiesOver.over_apply
          (InfinitePlace.Completion.extensionEmbedding w)
          (InfinitePlace.Completion.extensionEmbedding v)).symm)

/-- The algebraic localization used in the local cohomology block is
canonically the whole absolute-value completion, also at an infinite
place. -/
def localizedCompletionNormQuotientEquivAbsoluteCompletions
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    let hL :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) u.val
    let : SMul K u.val.Completion := hL.toSMul
    let : Algebra v.val.Completion u.val.Completion :=
      AbsoluteValue.completionAlgebra v.val u.val u.property
    let : Algebra v.val.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra v.val w.val
        (infinitePlaceAbsoluteValueExtension v w hw).property
    NormQuotient v.val.Completion
        (LocalizedCompletion v.val u) ≃*
      NormQuotient v.val.Completion w.val.Completion := by
  intro u hL sharedOwner3 sharedOwner4 sharedOwner5
  let eLAlg :
      LocalizedCompletion v.val u ≃ₐ[v.val.Completion]
        w.val.Completion :=
    localizedCompletionEquivCompletion
      v.val v.isNontrivial u
  let eL : LocalizedCompletion v.val u ≃+* w.val.Completion :=
    eLAlg.toRingEquiv
  exact
    normQuotientEquivOfRingEquiv
      (RingEquiv.refl v.val.Completion) eL
      (by
        ext x
        exact eLAlg.commutes x)

/-- Written using the underlying absolute-value completions, the norm
quotient at a complex place above a real place is again the concrete
quotient for `ℂ/ℝ`. -/
def absoluteCompletionNormQuotientEquivRealComplex
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hv : v.IsReal) (hwc : w.IsComplex) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    let hL :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) u.val
    let : SMul K u.val.Completion := hL.toSMul
    let : Algebra v.val.Completion u.val.Completion :=
      AbsoluteValue.completionAlgebra v.val u.val u.property
    let : Algebra v.val.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra v.val w.val
        (infinitePlaceAbsoluteValueExtension v w hw).property
    NormQuotient v.val.Completion w.val.Completion ≃*
      NormQuotient ℝ ℂ := by
  intro u hL sharedOwner3 sharedOwner4 sharedOwner5
  letI : w.val.LiesOver v.val :=
    ⟨congrArg (fun q : InfinitePlace K => q.val) hw⟩
  have hEmbedding :
      w.embedding.comp (algebraMap K L) =
        v.embedding :=
    (InfinitePlace.LiesOver.embedding_liesOver_of_isReal
      w hv).over
  have hCompletionEmbedding (x : v.val.Completion) :
      InfinitePlace.Completion.extensionEmbedding w
          (AbsoluteValue.completionMap v.val w.val
            (infinitePlaceAbsoluteValueExtension v w hw).property x) =
        InfinitePlace.Completion.extensionEmbedding v x := by
    refine AbsoluteValue.Completion.induction_on x ?_ ?_
    · exact isClosed_eq
        ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
          (AbsoluteValue.completionMap_isometry v.val w.val
            (infinitePlaceAbsoluteValueExtension v w hw).property).continuous)
        (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous
    · intro y
      have hy : (y : v.val.Completion) = algebraMap K v.val.Completion (WithAbs.equiv v.val y) := by
        rw [← AbsoluteValue.toCompletion_eq_algebraMap, AbsoluteValue.toCompletion_apply,
          RingEquiv.symm_apply_apply]
      have hmap := (congrArg (AbsoluteValue.completionMap v.val w.val
        (infinitePlaceAbsoluteValueExtension v w hw).property) hy).trans
        (AbsoluteValue.completionMap_coe v.val w.val
          (infinitePlaceAbsoluteValueExtension v w hw).property
          (WithAbs.equiv v.val y))
      rw [hmap, AbsoluteValue.toCompletion_apply, InfinitePlace.Completion.extensionEmbedding_coe w,
        InfinitePlace.Completion.extensionEmbedding_coe v]
      exact (congrArg w.embedding ((WithAbs.equiv w.val).apply_symm_apply
        (algebraMap K L (WithAbs.equiv v.val y)))).trans
        (DFunLike.congr_fun hEmbedding (WithAbs.equiv v.val y))
  exact normQuotientEquivOfRingEquiv
    (absoluteCompletionRingEquivReal v hv) (absoluteCompletionRingEquivComplex w hwc) (by
      ext x
      exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv x).trans
        (hCompletionEmbedding x).symm)

/-- The sign of a nonzero real number, regarded as an integral unit. -/
def realUnitsSign : ℝˣ →* ℤˣ :=
  Units.map
    ((SignType.castHom (α := ℤ)).comp
      (signHom (α := ℝ)))

/-- Coercing `realUnitsSign x` to an integer recovers the usual sign of
the underlying nonzero real number. -/
@[simp]
theorem realUnitsSign_coe (x : ℝˣ) :
    ((realUnitsSign x : ℤˣ) : ℤ) =
      (SignType.sign (x : ℝ) : ℤ) :=
  rfl

/-- Both integral signs occur. -/
theorem realUnitsSign_surjective :
    Function.Surjective realUnitsSign := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one realUnitsSign⟩
  · refine ⟨-1, Units.ext ?_⟩
    change (SignType.sign (-1 : ℝ) : ℤ) = -1
    rw [sign_neg (neg_lt_zero.mpr zero_lt_one), SignType.coe_neg, SignType.coe_one]

/-- A nonzero real unit has trivial sign precisely when it is positive. -/
@[simp]
theorem mem_realUnitsSign_ker_iff (x : ℝˣ) :
    x ∈ realUnitsSign.ker ↔ 0 < (x : ℝ) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx
    have hxv := congrArg Units.val hx
    have hs : SignType.sign (x : ℝ) = 1 := by
      change (SignType.sign (x : ℝ) : ℤ) = 1 at hxv
      revert hxv
      cases SignType.sign (x : ℝ) <;> decide
    exact sign_eq_one_iff.mp hs
  · intro hx
    apply Units.ext
    rw [realUnitsSign_coe, sign_pos hx, SignType.coe_one, Units.val_one]

/-- The sign homomorphism is continuous for the native topology on
real units and the discrete topology on `ℤˣ`. -/
@[fun_prop]
theorem realUnitsSign_continuous :
    Continuous realUnitsSign := by
  apply continuous_of_continuousAt_one _
  rw [continuousAt_def, map_one]
  intro V hV
  have hposOpen :
      IsOpen {x : ℝˣ | 0 < (x : ℝ)} :=
    isOpen_Ioi.preimage Units.continuous_val
  have hposOne :
      (1 : ℝˣ) ∈ {x : ℝˣ | 0 < (x : ℝ)} := by
    norm_num
  apply Filter.mem_of_superset (hposOpen.mem_nhds hposOne)
  intro x hx
  have hsign : realUnitsSign x = 1 :=
    MonoidHom.mem_ker.mp
      ((mem_realUnitsSign_ker_iff x).2 hx)
  change realUnitsSign x ∈ V
  rw [hsign]
  exact mem_of_mem_nhds hV

/-- The norms from `ℂˣ` are precisely the positive real units. -/
theorem realUnitsSign_ker_eq_complexNormSubgroup :
    realUnitsSign.ker = localNormSubgroup ℝ ℂ := by
  ext x
  rw [mem_realUnitsSign_ker_iff]
  change 0 < (x : ℝ) ↔
    ∃ u : ℂˣ, normUnits ℝ ℂ u = x
  constructor
  · intro hx
    let z : ℂ :=
      (Real.sqrt (x : ℝ) : ℝ)
    have hz : z ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr
        (ne_of_gt (Real.sqrt_pos.2 hx))
    let u : ℂˣ := Units.mk0 z hz
    refine ⟨u, ?_⟩
    apply Units.ext
    change Algebra.norm ℝ (u : ℂ) = (x : ℝ)
    rw [Algebra.norm_complex_apply]
    simpa [u, z, Complex.normSq_ofReal] using
      Real.mul_self_sqrt hx.le
  · rintro ⟨u, rfl⟩
    change 0 < Algebra.norm ℝ (u : ℂ)
    rw [Algebra.norm_complex_apply, Complex.normSq_pos]
    exact Units.ne_zero u

/-- The norm quotient for `ℂ/ℝ` is the two-element sign group. -/
def realComplexNormQuotientEquivSign :
    NormQuotient ℝ ℂ ≃* ℤˣ :=
  normQuotientEquivOfSurjective
    realUnitsSign
    realUnitsSign_surjective
    realUnitsSign_ker_eq_complexNormSubgroup

/-- The real/complex norm quotient is finite via its equivalence with
the integral sign group. -/
noncomputable instance realComplexNormQuotientFinite :
    Finite (NormQuotient ℝ ℂ) :=
  Finite.of_equiv ℤˣ
    realComplexNormQuotientEquivSign.symm.toEquiv

/-- The real/complex local norm quotient has order two. -/
theorem realComplexNormQuotient_card_eq_two :
    Nat.card (NormQuotient ℝ ℂ) = 2 := by
  rw [Nat.card_congr realComplexNormQuotientEquivSign.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_units_int]

end NormComparisons

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [NumberField L] in
omit [NumberField L] in
open scoped Classical in
/-- The degree-zero local Herbrand group at an infinite place has
cardinality equal to the archimedean local degree: one at an
unramified place and two at a ramified real-to-complex place. -/
theorem infinitePlaceLocalHerbrandH0_card_eq_localDegree
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    let hL :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) u.val
    let : SMul K u.val.Completion := hL.toSMul
    let : Algebra v.val.Completion u.val.Completion :=
      AbsoluteValue.completionAlgebra v.val u.val u.property
    let := localizedCompletionGlobalAlgebra v.val u
    let := localizedCompletionIsScalarTower v.val u
    let : FiniteDimensional v.val.Completion
        (LocalizedCompletion v.val u) :=
      localizedCompletionModuleFinite v.val v.isNontrivial u
    let : IsGalois v.val.Completion
        (LocalizedCompletion v.val u) :=
      HilbertRamification.algebraicLocalization_isGalois v.val u
    let : Fintype (absoluteValueDecompositionGroup K w.val) :=
      Fintype.ofFinite _
    let : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.val)
        (LocalizedCompletion v.val u)ˣ :=
      decompositionGroupLocalUnitsAction
        v.val v.isNontrivial u
    Nat.card
        (HerbrandH0
          (absoluteValueDecompositionGroup K w.val)
          (LocalizedCompletion v.val u)ˣ) =
      if w.IsUnramified K then 1 else 2 := by
  intro u hL sharedOwner3 sharedOwner4 sharedOwner5 sharedOwner6 sharedOwner7 sharedOwner8
    sharedOwner9 sharedOwner10
  by_cases hUnramified : w.IsUnramified K
  · rw [ite_eq_left hUnramified]
    apply herbrandH0_card_eq_one_of_group_card_eq_one
    rw [absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer w,
      InfinitePlace.card_stabilizer, ite_eq_left hUnramified]
  · rw [ite_eq_right hUnramified]
    have hRamified : w.IsRamified K := hUnramified
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hRamified.isReal
    have hwComplex : w.IsComplex :=
      hRamified.isComplex
    let eH0 :=
      localHerbrandH0EquivNormQuotient
        v.val v.isNontrivial u
    let eCompletion :=
      localizedCompletionNormQuotientEquivAbsoluteCompletions
        v w hw
    let eRealComplex :=
      absoluteCompletionNormQuotientEquivRealComplex
        v w hw hvReal hwComplex
    calc
      Nat.card
          (HerbrandH0
            (absoluteValueDecompositionGroup K w.val)
            (LocalizedCompletion v.val u)ˣ) =
          Nat.card (NormQuotient ℝ ℂ) :=
        Nat.card_congr
          (eH0.trans
            (eCompletion.trans eRealComplex)).toEquiv
      _ = 2 := realComplexNormQuotient_card_eq_two

omit [NumberField L] in
open scoped Classical in
/-- Complete archimedean local class-field axiom, in the exact form
used in the relative-idele Herbrand quotient: Hilbert 90 gives
`#H⁻¹ = 1`, while the norm quotient gives the local degree in `H⁰`. -/
theorem infinitePlaceLocalClassAxiom_cards
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    let hL :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) u.val
    let : SMul K u.val.Completion := hL.toSMul
    let : Algebra v.val.Completion u.val.Completion :=
      AbsoluteValue.completionAlgebra v.val u.val u.property
    let := localizedCompletionGlobalAlgebra v.val u
    let := localizedCompletionIsScalarTower v.val u
    let : FiniteDimensional v.val.Completion
        (LocalizedCompletion v.val u) :=
      localizedCompletionModuleFinite v.val v.isNontrivial u
    let : IsGalois v.val.Completion
        (LocalizedCompletion v.val u) :=
      HilbertRamification.algebraicLocalization_isGalois v.val u
    let : Fintype (absoluteValueDecompositionGroup K w.val) :=
      Fintype.ofFinite _
    let : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.val)
        (LocalizedCompletion v.val u)ˣ :=
      decompositionGroupLocalUnitsAction
        v.val v.isNontrivial u
    Nat.card
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K w.val)
          (LocalizedCompletion v.val u)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K w.val)
            σ hgen)) = 1 ∧
      Nat.card
          (HerbrandH0
            (absoluteValueDecompositionGroup K w.val)
            (LocalizedCompletion v.val u)ˣ) =
        if w.IsUnramified K then 1 else 2 := by
  intro u hL sharedOwner3 sharedOwner4 sharedOwner5 sharedOwner6 sharedOwner7 sharedOwner8
    sharedOwner9 sharedOwner10
  exact
    ⟨localHerbrandHMinusOne_card_eq_one_of_absoluteValue
        v.val v.isNontrivial u σ hgen,
      infinitePlaceLocalHerbrandH0_card_eq_localDegree
        v w hw⟩

omit [NumberField L] in
/-- Finiteness of the archimedean degree-zero local Herbrand group,
deduced from its explicit nonzero cardinality. -/
theorem infinitePlaceLocalHerbrandH0Finite
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI : Fintype (absoluteValueDecompositionGroup K w.val) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.val)
        (LocalizedCompletion v.val u)ˣ :=
      decompositionGroupLocalUnitsAction
        v.val v.isNontrivial u
    Finite
      (HerbrandH0
        (absoluteValueDecompositionGroup K w.val)
        (LocalizedCompletion v.val u)ˣ) := by
  intro u
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.val
  let : SMul K u.val.Completion := hL.toSMul
  let : Algebra v.val.Completion u.val.Completion :=
    AbsoluteValue.completionAlgebra v.val u.val u.property
  let := localizedCompletionGlobalAlgebra v.val u
  let := localizedCompletionIsScalarTower v.val u
  let : FiniteDimensional v.val.Completion
      (LocalizedCompletion v.val u) :=
    localizedCompletionModuleFinite v.val v.isNontrivial u
  let : IsGalois v.val.Completion
      (LocalizedCompletion v.val u) :=
    HilbertRamification.algebraicLocalization_isGalois v.val u
  let : Fintype (absoluteValueDecompositionGroup K w.val) :=
    Fintype.ofFinite _
  let : MulDistribMulAction
      (absoluteValueDecompositionGroup K w.val)
      (LocalizedCompletion v.val u)ˣ :=
    decompositionGroupLocalUnitsAction
      v.val v.isNontrivial u
  change
    Finite
      (HerbrandH0
        (absoluteValueDecompositionGroup K w.val)
        (LocalizedCompletion v.val u)ˣ)
  by_cases hUnramified : w.IsUnramified K
  · have hGroup :
        Nat.card (absoluteValueDecompositionGroup K w.val) = 1 := by
      rw [absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer w,
        InfinitePlace.card_stabilizer, ite_eq_left hUnramified]
    let : Subsingleton (absoluteValueDecompositionGroup K w.val) :=
      (Nat.card_eq_one_iff_unique.mp hGroup).1
    let :
        Subsingleton
          (HerbrandH0
            (absoluteValueDecompositionGroup K w.val)
            (LocalizedCompletion v.val u)ˣ) :=
      herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup
        (G := absoluteValueDecompositionGroup K w.val)
        (A := (LocalizedCompletion v.val u)ˣ) (by
          intro a ha
          refine ⟨a, ?_⟩
          rw [tateNormHom_apply]
          unfold tateNorm
          classical
          have huniv :
              (Finset.univ :
                Finset (absoluteValueDecompositionGroup K w.val)) =
                {1} := by
            ext g
            simp only [Subsingleton.elim g 1, Finset.mem_univ, Finset.mem_singleton]
          rw [huniv]
          simp only [Finset.prod_singleton, one_smul])
    exact
      Finite.of_injective
        (fun _ :
          HerbrandH0
            (absoluteValueDecompositionGroup K w.val)
            (LocalizedCompletion v.val u)ˣ => false)
        (fun x y _ => Subsingleton.elim x y)
  · have hRamified : w.IsRamified K := hUnramified
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hRamified.isReal
    have hwComplex : w.IsComplex :=
      hRamified.isComplex
    let eH0 :=
      localHerbrandH0EquivNormQuotient
        v.val v.isNontrivial u
    let eCompletion :=
      localizedCompletionNormQuotientEquivAbsoluteCompletions
        v w hw
    let eRealComplex :=
      absoluteCompletionNormQuotientEquivRealComplex
        v w hw hvReal hwComplex
    exact
      Finite.of_equiv
        (NormQuotient ℝ ℂ)
        (eH0.trans
          (eCompletion.trans eRealComplex)).symm.toEquiv

omit [NumberField K] [NumberField L] in
/-- Finiteness of the archimedean degree-minus-one local Herbrand
group. -/
theorem infinitePlaceLocalHerbrandHMinusOneFinite
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI : Fintype (absoluteValueDecompositionGroup K w.val) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.val)
        (LocalizedCompletion v.val u)ˣ :=
      decompositionGroupLocalUnitsAction
        v.val v.isNontrivial u
    Finite
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup K w.val)
        (LocalizedCompletion v.val u)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K w.val)
          σ hgen)) := by
  intro u
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.val
  let : SMul K u.val.Completion := hL.toSMul
  let : Algebra v.val.Completion u.val.Completion :=
    AbsoluteValue.completionAlgebra v.val u.val u.property
  let := localizedCompletionGlobalAlgebra v.val u
  let := localizedCompletionIsScalarTower v.val u
  let : FiniteDimensional v.val.Completion
      (LocalizedCompletion v.val u) :=
    localizedCompletionModuleFinite v.val v.isNontrivial u
  let : IsGalois v.val.Completion
      (LocalizedCompletion v.val u) :=
    HilbertRamification.algebraicLocalization_isGalois v.val u
  let : Fintype (absoluteValueDecompositionGroup K w.val) :=
    Fintype.ofFinite _
  let : MulDistribMulAction
      (absoluteValueDecompositionGroup K w.val)
      (LocalizedCompletion v.val u)ˣ :=
    decompositionGroupLocalUnitsAction
      v.val v.isNontrivial u
  change
    Finite
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup K w.val)
        (LocalizedCompletion v.val u)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K w.val)
          σ hgen))
  let :
      Subsingleton
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K w.val)
          (LocalizedCompletion v.val u)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K w.val)
            σ hgen)) :=
    localHerbrandHMinusOne_subsingleton
      v.val v.isNontrivial u σ hgen
  exact
    Finite.of_injective
      (fun _ => false)
      (fun x y _ => Subsingleton.elim x y)

end LocalClassFieldTheory
