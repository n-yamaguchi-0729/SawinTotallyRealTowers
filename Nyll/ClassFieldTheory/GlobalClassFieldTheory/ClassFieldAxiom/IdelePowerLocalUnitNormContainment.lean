/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitLocalPowerMap
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdelePowerLocalUnitSubgroup
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.KummerLocalNormContainment
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Cohomology.IdeleClassHerbrandSupportedFinal
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Norm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalNorm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Basic
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.Herbrand
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.BaseChange
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.ClassGroup
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SPlaces
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SufficientlyLarge
public import Nyll.ClassFieldTheory.KummerTheory.Concrete.SimpleExtensionLocalBehavior
public import Nyll.GaloisCohomology.Kummer.Concrete.SimpleExtension

/-!
# Norm containment for idele power-local-unit subgroups

This module packages the finite-place local norm conditions and proves the
global norm containment and principal-intersection identity used in the
idele-class norm-index argument.
-/



@[expose] public section

open scoped NumberField NNReal IsMulCommutative
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open KummerTheory
open LocalFieldTheory

noncomputable section

universe u v

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type*} [Field K] [NumberField K]

/-- Ideles whose components at the finite places of `S` are local norms
from the chosen localizations of `L / K`. -/
def finitePlaceLocalNormCondition
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (IdeleGroup K) :=
  ⨅ v : ↥S,
    (_root_.chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v.val).comap
        (IdeleGroup.finiteComponent v.val)

/-- Elementwise form of the finite family of local norm conditions. -/
theorem mem_finitePlaceLocalNormCondition_iff
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : IdeleGroup K) :
    a ∈ finitePlaceLocalNormCondition
        (K := K) (L := L) S ↔
      ∀ v : ↥S,
        IdeleGroup.finiteComponent v.val a ∈
          _root_.chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v.val := by
  exact Subgroup.mem_iInf

/-- At every finite place in `S`, the `n`-power condition defining
`h(S,T)` implies the actual local norm condition for an exponent-`n`
Kummer extension. -/
theorem idelePowerLocalUnitSubgroup_le_finitePlaceLocalNormCondition
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      finitePlaceLocalNormCondition
        (K := K) (L := L) S := by
  intro a ha
  rw [mem_finitePlaceLocalNormCondition_iff]
  intro v
  apply
    nthPowerSubgroup_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) n r eG v.val
  exact
    ((mem_idelePowerLocalUnitSubgroup_iff
      (K := K) n S T a).mp ha).2.1 v.val v.property

open scoped Classical in
/-- The finite components of `h(S,T)` at `S ∪ T` are actual local norms:
at `S` this follows from the exponent-`n` Galois structure, while at `T`
it follows from complete splitting. -/
theorem idelePowerLocalUnitSubgroup_le_unionLocalNormCondition
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT :
      ∀ v, v ∈ T →
        _root_.FinitePlaceSplitsCompletely
          (K := K) (L := L) v) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      finitePlaceLocalNormCondition
        (K := K) (L := L) (S ∪ T) := by
  intro a ha
  rw [mem_finitePlaceLocalNormCondition_iff]
  intro v
  rcases Finset.mem_union.mp v.property with hvS | hvT
  · apply
      nthPowerSubgroup_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) n r eG v.val
    exact
      ((mem_idelePowerLocalUnitSubgroup_iff
        (K := K) n S T a).mp ha).2.1 v.val hvS
  · rw [
      _root_.chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
        (K := K) (L := L) v.val (hT v.val hvT)]
    exact Subgroup.mem_top _

/-- The simultaneous local norm condition at every finite place. -/
def allFinitePlaceLocalNormCondition
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Subgroup (IdeleGroup K) :=
  ⨅ v : HeightOneSpectrum (𝓞 K),
    (_root_.chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v).comap
        (IdeleGroup.finiteComponent v)

open scoped Classical in
/-- Under the concrete splitting and unramifiedness conditions, every finite
component of `h(S,T)` is an actual local norm. -/
theorem idelePowerLocalUnitSubgroup_le_allFinitePlaceLocalNormCondition
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT :
      ∀ v, v ∈ T →
        _root_.FinitePlaceSplitsCompletely
          (K := K) (L := L) v)
    (hAway :
      ∀ v, v ∉ S ∪ T →
        _root_.ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      allFinitePlaceLocalNormCondition
        (K := K) (L := L) := by
  intro a ha
  rw [allFinitePlaceLocalNormCondition]
  apply Subgroup.mem_iInf.mpr
  intro v
  by_cases hv : v ∈ S ∪ T
  · rcases Finset.mem_union.mp hv with hvS | hvT
    · apply
        nthPowerSubgroup_le_chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) n r eG v
      exact
        ((mem_idelePowerLocalUnitSubgroup_iff
          (K := K) n S T a).mp ha).2.1 v hvS
    · rw [
        _root_.chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
          (K := K) (L := L) v (hT v hvT)]
      exact Subgroup.mem_top _
  · apply
      _root_.adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v (hAway v hv)
    exact
      ((mem_idelePowerLocalUnitSubgroup_iff
        (K := K) n S T a).mp ha).2.2 v hv

/-- Every global relative-idele norm satisfies all of the actual
finite-place local norm conditions. -/
theorem relativeIdeleNorm_range_le_allFinitePlaceLocalNormCondition
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    (RelativeIdeleGroup.norm K L).range ≤
      allFinitePlaceLocalNormCondition
        (K := K) (L := L) := by
  rintro a ⟨b, rfl⟩
  rw [allFinitePlaceLocalNormCondition]
  apply Subgroup.mem_iInf.mpr
  intro v
  exact
    _root_.relativeIdeleNorm_finiteComponent_mem_chosenLocalNormSubgroup
      (K := K) (L := L) v b

/-- Use one global S-unit to make the components on T powers without changing the class. -/
private theorem adjust_supported_representative
    {K : Type} [Field K] [NumberField K] (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) (hST : Disjoint S T)
    (hSurj : Function.Surjective (sUnitLocalUnitPowerMap (K := K) n S T hST))
    (u : IdeleGroup K) (hu : u ∈ IdeleGroup.supportedAt (K := K) (S : Set _)) :
    ∃ d : IdeleGroup K, IdeleGroup.toStandardClass K d = IdeleGroup.toStandardClass K u ∧
      d ∈ IdeleGroup.supportedAt (K := K) (S : Set _) ∧
      ∀ w : T, IdeleGroup.finiteComponent w.val d ∈
        (powMonoidHom (n : ℕ) : (w.val.adicCompletion K)ˣ →* (w.val.adicCompletion K)ˣ).range := by
  let U := IdeleGroup.supportedAt (K := K) (S : Set _)
  let unitAt (a : IdeleGroup K) (ha : a ∈ U) (w : T) : (w.val.adicCompletionIntegers K)ˣ :=
    (w.val.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType
      ⟨IdeleGroup.finiteComponent w.val a,
        (IdeleGroup.mem_supportedAt_iff (K := K) (S : Set _) a).mp ha w.val
          (fun h ↦ Finset.disjoint_left.mp hST h w.property)⟩
  let powers (w : T) := (powMonoidHom (n : ℕ) :
    (w.val.adicCompletionIntegers K)ˣ →* (w.val.adicCompletionIntegers K)ˣ).range
  obtain ⟨s, hs⟩ := hSurj (fun w ↦ QuotientGroup.mk' (powers w) (unitAt u hu w))
  let q := IdeleGroup.principalIdele K (s : Kˣ)
  have hq : q ∈ U := (_root_.principalIdele_mem_supportedAt_iff_sUnit
    (L := K) S (s : Kˣ)).2 s.property
  refine ⟨u / q, ?_, U.div_mem hu hq, ?_⟩
  · rw [map_div, show IdeleGroup.toStandardClass K q = 1 from
      IdeleGroup.toStandardClass_principalIdele K (s : Kˣ), div_one]
  intro w
  have hw := congrFun hs w
  change QuotientGroup.mk' (powers w) (unitAt q hq w) =
    QuotientGroup.mk' (powers w) (unitAt u hu w) at hw
  have hpower : unitAt u hu w / unitAt q hq w ∈ powers w :=
    QuotientGroup.eq_iff_div_mem.mp hw.symm
  have toField (a : IdeleGroup K) (ha : a ∈ U) :
      Units.map (algebraMap (w.val.adicCompletionIntegers K)
        (w.val.adicCompletion K)).toMonoidHom (unitAt a ha w) =
      IdeleGroup.finiteComponent w.val a := by
    apply Units.ext
    rfl
  simpa only [map_div, toField] using
    (mem_powMonoidHom_range_adicCompletionIntegers_iff w.val n _).mp hpower


open scoped Classical in
/-- Local norm criteria on S, on T and away from both make the class norm surjective. -/
private theorem classNorm_range_eq_top_of_local_powers
    {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) (hST : Disjoint S T)
    (hSurj : Function.Surjective (sUnitLocalUnitPowerMap (K := K) n S T hST))
    (hLarge : IdeleGroup.supportedAt (K := K) (S : Set _) ⊔ IdeleGroup.principalSubgroup K = ⊤)
    (hSplit : ∀ w ∈ S, _root_.FinitePlaceSplitsCompletely (K := K) (L := M) w)
    (hInfinite : ∀ w : InfinitePlace K, _root_.infiniteTensorNormSubgroup (K := K) (L := M) w = ⊤)
    (hPower : ∀ w : HeightOneSpectrum (𝓞 K),
      (powMonoidHom (n : ℕ) : (w.adicCompletion K)ˣ →* (w.adicCompletion K)ˣ).range ≤
        _root_.chosenFinitePlaceLocalNormSubgroup (K := K) (L := M) w)
    (hAway : ∀ w ∉ S ∪ T, _root_.ChosenFinitePlaceIsUnramified (K := K) (L := M) w) :
    (RelativeIdeleGroup.classNorm K M).range = ⊤ := by
  apply top_unique
  intro c _
  obtain ⟨a, rfl⟩ := IdeleGroup.toStandardClass_surjective K c
  have ha : a ∈ IdeleGroup.supportedAt (K := K) (S : Set _) ⊔ IdeleGroup.principalSubgroup K := by
    rw [hLarge]
    exact Subgroup.mem_top a
  obtain ⟨u, hu, q, hq, rfl⟩ := Subgroup.mem_sup.mp ha
  obtain ⟨d, hd, hsupp, hT⟩ := adjust_supported_representative n S T hST hSurj u hu
  have hnorm : d ∈ (RelativeIdeleGroup.norm K M).range := by
    apply (_root_.mem_relativeIdeleNorm_range_iff_localTensorNorms (K := K) (L := M) d).2
    constructor
    · intro w
      rw [hInfinite w]
      exact Subgroup.mem_top _
    intro w
    rw [_root_.finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup (K := K) (L := M) w]
    by_cases hw : w ∈ S
    · rw [_root_.chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
        (K := K) (L := M) w (hSplit w hw)]
      exact Subgroup.mem_top _
    by_cases ht : w ∈ T
    · exact hPower w (hT ⟨w, ht⟩)
    apply _root_.adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := M) w (hAway w (fun h ↦ (Finset.mem_union.mp h).elim hw ht))
    exact (IdeleGroup.mem_supportedAt_iff (K := K) (S : Set _) d).mp hsupp w hw
  obtain ⟨z, hz⟩ := hnorm
  refine ⟨QuotientGroup.mk' (RelativeIdeleGroup.principalSubgroup K M) z, ?_⟩
  rw [RelativeIdeleGroup.classNorm_mk, hz, hd, IdeleGroup.toStandardClass_eq_iff,
    inv_mul_cancel_left]
  exact hq


/-- If every idele class is a norm from a cyclic extension, a root there descends to K. -/
private theorem power_of_classNorm_range_eq_top
    {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] [IsCyclic (M ≃ₐ[K] M)]
    (n : ℕ+) (b : Kˣ) (beta : Mˣ)
    (hbeta : beta ^ (n : ℕ) = Units.map (algebraMap K M).toMonoidHom b)
    (htop : (RelativeIdeleGroup.classNorm K M).range = ⊤) :
    b ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := M ≃ₐ[K] M)
  have h := Cohomology.finrank_le_ideleClassNorm_index (K := K) (L := M) σ hσ
  rw [htop, Subgroup.index_top] at h
  have hbij : Function.Bijective (algebraMap K M) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (le_antisymm h Module.finrank_pos)
  have hUnits := Units.map_bijective (f := (algebraMap K M).toMonoidHom) hbij
  obtain ⟨x, hx⟩ := hUnits.surjective beta
  refine ⟨x, hUnits.injective ?_⟩
  rw [powMonoidHom_apply, map_pow, hx, hbeta]


open scoped Classical in
/-- Equality between the power/local-unit subgroup and the everywhere-local
norm condition for the Kummer-selected prime set.  Starting from an arbitrary
prescribed finite set `S`, the construction first adjoins a sufficiently large
idelic support and the support of the exponent, then performs the chosen
finite Kummer-radical enlargement before choosing `T`. -/
theorem
    principalIdelePowerLocalUnitSubgroup_eq_sUnitNthPowersInField_sUnitKummerPrimeSet
    {K : Type} [Field K] [NumberField K]
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    let nUnit : Kˣ :=
      Units.mk0 ((n : ℕ) : K) hnK
    let S₀ :=
      (S ∪ IdeleGroup.sufficientlyLargeFiniteSet (K := K)) ∪
        chosenUnitFiniteSupport (K := K) nUnit
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S₀
    let T :=
      sUnitKummerPrimeSet
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S₀
    principalIdelePowerLocalUnitSubgroup (K := K) n S' T =
      sUnitNthPowersInField (K := K) n (S' ∪ T) := by
  intro hnK nUnit S₀ S' T
  classical
  let hST : Disjoint S' T :=
    (sUnitKummerPrimeSet_disjoint_enlargeByFiniteKummerRadicalSupport
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S₀).symm
  change
    principalIdelePowerLocalUnitSubgroup (K := K) n S' T =
      sUnitNthPowersInField (K := K) n (S' ∪ T)
  have hSurj :
      Function.Surjective
        (sUnitLocalUnitPowerMap (K := K) n S' T hST) := by
    simpa only [S', T, hST] using
      sUnitLocalUnitPowerMap_sUnitKummerPrimeSet_surjective
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S₀
  have hCanonical :
      (IdeleGroup.sufficientlyLargeFiniteSet (K := K) :
          Set (HeightOneSpectrum (𝓞 K))) ⊆
        (S₀ : Set (HeightOneSpectrum (𝓞 K))) := by
    intro w hw
    exact
      Finset.mem_union_left _
        (Finset.mem_union_right _ hw)
  have hS₀ :
      IdeleGroup.supportedAt
            (K := K) (S₀ : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    apply top_unique
    rw [
      ← IdeleGroup.supportedAt_sup_principalSubgroup_eq_top
        (K := K)]
    exact
      sup_le_sup
        (IdeleGroup.supportedAt_mono
          (K := K) hCanonical)
        le_rfl
  have hLarge :
      IdeleGroup.supportedAt
            (K := K) (S' : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    simpa only [S'] using
      supportedAt_sup_principalSubgroup_eq_top_of_enlargeByRadicalSupport
        (K := K) (L := E) n hmu S₀ hS₀
  apply le_antisymm
  · intro b hb
    have hbData :=
      (mem_idelePowerLocalUnitSubgroup_iff
        (K := K) n S' T
        (IdeleGroup.principalIdele K b)).mp hb
    have hbSUnit :
        b ∈ SUnitGroup (K := K) (S' ∪ T) :=
      principalIdelePowerLocalUnitSubgroup_le_sUnitGroup
        (K := K) n S' T hb
    let M :=
      KummerTheory.chosenSimpleKummerExtension K n hnK b
    let : FiniteDimensional K M :=
      KummerTheory.chosenSimpleKummerExtension_finiteDimensional
        K n hnK b
    let : IsAbelianGalois K M :=
      KummerTheory.chosenSimpleKummerExtension_isAbelianGalois
        K n hnK hmu b
    let : NumberField M :=
      NumberField.of_module_finite K M
    have hSplitS :
        ∀ w : HeightOneSpectrum (𝓞 K), w ∈ S' →
          _root_.FinitePlaceSplitsCompletely
            (K := K) (L := M) w := by
      intro w hw
      have hbLocal := hbData.2.1 w hw
      have hprincipal :
          IdeleGroup.finiteComponent w
              (IdeleGroup.principalIdele K b) =
            Units.map
              (algebraMap K (w.adicCompletion K)).toMonoidHom b := by
        apply Units.ext
        rfl
      rw [hprincipal] at hbLocal
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_finitePlaceSplitsCompletely_of_mem_nthPowerSubgroup
          (K := K) n hnK hmu b w hbLocal
    have hInfiniteTop :
        ∀ w : InfinitePlace K,
          _root_.infiniteTensorNormSubgroup
            (K := K) (L := M) w = ⊤ := by
      intro w
      have hbLocal := hbData.1 w
      have hprincipal :
          IdeleGroup.infiniteComponent w
              (IdeleGroup.principalIdele K b) =
            Units.map
              (algebraMap K w.Completion).toMonoidHom b := by
        apply Units.ext
        rfl
      rw [hprincipal] at hbLocal
      simpa only [M] using
        chosenSimpleKummerExtension_infiniteTensorNormSubgroup_eq_top_of_mem_nthPowerSubgroup
          (K := K) n hnK hmu b w hbLocal
    have hAway : ∀ w ∉ S' ∪ T,
        _root_.ChosenFinitePlaceIsUnramified (K := K) (L := M) w := by
      intro w hw
      have hwSupport : w ∉ chosenUnitFiniteSupport (K := K) nUnit := fun h ↦
        hw (Finset.mem_union_left T
          (subset_enlargeByFiniteKummerRadicalSupport (K := K) (L := E) n hmu S₀
            (Finset.mem_union_right _ h)))
      have hnVal : w.valuation K ((n : ℕ) : K) = 1 :=
        (mem_SUnitGroup_iff (K := K) _ nUnit).mp
          (mem_sUnitGroup_chosenUnitFiniteSupport (K := K) nUnit) w hwSupport
      have hbVal := (mem_SUnitGroup_iff (K := K) (S' ∪ T) b).mp hbSUnit w hw
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_chosenFinitePlaceIsUnramified_of_valuation_eq_one
          (K := K) n hnK hmu b w hbVal hnVal
    have hNormTop : (RelativeIdeleGroup.classNorm K M).range = ⊤ :=
      classNorm_range_eq_top_of_local_powers (K := K) (M := M) n S' T hST hSurj hLarge
        hSplitS hInfiniteTop
        (fun w ↦ chosenSimpleKummerNthPowerSubgroup_le_chosenFinitePlaceLocalNormSubgroup
          (K := K) n hnK hmu b w) hAway
    let : IsCyclic (M ≃ₐ[K] M) :=
      KummerTheory.chosenSimpleKummerExtension_isCyclic K n hnK hmu b
    refine (mem_sUnitNthPowersInField_iff (K := K) n (S' ∪ T) b).2 ⟨hbSUnit, ?_⟩
    exact power_of_classNorm_range_eq_top (K := K) (M := M) n b
      (KummerTheory.chosenSimpleKummerRootUnit K n hnK b)
      (KummerTheory.chosenSimpleKummerRootUnit_pow K n hnK b) hNormTop
  · exact
      sUnitNthPowersInField_le_principalIdelePowerLocalUnitSubgroup
        (K := K) n S' T


end GlobalClassFieldTheory.ClassFieldAxiom
