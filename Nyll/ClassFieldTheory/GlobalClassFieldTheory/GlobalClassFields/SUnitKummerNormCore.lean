/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.ArchimedeanPowerIndex
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.FinitePlaceCompletionInstances
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.LocalResidueArithmetic
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.FinitePlacePowerIndex
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.NormContainment
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.SupportedIdeleIndex
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.SupportedPrincipalQuotient
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.PrimePowerKummerIndex
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Basic
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.Herbrand
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.BaseChange
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.ClassGroup
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SPlaces
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SufficientlyLarge
public import Nyll.ClassFieldTheory.KummerTheory.Concrete.SimpleExtensionLocalBehavior
public import Nyll.GaloisCohomology.Kummer.Concrete.SimpleExtension
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalNormResidue

/-!
# The full S-unit Kummer norm core

Starting from a prescribed finite set of finite places, we enlarge it by
a fixed idelic support and by a chosen support of the exponent.  For this
enlarged set, a principal idele satisfies the local power conditions exactly
when it is the power of an `S`-unit.  Consequently the associated idele-class
power quotient has the same cardinality as the Galois group of the full
`S`-unit Kummer extension.

These are the two concrete cardinal ingredients in the class-field existence
argument.
-/



@[expose] public section

open scoped NumberField BigOperators

noncomputable section

universe u v

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain
open GlobalClassFieldTheory.ClassFieldAxiom
open KummerTheory

variable {K : Type u} [Field K] [NumberField K]

/-- If `K` contains the `n`-th roots of unity and `n > 1`, then either
`n` is even or `K` has no real infinite places.  This is exactly the
archimedean condition needed to place all local `n`-th powers in the
infinite norm subgroup. -/
theorem even_or_no_realInfinitePlace_of_primitiveRoots
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hn : 1 < (n : ℕ)) :
    Even (n : ℕ) ∨
      ∀ w : InfinitePlace K, ¬ w.IsReal := by
  classical
  by_cases hnEven : Even (n : ℕ)
  · exact Or.inl hnEven
  · refine Or.inr ?_
    have hnNeTwo : (n : ℕ) ≠ 2 := by
      intro hnTwo
      apply hnEven
      rw [hnTwo]
      exact ⟨1, by omega⟩
    have hnLarge : 2 < (n : ℕ) := by
      omega
    obtain ⟨zeta, hzeta⟩ := hmu
    have hzetaPrimitive :
        IsPrimitiveRoot zeta (n : ℕ) :=
      (mem_primitiveRoots n.pos).mp hzeta
    have hRealZero :
        InfinitePlace.nrRealPlaces K = 0 :=
      InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
        hnLarge hzetaPrimitive
    intro w hwReal
    have hRealPos :
        0 < InfinitePlace.nrRealPlaces K :=
      Fintype.card_pos_iff.mpr ⟨⟨w, hwReal⟩⟩
    omega

open scoped Classical in
/-- The chosen finite support used for the full `S`-unit Kummer
construction: it contains the prescribed seed, a support large enough to
represent every idele class, and the finite support of the exponent. -/
noncomputable def sUnitKummerNormSupport
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let nUnit : Kˣ := Units.mk0 ((n : ℕ) : K) hnK
  (S ∪ IdeleGroup.sufficientlyLargeFiniteSet (K := K)) ∪
    chosenUnitFiniteSupport (K := K) nUnit

/-- The prescribed seed is contained in the chosen Kummer norm
support. -/
theorem subset_sUnitKummerNormSupport
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    S ⊆ sUnitKummerNormSupport (K := K) n S := by
  classical
  intro v hv
  exact Finset.mem_union_left _
    (Finset.mem_union_left _ hv)

/-- Away from the chosen Kummer norm support, the exponent is a local
unit.  This is the local input needed for the unramifiedness of the full
`S`-unit Kummer extension. -/
theorem valuation_natCast_eq_one_of_not_mem_sUnitKummerNormSupport
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {w : HeightOneSpectrum (𝓞 K)}
    (hw : w ∉ sUnitKummerNormSupport (K := K) n S) :
    w.valuation K ((n : ℕ) : K) = 1 := by
  classical
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let nUnit : Kˣ := Units.mk0 ((n : ℕ) : K) hnK
  have hwSupport :
      w ∉ chosenUnitFiniteSupport (K := K) nUnit := by
    intro hwSupport
    apply hw
    exact Finset.mem_union_right _ hwSupport
  have hnUnitVal :
      w.valuation K (nUnit : K) = 1 :=
    (mem_SUnitGroup_iff
      (K := K)
      (chosenUnitFiniteSupport (K := K) nUnit) nUnit).mp
        (mem_sUnitGroup_chosenUnitFiniteSupport
          (K := K) nUnit)
        w hwSupport
  change w.valuation K ((n : ℕ) : K) = 1 at hnUnitVal
  exact hnUnitVal

/-- Every finite place dividing the exponent belongs to the chosen
Kummer norm support. -/
theorem mem_sUnitKummerNormSupport_of_asIdeal_dvd_natCast
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {w : HeightOneSpectrum (𝓞 K)}
    (hw : w.asIdeal ∣ Ideal.span {((n : ℕ) : 𝓞 K)}) :
    w ∈ sUnitKummerNormSupport (K := K) n S := by
  by_contra hwSupport
  have hnValLt :
      w.valuation K ((n : ℕ) : K) < 1 := by
    have hcast : (((n : ℕ) : 𝓞 K) : K) = ((n : ℕ) : K) :=
      map_natCast (algebraMap (𝓞 K) K) (n : ℕ)
    rw [← hcast]
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_dvd
      (K := K) w ((n : ℕ) : 𝓞 K)).2 hw
  exact
    (ne_of_lt hnValLt)
      (valuation_natCast_eq_one_of_not_mem_sUnitKummerNormSupport
        (K := K) n S hwSupport)

/-- The chosen Kummer norm support is large enough to represent every
idele class by an idele supported on it. -/
theorem supportedAt_sUnitKummerNormSupport_sup_principalSubgroup_eq_top
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IdeleGroup.supportedAt
          (K := K)
          (sUnitKummerNormSupport (K := K) n S : Set _) ⊔
        IdeleGroup.principalSubgroup K =
      ⊤ := by
  classical
  apply top_unique
  rw [
    ← IdeleGroup.supportedAt_sup_principalSubgroup_eq_top
      (K := K)]
  apply sup_le_sup
  · apply IdeleGroup.supportedAt_mono
    intro v hv
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ hv)
  · exact le_rfl

/-- Supported representatives are norms if the places in the support split completely,
all infinite norms are surjective, and the extension is unramified elsewhere. -/
private theorem ideleClassNorm_range_eq_top_of_supported_splitting
    {M : Type v} [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hLarge : IdeleGroup.supportedAt (K := K) (S : Set _) ⊔ IdeleGroup.principalSubgroup K = ⊤)
    (hSplit : ∀ w ∈ S, _root_.FinitePlaceSplitsCompletely (K := K) (L := M) w)
    (hInfinite : ∀ w : InfinitePlace K, _root_.infiniteTensorNormSubgroup (K := K) (L := M) w = ⊤)
    (hAway : ∀ w ∉ S, _root_.ChosenFinitePlaceIsUnramified (K := K) (L := M) w) :
    (_root_.ideleClassNorm K M).range = ⊤ := by
  classical
  apply top_unique
  intro c _
  obtain ⟨a, rfl⟩ := IdeleGroup.toStandardClass_surjective K c
  have ha : a ∈ IdeleGroup.supportedAt (K := K) (S : Set _) ⊔ IdeleGroup.principalSubgroup K := by
    rw [hLarge]
    exact Subgroup.mem_top a
  obtain ⟨u, hu, q, hq, rfl⟩ := Subgroup.mem_sup.mp ha
  have heq : IdeleGroup.toStandardClass K u = IdeleGroup.toStandardClass K (u * q) := by
    rw [IdeleGroup.toStandardClass_eq_iff, inv_mul_cancel_left]
    exact hq
  rw [← heq]
  apply _root_.ideleClassNorm_range_mem_mk_of_mem_ideleNorm_range K M
  rw [IdeleGroup.norm_range_eq_relativeNorm_range K M]
  apply (_root_.mem_relativeIdeleNorm_range_iff_localTensorNorms (K := K) (L := M) u).2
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
  apply _root_.adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
    (K := K) (L := M) w (hAway w hw)
  exact (IdeleGroup.mem_supportedAt_iff (K := K) (S : Set _) u).mp hu w hw

/-- On the chosen Kummer norm support, the principal part of the
local power subgroup consists exactly of powers of `S`-units. -/
theorem
    principalIdelePowerLocalUnitSubgroup_eq_sUnitNthPowers_on_kummerNormSupport
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let S' := sUnitKummerNormSupport (K := K) n S
    principalIdelePowerLocalUnitSubgroup (K := K) n S' ∅ =
      sUnitNthPowersInField (K := K) n S' := by
  intro S'
  classical
  let hnK : ((n : ℕ) : K) ≠ 0 := by exact_mod_cast n.ne_zero
  have hLarge := supportedAt_sUnitKummerNormSupport_sup_principalSubgroup_eq_top (K := K) n S
  apply le_antisymm
  · intro b hb
    have hbData :=
      (mem_idelePowerLocalUnitSubgroup_iff
        (K := K) n S' ∅
        (IdeleGroup.principalIdele K b)).mp hb
    have hbSUnit :
        b ∈ SUnitGroup (K := K) S' := by
      simpa only [Finset.union_empty] using
        (principalIdelePowerLocalUnitSubgroup_le_sUnitGroup
          (K := K) n S' ∅ hb)
    let M := KummerTheory.chosenSimpleKummerExtension K n hnK b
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
    have hAway : ∀ w ∉ S', _root_.ChosenFinitePlaceIsUnramified (K := K) (L := M) w := by
      intro w hw
      have hbVal := (mem_SUnitGroup_iff (K := K) S' b).mp hbSUnit w hw
      have hnVal := valuation_natCast_eq_one_of_not_mem_sUnitKummerNormSupport (K := K) n S hw
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_chosenFinitePlaceIsUnramified_of_valuation_eq_one
          (K := K) n hnK hmu b w hbVal hnVal
    have hNormTop := ideleClassNorm_range_eq_top_of_supported_splitting
      (K := K) (M := M) S' hLarge hSplitS hInfiniteTop hAway
    have hDegree : Module.finrank K M = 1 := by
      rw [← Reciprocity.ideleClassNorm_index_eq_finrank_abelian K M, hNormTop, Subgroup.index_top]
    have hbij := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hDegree
    have hUnits := Units.map_bijective (f := (algebraMap K M).toMonoidHom) hbij
    obtain ⟨x, hx⟩ := hUnits.surjective (KummerTheory.chosenSimpleKummerRootUnit K n hnK b)
    refine (mem_sUnitNthPowersInField_iff (K := K) n S' b).2 ⟨hbSUnit, x, hUnits.injective ?_⟩
    rw [powMonoidHom_apply, map_pow, hx]
    exact KummerTheory.chosenSimpleKummerRootUnit_pow K n hnK b
  · simpa only [Finset.union_empty] using
      sUnitNthPowersInField_le_principalIdelePowerLocalUnitSubgroup
        (K := K) n S' ∅

/-- The idele-class power quotient attached to the chosen Kummer norm
support has cardinality `n` to the number of supported places. -/
theorem card_ideleClassPowerLocalUnitQuotient_on_kummerNormSupport
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let S' := sUnitKummerNormSupport (K := K) n S
    Nat.card
        (IdeleClassPowerLocalUnitQuotient
          (K := K) n S' ∅) =
      (n : ℕ) ^ totalPlaceCard (K := K) S' := by
  intro S'
  classical
  have hPrincipal :
      principalIdelePowerLocalUnitSubgroup
          (K := K) n S' ∅ =
        sUnitNthPowersInField (K := K) n S' := by
    simpa only [S'] using
      principalIdelePowerLocalUnitSubgroup_eq_sUnitNthPowers_on_kummerNormSupport
        (K := K) n hmu S
  have hDen :
      sUnitPrincipalIdelePowerSubgroup
          (K := K) n S' ∅ =
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) (S' ∪ ∅) →*
            SUnitGroup (K := K) (S' ∪ ∅)).range := by
    unfold sUnitPrincipalIdelePowerSubgroup
    rw [Finset.union_empty]
    rw [hPrincipal, sUnitNthPowersInField]
    exact
      Subgroup.comap_map_eq_self_of_injective
        (SUnitGroup (K := K) S').subtype_injective _
  have hDiv :
      ∀ w : HeightOneSpectrum (𝓞 K),
        w.asIdeal ∣
            Ideal.span {((n : ℕ) : 𝓞 K)} →
          w ∈ S' := by
    intro w hwDvd
    exact
      mem_sUnitKummerNormSupport_of_asIdeal_dvd_natCast
        (K := K) n S hwDvd
  have hLarge :
      IdeleGroup.supportedAt
            (K := K) (S' : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    simpa only [S'] using
      supportedAt_sUnitKummerNormSupport_sup_principalSubgroup_eq_top
        (K := K) n S
  have hProduct :=
    card_sUnitPrincipalQuotient_mul_card_ideleClassQuotient_eq_power_two_totalPlaceCard
      (K := K) n hmu S' ∅ hDiv
      (by
        simpa only [Finset.coe_empty, Set.union_empty] using hLarge)
  rw [hDen,
    card_sUnit_nthPowerQuotient
      (K := K) (S' ∪ ∅) n hmu] at hProduct
  simp only [Finset.union_empty] at hProduct
  have hPower :
      (n : ℕ) ^ (2 * totalPlaceCard (K := K) S') =
        (n : ℕ) ^ totalPlaceCard (K := K) S' *
          (n : ℕ) ^ totalPlaceCard (K := K) S' := by
    rw [two_mul, pow_add]
  exact
    Nat.eq_of_mul_eq_mul_left
      (pow_pos n.pos (totalPlaceCard (K := K) S'))
      (hProduct.trans hPower)

/-- The power quotient on the chosen support has the same cardinality
as the degree of the full `S`-unit Kummer extension. -/
theorem
    card_ideleClassPowerLocalUnitQuotient_eq_finrank_fullSUnitKummerExtension
    {Omega : Type v} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let S' := sUnitKummerNormSupport (K := K) n S
    let E :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S'
    letI : FiniteDimensional K E :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n
        (by exact_mod_cast n.ne_zero) hmu S'
    Nat.card
        (IdeleClassPowerLocalUnitQuotient
          (K := K) n S' ∅) =
      Module.finrank K E := by
  classical
  dsimp only
  let S' := sUnitKummerNormSupport (K := K) n S
  let E :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : FiniteDimensional K E :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  let : IsGalois K E :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  calc
    Nat.card
          (IdeleClassPowerLocalUnitQuotient
            (K := K) n S' ∅) =
        (n : ℕ) ^ totalPlaceCard (K := K) S' := by
      simpa only [S'] using
        card_ideleClassPowerLocalUnitQuotient_on_kummerNormSupport
          (K := K) n hmu S
    _ = Nat.card Gal(E/K) := by
      symm
      simpa only [E] using
        card_fullSUnitKummerExtension_galois
          (K := K) (Omega := Omega) n hnK hmu S'
    _ = Module.finrank K E :=
      IsGalois.card_aut_eq_finrank K E

end GlobalClassFields
end GlobalClassFieldTheory
