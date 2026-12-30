/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.NormUnitsBaseChange
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.InfinitePlaceTensorNorm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.LocalBlocks
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleNormComponents
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SinglePlace
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Topology
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.Group.Hom.Instances
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Basic
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleNorm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Topology
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.ArchimedeanNormQuotient
public import Nyll.ValuedFieldTheory.LocalField.NormUnits
public import Nyll.ValuedFieldTheory.Valuation.Completion.AbsoluteValueExtensions
public import Nyll.ValuedFieldTheory.Valuation.Completion.TensorProductDecomposition

/-!
# Archimedean Artin homomorphisms

At a ramified infinite place, the local extension is complex over
real.  Its Artin homomorphism sends the sign of a real unit to the
corresponding complex-conjugation element of the decomposition group.
At an unramified infinite place the decomposition group, and hence the
local homomorphism, is trivial.
-/



@[expose] public section

open scoped BigOperators IsMulCommutative NumberField

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

universe u v w x

namespace GlobalClassFieldTheory
namespace Reciprocity

open HilbertRamification
open LocalFieldTheory

variable {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

section Galois

variable [IsGalois K L]

/-- The automorphism inducing complex conjugation at a ramified infinite place. -/
noncomputable def ramifiedInfinitePlaceConjugation
    (w : InfinitePlace L) (hRamified : w.IsRamified K) :
    L ≃ₐ[K] L :=
  Classical.choose
    (InfinitePlace.exists_isConj_of_isRamified
      (k := K) (K := L)
      ((InfinitePlace.mk_embedding w).symm ▸ hRamified))

omit [NumberField K] [NumberField L] in
private theorem ramifiedInfinitePlaceConjugation_isConj
    (w : InfinitePlace L) (hRamified : w.IsRamified K) :
    NumberField.ComplexEmbedding.IsConj
      (InfinitePlace.embedding w)
      (ramifiedInfinitePlaceConjugation
        (K := K) w hRamified) :=
  Classical.choose_spec
    (InfinitePlace.exists_isConj_of_isRamified
      (k := K) (K := L)
      ((InfinitePlace.mk_embedding w).symm ▸ hRamified))

omit [NumberField K] [NumberField L] in
private theorem eq_ramifiedInfinitePlaceConjugation
    {w : InfinitePlace L} {φ : L →+* ℂ} {σ : L ≃ₐ[K] L}
    (hφ : NumberField.ComplexEmbedding.IsConj φ σ)
    (hw : InfinitePlace.mk φ = w) (hram : w.IsRamified K) :
    σ = ramifiedInfinitePlaceConjugation w hram := by
  have hne : σ ≠ 1 := fun h => hram (hw ▸ hφ.isUnramified_mk_iff.mpr h)
  have hmem : σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) w := by
    rw [← hw, InfinitePlace.mem_stabilizer_mk_iff]
    exact Or.inr hφ
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.mem_stabilizer_mk_iff] at hmem
  exact (hmem.resolve_left hne).ext (ramifiedInfinitePlaceConjugation_isConj w hram)

omit [NumberField K] [NumberField L] in
private theorem ramifiedInfinitePlaceConjugation_sq
    (w : InfinitePlace L) (hRamified : w.IsRamified K) :
    ramifiedInfinitePlaceConjugation
          (K := K) w hRamified *
        ramifiedInfinitePlaceConjugation
          (K := K) w hRamified =
      1 := by
  ext x
  simpa using
    NumberField.ComplexEmbedding.isConj_apply_apply
      (ramifiedInfinitePlaceConjugation_isConj
        (K := K) w hRamified) x

open scoped Classical in
/-- The archimedean Artin homomorphism associated with a specified
infinite place above the base place. -/
noncomputable def infinitePlaceArtinMonoidHomOfPlace
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    v.Completionˣ →* (L ≃ₐ[K] L) := by
  by_cases hUnramified : w.IsUnramified K
  · exact 1
  · have hRamified : w.IsRamified K :=
      hUnramified
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hRamified.isReal
    let signToGalois : ℤˣ →* (L ≃ₐ[K] L) :=
      { toFun := fun u =>
          if u = 1 then 1
          else
            ramifiedInfinitePlaceConjugation
              (K := K) w hRamified
        map_one' := ite_eq_left rfl
        map_mul' := by
          intro x y
          rcases Int.units_eq_one_or x with rfl | rfl
          · simp only [one_mul, ite_true]
          rcases Int.units_eq_one_or y with rfl | rfl
          · simp only [mul_one, ite_true]
          · simp only [mul_neg, mul_one, neg_neg, ↓reduceIte, neg_units_ne_self,
              ramifiedInfinitePlaceConjugation_sq (K := K) w hRamified] }
    let completionUnitsEquivRealUnits :
        v.Completionˣ ≃* ℝˣ :=
      Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal).toMulEquiv
    exact
      signToGalois.comp
        (LocalClassFieldTheory.realUnitsSign.comp
          completionUnitsEquivRealUnits.toMonoidHom)

omit [NumberField K] [NumberField L] in
/-- The Artin homomorphism is trivial at an unramified infinite place. -/
theorem infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) (hUnramified : w.IsUnramified K) :
    infinitePlaceArtinMonoidHomOfPlace v w hw = 1 := by
  simp only [infinitePlaceArtinMonoidHomOfPlace, dite_eq_left hUnramified]

omit [NumberField K] [NumberField L] in
/-- At a ramified infinite place, the Artin value is determined by its real sign. -/
theorem infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) (hRamified : w.IsRamified K)
    (hvReal : v.IsReal) (x : v.Completionˣ) :
    infinitePlaceArtinMonoidHomOfPlace v w hw x =
      if LocalClassFieldTheory.realUnitsSign
          (Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal hvReal).toMulEquiv x) = 1
        then 1 else ramifiedInfinitePlaceConjugation w hRamified := by
  simp only [infinitePlaceArtinMonoidHomOfPlace, dite_eq_right hRamified,
    MonoidHom.comp_apply]
  rfl

/-- The actual local Artin homomorphism at an infinite place, using
the infinite place of `L` already chosen by the local-block API. -/
noncomputable def chosenInfinitePlaceArtinMonoidHom
    (v : InfinitePlace K) :
    v.Completionˣ →* (L ≃ₐ[K] L) :=
  infinitePlaceArtinMonoidHomOfPlace
    (K := K) (L := L) v
    (chosenInfinitePlaceAbove
      (L := L) v)
    (chosenInfinitePlaceAbove_comap
      (L := L) v)

omit [NumberField K] [NumberField L] in
/-- Every archimedean Artin value has square one. -/
theorem chosenInfinitePlaceArtinMonoidHom_sq
    (v : InfinitePlace K) (x : v.Completionˣ) :
    chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v x ^ 2 = 1 := by
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw : w.comap (algebraMap K L) = v := chosenInfinitePlaceAbove_comap (L := L) v
  change infinitePlaceArtinMonoidHomOfPlace v w hw x ^ 2 = 1
  by_cases hunramified : w.IsUnramified K
  · rw [infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified v w hw hunramified]
    exact one_pow _
  · have hv : v.IsReal := hw ▸ (show w.IsRamified K from hunramified).isReal
    rw [infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified v w hw hunramified hv]
    split_ifs
    · exact one_pow _
    · rw [pow_two]
      exact ramifiedInfinitePlaceConjugation_sq w hunramified

omit [NumberField K] [NumberField L] in
/-- At a ramified real place, the actual chosen local Artin symbol of
negative one is complex conjugation along the chosen infinite place
upstairs.  The statement exposes the intrinsic property of the Artin
value, without exposing the auxiliary conjugation chosen in its
construction. -/
theorem chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    NumberField.ComplexEmbedding.IsConj
      (InfinitePlace.embedding
        (chosenInfinitePlaceAbove (L := L) v))
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v (-1 : v.Completionˣ)) := by
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw :
      w.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap (L := L) v
  have hvReal : v.IsReal := by
    rw [← hw]
    exact hRamified.isReal
  have hsign :
      LocalClassFieldTheory.realUnitsSign
          (Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hvReal).toMulEquiv
            (-1 : v.Completionˣ)) =
        (-1 : ℤˣ) := by
    apply Units.ext
    change (SignType.sign
      (InfinitePlace.Completion.ringEquivRealOfIsReal hvReal (-1)) : ℤ) = -1
    rw [RingEquiv.map_neg_one, sign_neg (neg_one_lt_zero : (-1 : ℝ) < 0), SignType.coe_neg_one]
  have hConj :=
    ramifiedInfinitePlaceConjugation_isConj
      (K := K) w hRamified
  change
    NumberField.ComplexEmbedding.IsConj
      (InfinitePlace.embedding w)
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v (-1 : v.Completionˣ))
  have hUnramified : ¬ w.IsUnramified K := hRamified
  have hUnramified' :
      ¬ (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
    simpa only [w] using hUnramified
  have hsignNe :
      LocalClassFieldTheory.realUnitsSign
          (Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hvReal).toMulEquiv
            (-1 : v.Completionˣ)) ≠ 1 := by
    rw [hsign]
    decide
  unfold chosenInfinitePlaceArtinMonoidHom
  rw [infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified
    v _ _ hUnramified' hvReal]
  rw [ite_eq_right hsignNe]
  simpa only [w] using hConj

end Galois

section AbelianTower

variable [IsAbelianGalois K L]

omit [NumberField K] [NumberField L] in
/-- In an abelian extension, the archimedean Artin homomorphism is
independent of the chosen infinite place above the base place. -/
theorem infinitePlaceArtinMonoidHomOfPlace_eq
    (v : InfinitePlace K)
    (w w' : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hw' : w'.comap (algebraMap K L) = v) :
    infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := L) v w hw =
      infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := L) v w' hw' := by
  classical
  obtain ⟨g, hg⟩ :=
    InfinitePlace.exists_smul_eq_of_comap_eq
      (hw.trans hw'.symm)
  have hUnramified :
      w.IsUnramified K ↔ w'.IsUnramified K := by
    rw [InfinitePlace.isUnramified_iff,
      InfinitePlace.isUnramified_iff, hw, hw']
    rw [← hg, InfinitePlace.isReal_smul_iff]
  by_cases hwUnramified : w.IsUnramified K
  · have hw'Unramified : w'.IsUnramified K :=
      hUnramified.mp hwUnramified
    rw [infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified v w hw hwUnramified,
      infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified v w' hw' hw'Unramified]
  · have hw'Unramified : ¬ w'.IsUnramified K :=
      fun h => hwUnramified (hUnramified.mpr h)
    have hwRamified : w.IsRamified K := hwUnramified
    have hw'Ramified : w'.IsRamified K := hw'Unramified
    let sigma :=
      ramifiedInfinitePlaceConjugation
        (K := K) w hwRamified
    let sigma' :=
      ramifiedInfinitePlaceConjugation
        (K := K) w' hw'Ramified
    have hsigma :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K) w hwRamified
    have hsigma' :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K) w' hw'Ramified
    have hsigmaMem :
        sigma ∈
          MulAction.stabilizer (L ≃ₐ[K] L) w := by
      rw [← InfinitePlace.mk_embedding w,
        InfinitePlace.mem_stabilizer_mk_iff]
      exact Or.inr hsigma
    have hsigmaMem' :
        sigma ∈
          MulAction.stabilizer (L ≃ₐ[K] L) w' := by
      rw [← hg]
      rw [MulAction.mem_stabilizer_iff] at hsigmaMem
      rw [MulAction.mem_stabilizer_iff]
      calc
        sigma • (g • w) =
            (sigma * g) • w :=
          (mul_smul sigma g w).symm
        _ = (g * sigma) • w := by
          rw [mul_comm]
        _ = g • (sigma • w) :=
          mul_smul g sigma w
        _ = g • w := by
          rw [hsigmaMem]
    have hsigmaNe : sigma ≠ 1 :=
      (NumberField.ComplexEmbedding.isConj_ne_one_iff
        hsigma).2
        (InfinitePlace.isComplex_iff.mp
          hwRamified.isComplex)
    have hsigmaAtW' :
        NumberField.ComplexEmbedding.IsConj
          (InfinitePlace.embedding w') sigma := by
      rw [← InfinitePlace.mk_embedding w',
        InfinitePlace.mem_stabilizer_mk_iff] at hsigmaMem'
      exact hsigmaMem'.resolve_left hsigmaNe
    have hsigmaEq : sigma = sigma' :=
      hsigmaAtW'.ext hsigma'
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hwRamified.isReal
    apply MonoidHom.ext
    intro x
    rw [infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified v w hw hwUnramified hvReal,
      infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified v w' hw' hw'Unramified hvReal]
    split_ifs
    · rfl
    · exact hsigmaEq

omit [NumberField K] [NumberField L] in
/-- Archimedean Artin homomorphisms attached to specified places commute
with restriction through an abelian tower. -/
theorem infinitePlaceArtinMonoidHomOfPlace_restrict_tower
    {E : Type w}
    [Field E] [NumberField E]
    [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [IsGalois K E]
    (v : InfinitePlace K)
    (wL : InfinitePlace L)
    (hwL : wL.comap (algebraMap K L) = v)
    (hwE :
      (wL.comap (algebraMap E L)).comap
          (algebraMap K E) = v) :
    (AlgEquiv.restrictNormalHom E).comp
        (infinitePlaceArtinMonoidHomOfPlace
          (K := K) (L := L) v wL hwL) =
      infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := E) v
        (wL.comap (algebraMap E L)) hwE := by
  classical
  let wE := wL.comap (algebraMap E L)
  by_cases hLUnramified : wL.IsUnramified K
  · have hEUnramified : wE.IsUnramified K :=
      hLUnramified.comap E
    rw [infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified v wL hwL hLUnramified,
      infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified v _ hwE hEUnramified]
    exact MonoidHom.comp_one _
  · have hLRamified : wL.IsRamified K :=
      hLUnramified
    have hvReal : v.IsReal := by
      rw [← hwL]
      exact hLRamified.isReal
    let sigmaL :=
      ramifiedInfinitePlaceConjugation
        (K := K) wL hLRamified
    let sigmaR : E ≃ₐ[K] E :=
      AlgEquiv.restrictNormalHom E sigmaL
    have hsigmaL :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K) wL hLRamified
    let phi : E →+* ℂ :=
      (InfinitePlace.embedding wL).comp
        (algebraMap E L)
    have hphi :
        NumberField.ComplexEmbedding.IsConj
          phi sigmaR := by
      apply RingHom.ext
      intro x
      change
        star
            (InfinitePlace.embedding wL
              (algebraMap E L x)) =
          InfinitePlace.embedding wL
            (algebraMap E L (sigmaR x))
      rw [show
        algebraMap E L (sigmaR x) =
          sigmaL (algebraMap E L x) by
          dsimp [sigmaR]
          exact AlgEquiv.restrictNormal_commutes sigmaL E x]
      exact (hsigmaL.eq (algebraMap E L x)).symm
    have hmk : InfinitePlace.mk phi = wE := by
      change
        InfinitePlace.mk
            ((InfinitePlace.embedding wL).comp
              (algebraMap E L)) =
          wL.comap (algebraMap E L)
      conv_rhs => rw [← InfinitePlace.mk_embedding wL]
      rw [InfinitePlace.comap_mk]
    by_cases hEUnramified : wE.IsUnramified K
    · have hEUnramified' :
          (wL.comap (algebraMap E L)).IsUnramified K := by
        simpa only [wE] using hEUnramified
      have hsigmaR : sigmaR = 1 :=
        hphi.isUnramified_mk_iff.mp
          (hmk.symm ▸ hEUnramified)
      apply MonoidHom.ext
      intro x
      simp only [MonoidHom.comp_apply,
        infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified v wL hwL hLUnramified hvReal,
        infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified v _ hwE hEUnramified',
        MonoidHom.one_apply]
      split_ifs with hsign
      · exact map_one (AlgEquiv.restrictNormalHom E)
      · simpa [sigmaR, sigmaL] using hsigmaR
    · have hEUnramified' :
          ¬ (wL.comap (algebraMap E L)).IsUnramified K := by
        simpa only [wE] using hEUnramified
      have hERamified : wE.IsRamified K :=
        hEUnramified
      let sigmaE :=
        ramifiedInfinitePlaceConjugation
          (K := K) wE hERamified
      have hsigmaE :=
        ramifiedInfinitePlaceConjugation_isConj
          (K := K) wE hERamified
      have hsigmaRNe : sigmaR ≠ 1 := by
        intro hsigmaR
        have :
            (InfinitePlace.mk phi).IsUnramified K :=
          hphi.isUnramified_mk_iff.mpr hsigmaR
        exact hEUnramified (hmk ▸ this)
      have hsigmaRMem :
          sigmaR ∈
            MulAction.stabilizer (E ≃ₐ[K] E) wE := by
        rw [← hmk,
          InfinitePlace.mem_stabilizer_mk_iff]
        exact Or.inr hphi
      have hsigmaRAtWE :
          NumberField.ComplexEmbedding.IsConj
            (InfinitePlace.embedding wE) sigmaR := by
        rw [← InfinitePlace.mk_embedding wE,
          InfinitePlace.mem_stabilizer_mk_iff] at hsigmaRMem
        exact hsigmaRMem.resolve_left hsigmaRNe
      have hsigmaREq : sigmaR = sigmaE :=
        hsigmaRAtWE.ext hsigmaE
      apply MonoidHom.ext
      intro x
      simp only [MonoidHom.comp_apply,
        infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified v wL hwL hLUnramified hvReal,
        infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified v _ hwE hEUnramified' hvReal]
      split_ifs with hsign
      · exact map_one (AlgEquiv.restrictNormalHom E)
      · simpa [sigmaR, sigmaL, sigmaE] using hsigmaREq

/-- The norm from a complex archimedean completion to a real completion
is positive under the canonical real coordinate. -/
theorem infinitePlace_normUnits_real_complex_pos
    {K' : Type w}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : InfinitePlace K) (W : InfinitePlace K')
    (hW : W.comap (algebraMap K K') = v)
    (hvReal : v.IsReal) (hWComplex : W.IsComplex)
    (x : W.Completionˣ) :
    let : W.val.LiesOver v.val :=
      ⟨congrArg (fun q : InfinitePlace K => q.val) hW⟩
    0 <
      InfinitePlace.Completion.ringEquivRealOfIsReal
        hvReal
        (LocalFieldTheory.normUnits
          v.Completion W.Completion x :
            v.Completion) := by
  intro sharedOwner1
  let eReal :
      v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hvReal
  let eComplex :
      W.Completion ≃+* ℂ :=
    InfinitePlace.Completion.ringEquivComplexOfIsComplex
      hWComplex
  let :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding W)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      W hvReal
  have hCompatible :
      RingHom.comp (algebraMap ℝ ℂ) eReal =
        RingHom.comp eComplex
          (algebraMap v.Completion W.Completion) := by
    ext z
    exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hvReal z).trans
      (InfinitePlace.Completion.liesOver_extensionEmbedding_apply W v
        (φ := InfinitePlace.Completion.extensionEmbedding W) (x := z)).symm
  have hNorm :=
    LocalFieldTheory.normUnits_map_ringEquiv
      eReal eComplex hCompatible x
  have hNormVal := congrArg Units.val hNorm
  change
    0 <
      ((Units.mapEquiv eReal.toMulEquiv
        (LocalFieldTheory.normUnits
          v.Completion W.Completion x) : ℝˣ) : ℝ)
  rw [hNormVal]
  change
    0 <
      Algebra.norm ℝ
        (eComplex (x : W.Completion))
  rw [Algebra.norm_complex_apply, Complex.normSq_pos]
  exact (map_ne_zero eComplex).2 (Units.ne_zero x)

/-- The norm between real archimedean completions agrees with the
transported local unit under their canonical real coordinates. -/
theorem infinitePlace_normUnits_real_real
    {K' : Type w}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : InfinitePlace K) (W : InfinitePlace K')
    (hW : W.comap (algebraMap K K') = v)
    (hvReal : v.IsReal) (hWReal : W.IsReal)
    (x : W.Completionˣ) :
    let : W.val.LiesOver v.val :=
      ⟨congrArg (fun q : InfinitePlace K => q.val) hW⟩
    Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal).toMulEquiv
        (LocalFieldTheory.normUnits
          v.Completion W.Completion x) =
      Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          hWReal).toMulEquiv x := by
  intro sharedOwner1
  let eBase :
      v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hvReal
  let eExtension :
      W.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hWReal
  let :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding W)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      W hvReal
  have hCompatible :
      RingHom.comp (algebraMap ℝ ℝ) eBase =
        RingHom.comp eExtension
          (algebraMap v.Completion W.Completion) := by
    ext z
    change
      InfinitePlace.Completion.extensionEmbeddingOfIsReal
          hvReal z =
        InfinitePlace.Completion.extensionEmbeddingOfIsReal
          hWReal ((algebraMap v.Completion W.Completion) z)
    apply Complex.ofReal_injective
    simpa only [
      InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply] using
      (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
        W (v := v)).symm
  simpa only [
    LocalFieldTheory.normUnits,
    Algebra.norm_self,
    Units.map_id,
    MonoidHom.id_apply
  ] using
    LocalFieldTheory.normUnits_map_ringEquiv
      eBase eExtension hCompatible x

omit [NumberField L] in
/-- The archimedean Artin map attached to specified places carries a
local norm to the restriction of the upper Artin element. -/
theorem infinitePlaceArtinMonoidHomOfPlace_norm_restriction
    {K' : Type w} {L' : Type x}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : InfinitePlace K) (W : InfinitePlace K')
    (w' : InfinitePlace L')
    (hW : W.comap (algebraMap K K') = v)
    (hw' : w'.comap (algebraMap K' L') = W) :
    let w := w'.comap (algebraMap L L')
    let hw : w.comap (algebraMap K L) = v := by
      dsimp only [w]
      rw [← InfinitePlace.comap_comp,
        ← IsScalarTower.algebraMap_eq K L L',
        IsScalarTower.algebraMap_eq K K' L',
        InfinitePlace.comap_comp, hw', hW]
    let : W.val.LiesOver v.val :=
      ⟨congrArg (fun q : InfinitePlace K => q.val) hW⟩
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (infinitePlaceArtinMonoidHomOfPlace
          (K := K') (L := L') W w' hw') =
      (infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := L) v w hw).comp
        (LocalFieldTheory.normUnits
          v.Completion W.Completion) := by
  intro w hw liesOver
  classical
  by_cases hUpperUnramified : w'.IsUnramified K'
  · by_cases hLowerUnramified : w.IsUnramified K
    · have hLowerUnramified' :
          (w'.comap (algebraMap L L')).IsUnramified K := by
        simpa only [w] using hLowerUnramified
      rw [infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified W w' hw' hUpperUnramified,
        infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified v w hw hLowerUnramified']
      exact (MonoidHom.comp_one _).trans (MonoidHom.one_comp _).symm
    · have hLowerUnramified' :
          ¬ (w'.comap (algebraMap L L')).IsUnramified K := by
        simpa only [w] using hLowerUnramified
      have hLowerRamified : w.IsRamified K :=
        hLowerUnramified
      have hvReal : v.IsReal := by
        rw [← hw]
        exact hLowerRamified.isReal
      have hw'Complex : w'.IsComplex := by
        rw [← InfinitePlace.not_isReal_iff_isComplex]
        intro hw'Real
        have hwReal : w.IsReal := by
          exact hw'Real.comap (algebraMap L L')
        exact
          (InfinitePlace.not_isComplex_iff_isReal.mpr
            hwReal) hLowerRamified.isComplex
      have hWComplex : W.IsComplex := by
        rcases
            InfinitePlace.isUnramified_iff.mp
              hUpperUnramified with
          hw'Real | hWComplex
        · exact
            (InfinitePlace.not_isReal_iff_isComplex.mpr
              hw'Complex hw'Real).elim
        · simpa only [hw'] using hWComplex
      apply MonoidHom.ext
      intro x
      have hPositive :=
        infinitePlace_normUnits_real_complex_pos
          (K := K) v W hW hvReal hWComplex x
      have hSign :
          LocalClassFieldTheory.realUnitsSign
              (Units.mapEquiv
                (InfinitePlace.Completion.ringEquivRealOfIsReal
                  hvReal).toMulEquiv
                (LocalFieldTheory.normUnits
                  v.Completion W.Completion x)) =
            1 :=
        MonoidHom.mem_ker.mp
          ((LocalClassFieldTheory.mem_realUnitsSign_ker_iff _).2
            hPositive)
      simp only [MonoidHom.comp_apply,
        infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified W w' hw' hUpperUnramified,
        infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified v w hw hLowerUnramified' hvReal,
        MonoidHom.one_apply]
      rw [ite_eq_left hSign]
      exact map_one _
  · have hUpperRamified : w'.IsRamified K' :=
      hUpperUnramified
    have hWReal : W.IsReal := by
      rw [← hw']
      exact hUpperRamified.isReal
    have hvReal : v.IsReal := by
      rw [← hW]
      exact hWReal.comap (algebraMap K K')
    let sigmaUpper :=
      ramifiedInfinitePlaceConjugation
        (K := K') w' hUpperRamified
    let sigmaRestricted : L ≃ₐ[K] L :=
      ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)) sigmaUpper
    have hSigmaUpper :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K') w' hUpperRamified
    let phi : L →+* ℂ :=
      (InfinitePlace.embedding w').comp
        (algebraMap L L')
    have hphi :
        NumberField.ComplexEmbedding.IsConj
          phi sigmaRestricted := by
      apply RingHom.ext
      intro x
      change
        star
            (InfinitePlace.embedding w'
              (algebraMap L L' x)) =
          InfinitePlace.embedding w'
            (algebraMap L L' (sigmaRestricted x))
      rw [show
        algebraMap L L' (sigmaRestricted x) =
          sigmaUpper (algebraMap L L' x) by
          dsimp [sigmaRestricted]
          change
            algebraMap L L'
                ((AlgEquiv.restrictNormal
                  (AlgEquiv.restrictScalars K sigmaUpper) L) x) =
              sigmaUpper (algebraMap L L' x)
          rw [AlgEquiv.restrictNormal_commutes]
          rfl]
      exact (hSigmaUpper.eq (algebraMap L L' x)).symm
    have hmk : InfinitePlace.mk phi = w := by
      change
        InfinitePlace.mk
            ((InfinitePlace.embedding w').comp
              (algebraMap L L')) =
          w'.comap (algebraMap L L')
      conv_rhs => rw [← InfinitePlace.mk_embedding w']
      rw [InfinitePlace.comap_mk]
    have hSign (x : W.Completionˣ) :
        LocalClassFieldTheory.realUnitsSign
            (Units.mapEquiv
              (InfinitePlace.Completion.ringEquivRealOfIsReal
                hWReal).toMulEquiv x) =
          LocalClassFieldTheory.realUnitsSign
            (Units.mapEquiv
              (InfinitePlace.Completion.ringEquivRealOfIsReal
                hvReal).toMulEquiv
              (LocalFieldTheory.normUnits
                v.Completion W.Completion x)) := by
      rw [infinitePlace_normUnits_real_real
        (K := K) v W hW hvReal hWReal x]
    by_cases hLowerUnramified : w.IsUnramified K
    · have hLowerUnramified' :
          (w'.comap (algebraMap L L')).IsUnramified K := by
        simpa only [w] using hLowerUnramified
      have hSigmaRestricted : sigmaRestricted = 1 :=
        hphi.isUnramified_mk_iff.mp
          (hmk.symm ▸ hLowerUnramified)
      apply MonoidHom.ext
      intro x
      simp only [MonoidHom.comp_apply,
        infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified W w' hw' hUpperUnramified hWReal,
        infinitePlaceArtinMonoidHomOfPlace_eq_one_of_isUnramified v w hw hLowerUnramified',
        MonoidHom.one_apply]
      split_ifs with hsign
      · change
          ((AlgEquiv.restrictNormalHom L).comp
            (AlgEquiv.restrictScalarsHom K)) 1 =
            1
        exact map_one _
      · simpa [sigmaRestricted, sigmaUpper] using hSigmaRestricted
    · have hLowerUnramified' :
          ¬ (w'.comap (algebraMap L L')).IsUnramified K := by
        simpa only [w] using hLowerUnramified
      have hLowerRamified : w.IsRamified K :=
        hLowerUnramified
      let sigmaLower :=
        ramifiedInfinitePlaceConjugation
          (K := K) w hLowerRamified
      have hSigmaEq : sigmaRestricted = sigmaLower :=
        eq_ramifiedInfinitePlaceConjugation hphi hmk hLowerRamified
      apply MonoidHom.ext
      intro x
      simp only [MonoidHom.comp_apply,
        infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified W w' hw' hUpperUnramified hWReal,
        infinitePlaceArtinMonoidHomOfPlace_apply_of_isRamified v w hw hLowerUnramified' hvReal]
      split_ifs with hsignUpper hsignLower hsignLower
      · exact map_one _
      · exact (hsignLower ((hSign x).symm.trans hsignUpper)).elim
      · exact (hsignUpper ((hSign x).trans hsignLower)).elim
      · simpa [sigmaRestricted, sigmaUpper, sigmaLower] using hSigmaEq

omit [NumberField K] [NumberField L] in
/-- Archimedean local factors commute with restriction in an abelian
number-field tower. -/
theorem chosenInfinitePlaceArtinMonoidHom_restrict_tower
    {E : Type w}
    [Field E] [NumberField E]
    [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [IsAbelianGalois K E]
    (v : InfinitePlace K) :
    (AlgEquiv.restrictNormalHom E).comp
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := E) v := by
  let wL :=
    chosenInfinitePlaceAbove
      (L := L) v
  let wE := wL.comap (algebraMap E L)
  have hwL :
      wL.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap
      (L := L) v
  have hwE :
      wE.comap (algebraMap K E) = v := by
    dsimp only [wE]
    rw [← InfinitePlace.comap_comp,
      ← IsScalarTower.algebraMap_eq K E L, hwL]
  calc
    (AlgEquiv.restrictNormalHom E).comp
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := E) v wE hwE :=
      infinitePlaceArtinMonoidHomOfPlace_restrict_tower
        (K := K) (L := L) (E := E)
        v wL hwL hwE
    _ = chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := E) v :=
      infinitePlaceArtinMonoidHomOfPlace_eq
        (K := K) (L := E) v wE
        (chosenInfinitePlaceAbove
          (L := E) v)
        hwE
        (chosenInfinitePlaceAbove_comap
          (L := E) v)

omit [NumberField L] in
/-- In an actual number-field diamond `K ⊂ K'`, `L ⊂ L'`, the
archimedean local Artin factor commutes with the ordinary completion
norm and with the standard restriction composite supplied by mathlib. -/
theorem chosenInfinitePlaceArtinMonoidHom_norm_restriction
    {K' : Type w} {L' : Type x}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (W : InfinitePlace K') :
    let v := infinitePlaceBelow (K := K) W
    letI : W.val.LiesOver v.val := ⟨rfl⟩
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (chosenInfinitePlaceArtinMonoidHom
          (K := K') (L := L') W) =
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v).comp
        (LocalFieldTheory.normUnits
          v.Completion W.Completion) := by
  intro v
  let w' :=
    chosenInfinitePlaceAbove
      (L := L') W
  let w := w'.comap (algebraMap L L')
  have hW :
      W.comap (algebraMap K K') = v := rfl
  have hw' :
      w'.comap (algebraMap K' L') = W :=
    chosenInfinitePlaceAbove_comap
      (L := L') W
  have hw :
      w.comap (algebraMap K L) = v := by
    dsimp only [w]
    rw [← InfinitePlace.comap_comp,
      ← IsScalarTower.algebraMap_eq K L L',
      IsScalarTower.algebraMap_eq K K' L',
      InfinitePlace.comap_comp, hw', hW]
  let : W.val.LiesOver v.val := ⟨rfl⟩
  calc
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (chosenInfinitePlaceArtinMonoidHom
          (K := K') (L := L') W) =
      (infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := L) v w hw).comp
          (LocalFieldTheory.normUnits
            v.Completion W.Completion) :=
      infinitePlaceArtinMonoidHomOfPlace_norm_restriction
        (K := K) (L := L) v W w' hW hw'
    _ =
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v).comp
          (LocalFieldTheory.normUnits
            v.Completion W.Completion) := by
      rw [chosenInfinitePlaceArtinMonoidHom]
      rw [infinitePlaceArtinMonoidHomOfPlace_eq
        (K := K) (L := L) v w
        (chosenInfinitePlaceAbove
          (L := L) v)
        hw
        (chosenInfinitePlaceAbove_comap
          (L := L) v)]

end AbelianTower

section Galois

variable [IsGalois K L]

omit [NumberField K] [NumberField L] in
/-- The chosen archimedean Artin homomorphism is continuous. -/
theorem chosenInfinitePlaceArtinMonoidHom_continuous
    (v : InfinitePlace K) :
    Continuous
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v) := by
  classical
  let w :=
    chosenInfinitePlaceAbove
      (L := L) v
  by_cases hUnramified : w.IsUnramified K
  · have hUnramified' :
        (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hUnramified']
    exact continuous_const
  · have hUnramified' :
        ¬ (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    have hRamified : w.IsRamified K := hUnramified
    have hvReal : v.IsReal := by
      rw [← chosenInfinitePlaceAbove_comap (L := L) v]
      exact hRamified.isReal
    let e : v.Completionˣ ≃ₜ* ℝˣ :=
      Units.mapContinuousMulEquiv
        (RayClass.realCompletionContinuousMulEquiv v hvReal)
    let signToGalois : ℤˣ → (L ≃ₐ[K] L) :=
      fun u =>
        if u = 1 then 1
        else
          ramifiedInfinitePlaceConjugation
            (K := K)
            (chosenInfinitePlaceAbove (L := L) v)
            hUnramified'
    have hSignToGalois : Continuous signToGalois :=
      continuous_of_discreteTopology
    have hMap :
        Continuous fun x : v.Completionˣ =>
          Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hvReal).toMulEquiv x := by
      change Continuous e
      exact e.continuous_toFun
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_right hUnramified']
    change
      Continuous fun x : v.Completionˣ =>
        signToGalois
          (LocalClassFieldTheory.realUnitsSign
            (Units.mapEquiv
              (InfinitePlace.Completion.ringEquivRealOfIsReal
                hvReal).toMulEquiv x))
    exact hSignToGalois.comp
      (LocalClassFieldTheory.realUnitsSign_continuous.comp hMap)

omit [NumberField K] [NumberField L] in
/-- The archimedean Artin symbol at a complex place is trivial. -/
theorem chosenInfinitePlaceArtinMonoidHom_eq_one_of_isComplex
    (v : InfinitePlace K) (hv : v.IsComplex) (x : v.Completionˣ) :
    chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v x = 1 := by
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw : w.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap (L := L) v
  have hwUnramified : w.IsUnramified K := by
    apply InfinitePlace.isUnramified_iff.mpr
    apply Or.inr
    rw [hw]
    exact hv
  have hwUnramified' :
      (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
    simpa only [w] using hwUnramified
  unfold chosenInfinitePlaceArtinMonoidHom
  unfold infinitePlaceArtinMonoidHomOfPlace
  rw [dite_eq_left hwUnramified']
  rfl

omit [NumberField K] [NumberField L] in
/-- A positive element at a real place has trivial archimedean Artin
symbol. -/
theorem chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
    (v : InfinitePlace K) (hvReal : v.IsReal)
    (x : v.Completionˣ)
    (hx :
      0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal (x : v.Completion)) :
    chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x = 1 := by
  classical
  let e : v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hvReal
  let eu : v.Completionˣ ≃* ℝˣ :=
    Units.mapEquiv e.toMulEquiv
  have hx' : 0 < (eu x : ℝ) := by
    simpa [eu, e] using hx
  have hsign :
      LocalClassFieldTheory.realUnitsSign (eu x) = 1 :=
    MonoidHom.mem_ker.mp
      ((LocalClassFieldTheory.mem_realUnitsSign_ker_iff
        (eu x)).2 hx')
  have hsign' :
      LocalClassFieldTheory.realUnitsSign
          (Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hvReal).toMulEquiv x) = 1 := by
    simpa [eu, e] using hsign
  let w :=
    chosenInfinitePlaceAbove
      (L := L) v
  by_cases hUnramified : w.IsUnramified K
  · have hUnramified' :
        (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hUnramified']
    rfl
  · have hUnramified' :
        ¬ (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_right hUnramified']
    simp only [MonoidHom.comp_apply]
    change
      (if
          LocalClassFieldTheory.realUnitsSign
              (Units.mapEquiv
                (InfinitePlace.Completion.ringEquivRealOfIsReal
                  hvReal).toMulEquiv x) =
            1 then
        1
      else _) =
        1
    rw [hsign']
    exact ite_eq_left rfl

/-- The kernel of the actual Artin homomorphism at an infinite place
is exactly the determinant-norm image on the corresponding tensor
factor. -/
theorem chosenInfinitePlaceArtinMonoidHom_ker
    (v : InfinitePlace K) :
    MonoidHom.ker
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  classical
  let w :=
    chosenInfinitePlaceAbove
      (L := L) v
  have hw :
      w.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap
      (L := L) v
  let : w.val.LiesOver v.val :=
    ⟨congrArg (fun q : InfinitePlace K => q.val) hw⟩
  rw [
    infiniteTensorNormSubgroup_eq_localNormSubgroup
      (K := K) (L := L) v w hw]
  by_cases hUnramified : w.IsUnramified K
  · have hDegree :
        Module.finrank v.Completion w.Completion = 1 :=
      InfinitePlace.IsUnramified.finrank_eq_one v hUnramified
    have hNormTop :
        localNormSubgroup
          v.Completion w.Completion = ⊤ := by
      apply top_unique
      intro x _
      refine
        ⟨Units.map
            (algebraMap
              v.Completion w.Completion).toMonoidHom x,
          ?_⟩
      apply Units.ext
      change
        Algebra.norm v.Completion
            (algebraMap v.Completion w.Completion
              (x : v.Completion)) =
          (x : v.Completion)
      rw [Algebra.norm_algebraMap, hDegree, pow_one]
    rw [hNormTop, MonoidHom.ker_eq_top_iff]
    have hUnramified' :
        (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hUnramified']
  · have hRamified : w.IsRamified K :=
      hUnramified
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hRamified.isReal
    let σ :=
      ramifiedInfinitePlaceConjugation
        (K := K) w hRamified
    have hσ :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K) w hRamified
    have hσsq : σ * σ = 1 := by
      exact
        ramifiedInfinitePlaceConjugation_sq
          (K := K) w hRamified
    let signToGalois : ℤˣ →* (L ≃ₐ[K] L) :=
      { toFun := fun u =>
          if u = 1 then 1 else σ
        map_one' := ite_eq_left rfl
        map_mul' := by
          intro x y
          rcases Int.units_eq_one_or x with rfl | rfl
          · simp only [one_mul, ite_true]
          rcases Int.units_eq_one_or y with rfl | rfl
          · simp only [mul_one, ite_true]
          · simp only [mul_neg, mul_one, neg_neg, ↓reduceIte, neg_units_ne_self, hσsq] }
    have hσne : σ ≠ 1 :=
      (NumberField.ComplexEmbedding.isConj_ne_one_iff
        hσ).2
        (InfinitePlace.isComplex_iff.mp
          hRamified.isComplex)
    have hSignInjective :
        Function.Injective signToGalois := by
      intro x y hxy
      rcases Int.units_eq_one_or x with rfl | rfl
      · rcases Int.units_eq_one_or y with rfl | rfl
        · rfl
        · exfalso
          apply hσne
          simpa [signToGalois] using
            hxy.symm
      · rcases Int.units_eq_one_or y with rfl | rfl
        · exfalso
          apply hσne
          simpa [signToGalois] using
            hxy
        · rfl
    let eRealField :
        v.Completion ≃+* ℝ :=
      InfinitePlace.Completion.ringEquivRealOfIsReal
        hvReal
    let completionUnitsEquivRealUnits :
        v.Completionˣ ≃* ℝˣ :=
      Units.mapEquiv eRealField.toMulEquiv
    have hwComplex : w.IsComplex :=
      hRamified.isComplex
    let eComplexField :
        w.Completion ≃+* ℂ :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex
        hwComplex
    let eComplexUnits :
        w.Completionˣ ≃* ℂˣ :=
      Units.mapEquiv eComplexField.toMulEquiv
    let :
        NumberField.ComplexEmbedding.LiesOver
          (InfinitePlace.Completion.extensionEmbedding w)
          (InfinitePlace.Completion.extensionEmbedding v) :=
      InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
        w hvReal
    have hCompletionCompatible :
        RingHom.comp (algebraMap ℝ ℂ) eRealField =
          RingHom.comp eComplexField
            (algebraMap v.Completion w.Completion) := by
      ext x
      exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hvReal x).trans
        (InfinitePlace.Completion.liesOver_extensionEmbedding_apply w v
          (φ := InfinitePlace.Completion.extensionEmbedding w) (x := x)).symm
    have hCompletionCompatibleSymm :=
      LocalClassFieldTheory.ringEquiv_compat_symm
        eRealField eComplexField hCompletionCompatible
    have hRealComplexNormTransport :
        (localNormSubgroup ℝ ℂ).map
            completionUnitsEquivRealUnits.symm.toMonoidHom =
          localNormSubgroup
            v.Completion w.Completion := by
      ext x
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        refine ⟨eComplexUnits.symm z, ?_⟩
        simpa [completionUnitsEquivRealUnits,
          eComplexUnits] using
          (LocalFieldTheory.normUnits_map_ringEquiv
            eRealField.symm eComplexField.symm
            hCompletionCompatibleSymm z).symm
      · rintro ⟨z, rfl⟩
        refine
          ⟨normUnits ℝ ℂ (eComplexUnits z),
            ⟨eComplexUnits z, rfl⟩, ?_⟩
        have hInverse :
            Units.mapEquiv eComplexField.symm.toMulEquiv
                (eComplexUnits z) = z := by
          change
            (Units.mapEquiv eComplexField.toMulEquiv).symm
                (eComplexUnits z) = z
          change eComplexUnits.symm (eComplexUnits z) = z
          exact eComplexUnits.symm_apply_apply z
        calc
          completionUnitsEquivRealUnits.symm
              (normUnits ℝ ℂ (eComplexUnits z)) =
            normUnits v.Completion w.Completion
              (Units.mapEquiv eComplexField.symm.toMulEquiv
                (eComplexUnits z)) := by
              simpa [completionUnitsEquivRealUnits] using
                LocalFieldTheory.normUnits_map_ringEquiv
                  eRealField.symm eComplexField.symm
                  hCompletionCompatibleSymm
                  (eComplexUnits z)
          _ = normUnits v.Completion w.Completion z := by
            rw [hInverse]
    simp only [chosenInfinitePlaceArtinMonoidHom,
      infinitePlaceArtinMonoidHomOfPlace,
      w, hUnramified]
    change
      MonoidHom.ker
          (signToGalois.comp
            (LocalClassFieldTheory.realUnitsSign.comp
              completionUnitsEquivRealUnits.toMonoidHom)) =
        localNormSubgroup
          v.Completion w.Completion
    calc
      MonoidHom.ker
          (signToGalois.comp
            (LocalClassFieldTheory.realUnitsSign.comp
              completionUnitsEquivRealUnits.toMonoidHom)) =
          MonoidHom.ker
            (LocalClassFieldTheory.realUnitsSign.comp
              completionUnitsEquivRealUnits.toMonoidHom) :=
        MonoidHom.ker_comp_of_injective _ _ hSignInjective
      _ =
          Subgroup.map completionUnitsEquivRealUnits.symm.toMonoidHom
            (MonoidHom.ker LocalClassFieldTheory.realUnitsSign) :=
        MonoidHom.ker_comp_mulEquiv
          LocalClassFieldTheory.realUnitsSign
          completionUnitsEquivRealUnits
      _ =
          Subgroup.map completionUnitsEquivRealUnits.symm.toMonoidHom
            (localNormSubgroup ℝ ℂ) := by
        rw [LocalClassFieldTheory.realUnitsSign_ker_eq_complexNormSubgroup]
      _ = localNormSubgroup v.Completion w.Completion :=
        hRealComplexNormTransport

end Galois

variable [IsAbelianGalois K L]

/-- The product of the actual archimedean local Artin homomorphisms
over the finite set of infinite places of `K`. -/
noncomputable def infinitePlaceGlobalArtinMonoidHom :
    IdeleGroup K →* (L ≃ₐ[K] L) :=
  ∏ v : InfinitePlace K,
    (chosenInfinitePlaceArtinMonoidHom
      (K := K) (L := L) v).comp
      (IdeleGroup.infiniteComponent v)

omit [NumberField L] in
/-- The archimedean global Artin product is continuous. -/
theorem infinitePlaceGlobalArtinMonoidHom_continuous :
    Continuous
      (infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)) := by
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.coe_finsetProd]
  have hprod :
      (∏ v : InfinitePlace K,
        ⇑((chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v).comp
          (IdeleGroup.infiniteComponent v))) =
        fun a : IdeleGroup K =>
          ∏ v : InfinitePlace K,
            chosenInfinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              (IdeleGroup.infiniteComponent v a) := by
    funext a
    simp only [Finset.prod_apply, MonoidHom.comp_apply]
  rw [hprod]
  apply continuous_finsetProd Finset.univ
  intro v _
  exact
    (chosenInfinitePlaceArtinMonoidHom_continuous
      (K := K) (L := L) v).comp
        (IdeleGroup.infiniteComponentContinuous v).continuous

omit [NumberField L] in
/-- The archimedean Artin product after an idele norm is the product,
over all infinite places upstairs, of the base local Artin maps applied
to the corresponding local field norms. -/
theorem infinitePlaceGlobalArtinMonoidHom_norm_eq_prod
    {M : Type w}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M) :
    let : ∀ W : InfinitePlace M,
        W.val.LiesOver
          (infinitePlaceBelow (K := K) W).val :=
      fun _ => ⟨rfl⟩
    infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) =
      ∏ W : InfinitePlace M,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L)
          (infinitePlaceBelow (K := K) W)
          (LocalFieldTheory.normUnits
            (infinitePlaceBelow
              (K := K) W).Completion
            W.Completion
            (IdeleGroup.infiniteComponent W a)) := by
  intro sharedOwner1
  classical
  let factor : InfinitePlace M → (L ≃ₐ[K] L) :=
    fun W =>
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L)
        (infinitePlaceBelow (K := K) W)
        (LocalFieldTheory.normUnits
          (infinitePlaceBelow
            (K := K) W).Completion
          W.Completion
          (IdeleGroup.infiniteComponent W a))
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.finsetProd_apply]
  change
    (∏ v : InfinitePlace K,
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (IdeleGroup.infiniteComponent v
          (IdeleGroup.norm K M a))) =
      ∏ W : InfinitePlace M, factor W
  calc
    (∏ v : InfinitePlace K,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.infiniteComponent v
            (IdeleGroup.norm K M a))) =
        ∏ v : InfinitePlace K,
          ∏ W ∈ Finset.univ with
              infinitePlaceBelow (K := K) W = v,
            factor W := by
      apply Finset.prod_congr rfl
      intro v _
      let vK := v.val
      let hvK : vK.IsNontrivial := v.isNontrivial
      let eAbove :=
        infinitePlaceAboveEquivExtension
          (K := K) (L := M) v
      let :=
        AlgebraicNumberTheory.Valuations.completionTensorDecomposition_extensionFintype
          (K := K) (L := M) vK hvK
      let : Fintype {W : InfinitePlace M //
          infinitePlaceBelow (K := K) W = v} :=
        Fintype.ofEquiv
          (AlgebraicNumberTheory.Valuations.AbsoluteValueExtension vK M)
          eAbove.symm
      let : ∀ W : {W : InfinitePlace M //
          infinitePlaceBelow (K := K) W = v},
          W.val.val.LiesOver v.val :=
        fun W =>
          ⟨congrArg (fun q : InfinitePlace K => q.val) W.property⟩
      rw [IdeleGroup.infiniteComponent_norm_eq_prod]
      rw [map_prod]
      symm
      rw [Finset.prod_subtype
        (p := fun W : InfinitePlace M =>
          infinitePlaceBelow (K := K) W = v)
        (s := Finset.univ.filter fun W : InfinitePlace M =>
          infinitePlaceBelow (K := K) W = v)
        (by
          intro W
          simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
      apply Finset.prod_congr rfl
      intro W _
      rcases W with ⟨W, rfl⟩
      rfl
    _ = ∏ W : InfinitePlace M, factor W :=
      Finset.prod_fiberwise
        Finset.univ
        (infinitePlaceBelow (K := K))
        factor

omit [NumberField L] in
/-- The archimedean part of the Artin norm--restriction field diamond.
Restriction of the upper infinite Artin product is the lower infinite Artin
product after the ordinary idele norm. -/
theorem infinitePlaceGlobalArtinMonoidHom_norm_restriction
    {K' : Type w} {L' : Type x}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L'] :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (infinitePlaceGlobalArtinMonoidHom
          (K := K') (L := L')) =
      (infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)).comp
        (IdeleGroup.norm K K') := by
  apply MonoidHom.ext
  intro a
  let : ∀ W : InfinitePlace K',
      W.val.LiesOver
        (infinitePlaceBelow
          (K := K) W).val :=
    fun _ => ⟨rfl⟩
  change
    ((AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K))
      (infinitePlaceGlobalArtinMonoidHom
        (K := K') (L := L') a) =
      infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K K' a)
  rw [infinitePlaceGlobalArtinMonoidHom_norm_eq_prod]
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.finsetProd_apply]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro W _
  exact
    DFunLike.congr_fun
      (chosenInfinitePlaceArtinMonoidHom_norm_restriction
        (K := K) (L := L) W)
      (IdeleGroup.infiniteComponent W a)

omit [NumberField L] in
/-- Every archimedean factor is trivial on a finite one-place idele. -/
@[simp]
theorem infinitePlaceGlobalArtinMonoidHom_finitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (finitePlaceIdele v x) =
  1 := by
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.finsetProd_apply]
  apply Finset.prod_eq_one
  intro w _
  change
    chosenInfinitePlaceArtinMonoidHom
      (K := K) (L := L) w
      (IdeleGroup.infiniteComponent w
        (finitePlaceIdele v x)) =
      1
  have hcomponent :
      IdeleGroup.infiniteComponent w
          (finitePlaceIdele v x) =
        (1 : w.Completionˣ) :=
    finitePlaceIdele_infiniteComponent v w x
  rw [hcomponent]
  exact map_one _

end Reciprocity
end GlobalClassFieldTheory
