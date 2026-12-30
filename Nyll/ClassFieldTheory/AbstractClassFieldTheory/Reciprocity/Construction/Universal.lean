/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.GroupTheory.RepresentationPowers
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.InfiniteUnitNormSubgroup
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.FiniteIntermediateFieldCompositum
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.FrobeniusFixedFieldAction
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.FrobeniusPowerFixedField
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.FrobeniusQuotientDescent

/-!
Proves the universal norm-descent argument from maximal-unramified units to finite intermediate
norm subgroups.
-/


@[expose] public section

universe uG uA

namespace ClassFormation

open KummerTheory

open CyclicCohomology

noncomputable section
open CategoryTheory
open scoped BigOperators
variable {G : Type uG} [Group G] [TopologicalSpace G]
namespace ValuationData
variable {D : DegreeData G} {A : Rep.{uA} ℤ G}

/-- The universal norm-descent lemma, first descent step: the maximal-unramified norm of `u`
is represented by a genuine unit over `K`. -/
theorem universalNormDescent_endpoint_descent
    (v : ValuationData D A) [IsTopologicalGroup G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (φ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (hφ : D.frobeniusExponent
      (K.toFiniteResidueAbstractField D) L hLK φ = 1)
    {ι : Type*} (s : Finset ι)
    (τ : ι →
      (D.extensionNormalizedDegreeContinuous
        (K.toFiniteResidueAbstractField D) L hLK).toMonoidHom.ker)
    (u : v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK))
    (uᵢ : ι → v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK))
    (hstar : D.frobeniusQuotientAction A K.field L hLK φ.val u.val - u.val =
      ∑ i ∈ s,
        (D.frobeniusQuotientAction A K.field L hLK (τ i).val (uᵢ i).val -
          (uᵢ i).val)) :
    let : Finite
        ((D.maximalUnramifiedField K.field).toSubgroup ⧸
          extensionSubgroup (D.maximalUnramifiedField K.field)
            (D.maximalUnramifiedField L)
            (D.maximalUnramifiedField_mono hLK)) :=
      D.maximalUnramifiedExtension_finite K.field L hLK
    ∃ aK : v.unitAddSubgroup K,
      fixedFieldInclusion A K.field (D.maximalUnramifiedField K.field)
        (D.maximalUnramifiedField_le K.field) aK.val =
        relativeNorm A (D.maximalUnramifiedField K.field)
          (D.maximalUnramifiedField L) (D.maximalUnramifiedField_mono hLK) u.val := by
  intro sharedOwner1
  have hfixed := D.maximalUnramifiedNorm_fixed_of_hstar A
    (K.toFiniteResidueAbstractField D) L hLK
    s φ.val τ u.val (fun i => (uᵢ i).val) hstar
  exact v.descend_maximalUnramifiedNorm_unit K L hLK φ hφ u.val u.property hfixed

private def descentPowerTower
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (φ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (hφ : D.frobeniusExponent
      (K.toFiniteResidueAbstractField D) L hLK φ = 1)
    (n : ℕ) (hn : 0 < n) : DegreeData.FrobeniusPowerFixedFieldTower D := by
  let KR := K.toFiniteResidueAbstractField D
  let σ := D.frobeniusPowerOfDegreeOne KR L hLK φ hφ n hn
  let σn := D.frobeniusPowerOfDegreeOne KR L hLK φ hφ (n * n)
    (Nat.mul_pos hn hn)
  let S := D.frobeniusFixedField KR L hLK σ
  let T := D.frobeniusFixedField KR L hLK σn
  let hTS := D.frobeniusPowerFixedField_le KR L hLK φ hφ n n hn hn
  let hSabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) S (le_baseField S)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK σ
  let hTabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) T (le_baseField T)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK σn
  let hTSfinite : Finite
      (S.toSubgroup ⧸ extensionSubgroup S T hTS) :=
    D.frobeniusPowerFixedField_finite KR L hLK φ hφ n n hn hn
  let ambientExtension : FiniteGaloisSubextension KR.field :=
    { field := L
      below := hLK
      normal := hLnormal
      finite := hLfinite }
  exact
    { ambientBase := KR
      ambient := ambientExtension
      frobenius := φ
      exponent_one := hφ
      n := n
      n_pos := hn
      baseAbsoluteFinite := hSabsolute
      fieldAbsoluteFinite := hTabsolute
      relativeFinite := hTSfinite }

private theorem exists_descent_support
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (φ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (hφ : D.frobeniusExponent
      (K.toFiniteResidueAbstractField D) L hLK φ = 1)
    {ι : Type*} (s : Finset ι)
    (τ : ι →
      (D.extensionNormalizedDegreeContinuous
        (K.toFiniteResidueAbstractField D) L hLK).toMonoidHom.ker)
    (u : v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK))
    (uᵢ : ι → v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK))
    (hstar : D.frobeniusQuotientAction A K.field L hLK φ.val u.val - u.val =
      ∑ i ∈ s,
        (D.frobeniusQuotientAction A K.field L hLK (τ i).val (uᵢ i).val -
          (uᵢ i).val))
    (M : FiniteIntermediateField (D.maximalUnramifiedField L) K.field) :
    ∃ P : FiniteIntermediateField (D.maximalUnramifiedField L) K.field,
      P.field.toSubgroup ≤ M.field.toSubgroup ∧ P.field.toSubgroup ≤ L.toSubgroup ∧
      (extensionSubgroup K.field P.field P.below).Normal ∧
      let tower := descentPowerTower K L hLK φ hφ P.quotientCard P.quotientCard_pos
      let SF := tower.toFrobeniusFixedFieldTower.base
      let ιs := {i : ι // i ∈ s}
      ∃ (uS : v.unitAddSubgroup SF) (uᵢS : ιs → v.unitAddSubgroup SF),
        uS.val.val = u.val.val ∧
        A.ρ (Quotient.out φ.val).val uS.val.val - uS.val.val =
          ∑ j : ιs,
            (A.ρ (Quotient.out (τ j.val).val).val (uᵢS j).val.val - (uᵢS j).val.val) := by
  classical
  let KR := K.toFiniteResidueAbstractField D
  let E := D.maximalUnramifiedField L
  let hEK := D.maximalUnramifiedField_le_of_le hLK
  let hEnormal : (extensionSubgroup K.field E hEK).Normal :=
    D.extensionSubgroup_maximalUnramifiedField_normal K.field L hLK
  rcases u.property with ⟨Mu, uMu, huMu⟩
  let ιs := {i : ι // i ∈ s}
  have huᵢsupport (j : ιs) := (uᵢ j.val).property
  choose Mi uMi huMi using huᵢsupport
  let ML : FiniteIntermediateField E K.field :=
    { field := L
      above := D.maximalUnramifiedField_le L
      below := hLK
      finite := hLfinite }
  let B₀ := M.compositum ML
  let B := B₀.compositum Mu
  obtain ⟨Q, hQB, hQMi⟩ :=
    FiniteIntermediateField.exists_common_compositum B
      (Finset.univ : Finset ιs) Mi
  let P := Q.galoisRefinement
  let hPQ : P.field.toSubgroup ≤ Q.field.toSubgroup :=
    Q.galoisRefinement_le_field
  let hPB : P.field.toSubgroup ≤ B.field.toSubgroup := hPQ.trans hQB
  let hPM : P.field.toSubgroup ≤ M.field.toSubgroup :=
    hPB.trans ((B₀.compositum_le_left Mu).trans (M.compositum_le_left ML))
  let hPL : P.field.toSubgroup ≤ L.toSubgroup :=
    hPB.trans ((B₀.compositum_le_left Mu).trans (M.compositum_le_right ML))
  let hPMu : P.field.toSubgroup ≤ Mu.field.toSubgroup :=
    hPB.trans (B₀.compositum_le_right Mu)
  let hPMi (j : ιs) : P.field.toSubgroup ≤ (Mi j).field.toSubgroup :=
    hPQ.trans (hQMi j (Finset.mem_univ j))
  let hPfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field P.field P.below) := P.finite
  let hPnormal : (extensionSubgroup K.field P.field P.below).Normal :=
    FiniteIntermediateField.galoisRefinement_normal Q
  let n := P.quotientCard
  have hn : 0 < n := P.quotientCard_pos
  let σ := D.frobeniusPowerOfDegreeOne KR L hLK φ hφ n hn
  let S := D.frobeniusFixedField KR L hLK σ
  let hSP : S.toSubgroup ≤ P.field.toSubgroup :=
    D.frobeniusPowerFixedField_le_finiteField KR L hLK P φ hφ
  let hSK := D.frobeniusFixedField_le KR L hLK σ
  let hSfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
    D.frobeniusFixedField_finite KR L hLK σ
  let SF := (descentPowerTower K L hLK φ hφ n hn).toFrobeniusFixedFieldTower.base
  let hSMu : S.toSubgroup ≤ Mu.field.toSubgroup := hSP.trans hPMu
  let hSMufinite : Finite
      (Mu.field.toSubgroup ⧸ extensionSubgroup Mu.field S hSMu) :=
    FiniteIntermediateField.finite_extension_of_le hSK Mu.below hSMu
  let : Finite
      ((Mu.toFiniteAbstractField K).field.toSubgroup ⧸
        extensionSubgroup (Mu.toFiniteAbstractField K).field S hSMu) := by
    change Finite
      (Mu.field.toSubgroup ⧸ extensionSubgroup Mu.field S hSMu)
    exact hSMufinite
  let ESMu : FiniteAbstractFieldExtension G :=
    FiniteAbstractFieldExtension.ofInclusion
      S (Mu.toFiniteAbstractField K) hSMu
  have hESMuField : ESMu.field = SF :=
    FiniteAbstractField.eq_of_field_eq _ _ rfl
  let uS : v.unitAddSubgroup SF :=
    hESMuField ▸ v.finiteUnitInclusion ESMu uMu
  let hSMi (j : ιs) : S.toSubgroup ≤ (Mi j).field.toSubgroup :=
    hSP.trans (hPMi j)
  let hSMifinite (j : ιs) : Finite
      ((Mi j).field.toSubgroup ⧸ extensionSubgroup (Mi j).field S (hSMi j)) :=
    FiniteIntermediateField.finite_extension_of_le hSK (Mi j).below (hSMi j)
  let hSMifiniteBundled (j : ιs) : Finite
      (((Mi j).toFiniteAbstractField K).field.toSubgroup ⧸
        extensionSubgroup ((Mi j).toFiniteAbstractField K).field S (hSMi j)) := by
    change Finite
      ((Mi j).field.toSubgroup ⧸
        extensionSubgroup (Mi j).field S (hSMi j))
    exact hSMifinite j
  let ESMi (j : ιs) : FiniteAbstractFieldExtension G :=
    FiniteAbstractFieldExtension.ofInclusion
      S ((Mi j).toFiniteAbstractField K) (hSMi j)
  have hESMiField (j : ιs) : (ESMi j).field = SF :=
    FiniteAbstractField.eq_of_field_eq _ _ rfl
  let uᵢS (j : ιs) : v.unitAddSubgroup SF :=
    hESMiField j ▸ v.finiteUnitInclusion (ESMi j) (uMi j)
  have huSval : uS.val.val = u.val.val := by
    have huMuVal := congrArg Subtype.val huMu
    change uMu.val.val = u.val.val at huMuVal
    have huStransport : uS.val.val = uMu.val.val := by
      dsimp only [uS]
      cases hESMuField
      rfl
    calc
      uS.val.val = uMu.val.val := huStransport
      _ = u.val.val := huMuVal
  have huᵢSval (j : ιs) : (uᵢS j).val.val = (uᵢ j.val).val.val := by
    have huMiVal := congrArg Subtype.val (huMi j)
    change (uMi j).val.val = (uᵢ j.val).val.val at huMiVal
    have huᵢStransport : (uᵢS j).val.val = (uMi j).val.val := by
      dsimp only [uᵢS]
      cases hESMiField j
      rfl
    calc
      (uᵢS j).val.val = (uMi j).val.val := huᵢStransport
      _ = (uᵢ j.val).val.val := huMiVal
  have hstarVal :
      (D.frobeniusQuotientAction A K.field L hLK φ.val u.val).val - u.val.val =
        ∑ i ∈ s,
          ((D.frobeniusQuotientAction A K.field L hLK (τ i).val (uᵢ i).val).val -
            (uᵢ i).val.val) := by
    have h := congrArg
      (AddSubgroup.subtype
        (ambientFixedAddSubgroup A (D.maximalUnramifiedField L))) hstar
    rw [map_sub, map_sum] at h
    exact h
  simp_rw [D.frobeniusQuotientAction_coe_out] at hstarVal
  have hstarS :
      A.ρ (Quotient.out φ.val).val uS.val.val - uS.val.val =
        ∑ j : ιs,
          (A.ρ (Quotient.out (τ j.val).val).val (uᵢS j).val.val - (uᵢS j).val.val) := by
    rw [huSval]
    calc
      A.ρ (Quotient.out φ.val).val u.val.val - u.val.val =
          ∑ i ∈ s,
            (A.ρ (Quotient.out (τ i).val).val (uᵢ i).val.val - (uᵢ i).val.val) := hstarVal
      _ = ∑ j : ιs,
            (A.ρ (Quotient.out (τ j.val).val).val (uᵢ j.val).val.val -
              (uᵢ j.val).val.val) :=
        Finset.sum_subtype s (fun _ => Iff.rfl) _
      _ = _ := by simp_rw [huᵢSval]
  exact ⟨P, hPM, hPL, hPnormal, uS, uᵢS, huSval, hstarS⟩

private theorem descent_of_norm_add_multiple
    (v : ValuationData D A) [IsTopologicalGroup G]
    (K : FiniteAbstractField G) (E : ClosedSubgroup G)
    (M P : FiniteIntermediateField E K.field)
    (hPM : P.field.toSubgroup ≤ M.field.toSubgroup)
    (SF : FiniteAbstractField G)
    (hSP : SF.field.toSubgroup ≤ P.field.toSubgroup)
    (hSK : SF.field.toSubgroup ≤ K.field.toSubgroup)
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field SF.field hSK)]
    (yS : v.unitAddSubgroup SF) (aK zK : v.unitAddSubgroup K)
    (hbaseRelation : aK.val = relativeNorm A K.field SF.field hSK yS.val +
      P.quotientCard • zK.val) :
    aK.val ∈ v.finiteIntermediateUnitNormRange E K M := by
  let S := SF.field
  let : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field P.field P.below) := P.finite
  let n := P.quotientCard
  let hPSfinite : Finite
      (P.field.toSubgroup ⧸ extensionSubgroup P.field S hSP) :=
    FiniteIntermediateField.finite_extension_of_le hSK P.below hSP
  let : Finite
      ((P.toFiniteAbstractField K).field.toSubgroup ⧸
        extensionSubgroup (P.toFiniteAbstractField K).field S hSP) := by
    change Finite
      (P.field.toSubgroup ⧸ extensionSubgroup P.field S hSP)
    exact hPSfinite
  let EPS : FiniteAbstractFieldExtension G :=
    FiniteAbstractFieldExtension.ofInclusion
      S (P.toFiniteAbstractField K) hSP
  let yP : v.unitAddSubgroup (P.toFiniteAbstractField K) := by
    exact v.finiteUnitNorm EPS yS
  let EP := P.toFiniteAbstractFieldExtension K
  let zP : v.unitAddSubgroup (P.toFiniteAbstractField K) :=
    v.finiteUnitInclusion EP zK
  let aP : v.unitAddSubgroup (P.toFiniteAbstractField K) := yP + zP
  let FT : DegreeData.FiniteTower G := {
    top := S
    middle := P.field
    base := K.field
    top_le_middle := hSP
    middle_le_base := P.below
    finiteTopQuotient := hPSfinite
    finiteBaseQuotient := P.finite }
  have hnDegree : (EP.degree : ℕ) = n := by
    change (EP.toFiniteAbstractExtension.degree : ℕ) = n
    rw [EP.toFiniteAbstractExtension.degree_coe]
    change
      Nat.card
        (K.field.toSubgroup ⧸ extensionSubgroup K.field P.field P.below) = n
    rfl
  let yPraw : ambientFixedAddSubgroup A P.field :=
    ⟨yP.val.val, by
      intro g
      apply yP.val.property⟩
  let zPraw : ambientFixedAddSubgroup A P.field :=
    ⟨zP.val.val, by
      intro g
      apply zP.val.property⟩
  let aPraw : ambientFixedAddSubgroup A P.field :=
    ⟨aP.val.val, by
      intro g
      apply aP.val.property⟩
  have haPnorm : relativeNorm A K.field P.field P.below aP.val = aK.val := by
    change relativeNorm A K.field P.field P.below aPraw = aK.val
    have haPraw : aPraw = yPraw + zPraw := by
      apply Subtype.ext
      rfl
    rw [haPraw, map_add]
    have hyTower := FT.norm_trans_apply A yS.val
    have hzNorm := relativeNorm_fixedFieldInclusion A
      EP.toFiniteAbstractExtension zK.val
    change relativeNorm A K.field P.field P.below
        (fixedFieldInclusion A K.field P.field P.below zK.val) =
      (EP.degree : ℕ) • zK.val at hzNorm
    change relativeNorm A K.field P.field P.below yPraw +
      relativeNorm A K.field P.field P.below zPraw = aK.val
    change relativeNorm A K.field P.field P.below
        (relativeNorm A P.field S hSP yS.val) +
      relativeNorm A K.field P.field P.below
        (fixedFieldInclusion A K.field P.field P.below zK.val) = aK.val
    rw [hyTower]
    rw [hzNorm, hnDegree]
    exact hbaseRelation.symm
  exact v.mem_finiteIntermediateUnitNormRange_of_overfield
    E K M P hPM aP aK.val haPnorm

private theorem corrected_norm_relation
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (φ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (hφ : D.frobeniusExponent
      (K.toFiniteResidueAbstractField D) L hLK φ = 1)
    (n : ℕ) (hn : 0 < n)
    (u : v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK))
    (uS : v.unitAddSubgroup
      (descentPowerTower K L hLK φ hφ n hn).toFrobeniusFixedFieldTower.base)
    (huSval : uS.val.val = u.val.val)
    (uBar yBar : v.unitAddSubgroup
      (descentPowerTower K L hLK φ hφ n hn).toFrobeniusFixedFieldTower.field)
    (huBar : let T := (descentPowerTower K L hLK φ hφ n hn).toFrobeniusFixedFieldTower
             relativeNorm A T.extension.base.field T.extension.field.field
               T.extension.below uBar.val = uS.val) :
    let : Finite
        ((D.maximalUnramifiedField K.field).toSubgroup ⧸
          extensionSubgroup (D.maximalUnramifiedField K.field)
            (D.maximalUnramifiedField L)
            (D.maximalUnramifiedField_mono hLK)) :=
      D.maximalUnramifiedExtension_finite K.field L hLK
    let KR := K.toFiniteResidueAbstractField D
    let I := D.maximalUnramifiedField K.field
    let E := D.maximalUnramifiedField L
    let hEI := D.maximalUnramifiedField_mono hLK
    let N := relativeNorm A I E hEI
    let J := fixedFieldInclusion A I E hEI
    let σ := D.frobeniusPowerOfDegreeOne KR L hLK φ hφ n hn
    let σn := D.frobeniusPowerOfDegreeOne KR L hLK φ hφ (n * n)
      (Nat.mul_pos hn hn)
    let S := D.frobeniusFixedField KR L hLK σ
    let T := D.frobeniusFixedField KR L hLK σn
    let hTE := D.fieldInertia_le_frobeniusFixedField KR L hLK σn
    let hSE := D.fieldInertia_le_frobeniusFixedField KR L hLK σ
    let uBarE := fixedFieldInclusion A T E hTE uBar.val
    let yBarE := fixedFieldInclusion A T E hTE yBar.val
    let φnyBarE := D.frobeniusPowerSum A K.field L hLK φ.val n yBarE
    let w := uBarE - φnyBarE
    D.frobeniusQuotientAction A K.field L hLK φ.val (J (N w)) = J (N w) →
    ∃ yS : v.unitAddSubgroup
        (descentPowerTower K L hLK φ hφ n hn).toFrobeniusFixedFieldTower.base,
      J (N u.val) = J (N (D.frobeniusPowerSum A K.field L hLK φ.val n
        (fixedFieldInclusion A S E hSE yS.val))) + n • J (N w) := by
  classical
  intro hfin KR I E hEI N J σ σn S T hTE hSE uBarE yBarE φnyBarE w hfixedZ
  let hTS := D.frobeniusPowerFixedField_le KR L hLK φ hφ n n hn hn
  let hTSfinite : Finite
      (S.toSubgroup ⧸ extensionSubgroup S T hTS) :=
    D.frobeniusPowerFixedField_finite KR L hLK φ hφ n n hn hn
  let : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) T (le_baseField T)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK σn
  let powerTower := descentPowerTower K L hLK φ hφ n hn
  let fixedTower := powerTower.toFrobeniusFixedFieldTower
  let finiteFixedTower :=
    powerTower.toFiniteAmbientFrobeniusFixedFieldTower
  let SF := fixedTower.base
  let TF := fixedTower.field
  have hφσ : φ.val * σ.val = σ.val * φ.val :=
    powerTower.frobenius_commute_base
  have hφσn : φ.val * σn.val = σn.val * φ.val :=
    powerTower.frobenius_commute_field
  let powerT : ambientFixedAddSubgroup A T :=
    ∑ i : Fin n, D.frobeniusFixedFieldAction A KR L hLK σn
      (φ.val ^ i.val) (Commute.pow_left hφσn i.val) yBar.val
  let powerTUnit : v.unitAddSubgroup TF :=
    ∑ i : Fin n, v.frobeniusFixedFieldUnitAction KR L hLK σn
      (φ.val ^ i.val) (Commute.pow_left hφσn i.val) yBar
  have hpowerTUnit : powerTUnit.val = powerT :=
    map_sum (v.unitAddSubgroup TF).subtype
      (fun i : Fin n => v.frobeniusFixedFieldUnitAction KR L hLK σn
        (φ.val ^ i.val) (Commute.pow_left hφσn i.val) yBar) Finset.univ
  let wBar : v.unitAddSubgroup TF := uBar - powerTUnit
  have hwBarIncl : fixedFieldInclusion A T E hTE wBar.val = w := by
    have hpIncl := D.fixedFieldPowerSum_inclusion A KR L hLK σn
      φ.val hφσn n yBar.val
    apply Subtype.ext
    have hpVal := congrArg Subtype.val hpIncl
    change uBar.val.val - powerTUnit.val.val = uBar.val.val - φnyBarE.val
    rw [hpowerTUnit]
    exact congrArg (fun z => uBar.val.val - z) hpVal
  let EST : FiniteAbstractFieldExtension G := fixedTower.extension
  let yS : v.unitAddSubgroup SF := v.finiteUnitNorm EST yBar
  let uSraw : ambientFixedAddSubgroup A S := uS.val
  let ySraw : ambientFixedAddSubgroup A S := yS.val
  let uBarraw : ambientFixedAddSubgroup A T := uBar.val
  let wBarraw : ambientFixedAddSubgroup A T := wBar.val
  let powerS : ambientFixedAddSubgroup A S :=
    ∑ i : Fin n, D.frobeniusFixedFieldAction A KR L hLK σ
      (φ.val ^ i.val) (Commute.pow_left hφσ i.val) ySraw
  have hpowerNorm := D.fixedFieldPowerSum_relativeNorm A KR L hLK
    σ σn hTS φ.val hφσ hφσn n yBar.val
  have huBarraw : relativeNorm A S T hTS uBarraw = uSraw := by
    apply Subtype.ext
    have h := congrArg Subtype.val huBar
    change
      (relativeNorm A S T hTS uBar.val).val = uS.val.val at h
    change
      (relativeNorm A S T hTS uBarraw).val = uSraw.val
    exact h
  have hySraw : relativeNorm A S T hTS yBar.val = ySraw := by
    apply Subtype.ext
    rfl
  have hpowerNormRaw : relativeNorm A S T hTS powerT = powerS := by
    simpa [powerT, powerS, S, T, σ, σn, hySraw] using hpowerNorm
  have hwBarNorm : relativeNorm A S T hTS wBarraw = uSraw - powerS := by
    have hwBarCoe : wBarraw = uBarraw - powerT := by
      apply Subtype.ext
      change uBar.val.val - powerTUnit.val.val = uBar.val.val - powerT.val
      exact congrArg (fun z => uBar.val.val - z)
        (congrArg Subtype.val hpowerTUnit)
    rw [hwBarCoe]
    rw [map_sub, huBarraw]
    exact congrArg (fun z => uSraw - z) hpowerNormRaw
  obtain ⟨gS, hgClosure, _hgDegree, hg⟩ :=
    D.frobeniusPowerFixedField_generator KR L hLK φ hφ n n hn hn
  let fixedGenerator :
      finiteFixedTower.toFrobeniusFixedFieldTower.CyclicGenerator :=
    { element := gS
      mapsToFrobenius := hgClosure
      generates := hg }
  have hcard := D.frobeniusPowerFixedField_quotientCard
    KR L hLK φ hφ n n hn hn
  have hdegree : (finiteFixedTower.extension.degree : ℕ) = n := by
    calc
      (finiteFixedTower.extension.degree : ℕ) =
          Nat.card
            finiteFixedTower.extension.toFiniteAbstractExtension.quotient :=
        finiteFixedTower.extension.toFiniteAbstractExtension.degree_coe
      _ = n := hcard
  have hnormW := v.maximalNorm_relativeNorm_fixedTower
    finiteFixedTower fixedGenerator n hdegree wBar
  have hnormWraw :
      J (N (fixedFieldInclusion A S E hSE
        (relativeNorm A S T hTS wBarraw))) =
      D.frobeniusPowerSum A K.field L hLK σ.val n
        (J (N (fixedFieldInclusion A T E hTE wBarraw))) := by
    change
      J (N (fixedFieldInclusion A S E hSE
        (relativeNorm A S T hTS wBar.val))) =
      D.frobeniusPowerSum A K.field L hLK σ.val n
        (J (N (fixedFieldInclusion A T E hTE wBar.val))) at hnormW
    exact hnormW
  have hσfixedZ : D.frobeniusQuotientAction A K.field L hLK σ.val (J (N w)) =
      J (N w) := by
    let B := D.frobeniusQuotientRepresentation A K.field L hLK
    have hpow := rep_action_pow_fixed
      B φ.val (J (N w)) hfixedZ n
    change D.frobeniusQuotientAction A K.field L hLK
      (φ.val ^ n) (J (N w)) = J (N w) at hpow
    simpa only [σ, D.frobeniusPowerOfDegreeOne_coe] using hpow
  have hpowerZ : D.frobeniusPowerSum A K.field L hLK σ.val n (J (N w)) =
      n • J (N w) :=
    D.frobeniusPowerSum_eq_nsmul_of_fixed A K.field L hLK
      σ.val n (J (N w)) hσfixedZ
  have hnormW' :
      J (N (fixedFieldInclusion A S E hSE (uSraw - powerS))) =
        n • J (N w) := by
    rw [← hwBarNorm, hnormWraw]
    have hwBarInclRaw : fixedFieldInclusion A T E hTE wBarraw = w := by
      apply Subtype.ext
      exact congrArg Subtype.val hwBarIncl
    rw [hwBarInclRaw, hpowerZ]
  have hpowerSIncl := D.fixedFieldPowerSum_inclusion A KR L hLK σ
    φ.val hφσ n ySraw
  have huSIncl : fixedFieldInclusion A S E hSE uSraw = u.val := by
    apply Subtype.ext
    change uSraw.val = u.val.val
    exact huSval
  have hnormRelationE :
      J (N u.val) =
        J (N (D.frobeniusPowerSum A K.field L hLK φ.val n
          (fixedFieldInclusion A S E hSE ySraw))) + n • J (N w) := by
    have h := hnormW'
    simp only [map_sub] at h
    rw [huSIncl, hpowerSIncl] at h
    calc
      J (N u.val) = n • J (N w) +
          J (N (D.frobeniusPowerSum A K.field L hLK φ.val n
            (fixedFieldInclusion A S E hSE ySraw))) :=
        sub_eq_iff_eq_add.mp h
      _ = _ := add_comm _ _
  exact ⟨yS, hnormRelationE⟩

/-- The universal norm-descent lemma, finite target step.  After placing the finite support in a
common finite Galois overfield, the descended unit is a norm from every
prescribed finite intermediate field. -/
theorem universalNormDescent_mem_finiteUnitNormRange
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (φ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (hφ : D.frobeniusExponent
      (K.toFiniteResidueAbstractField D) L hLK φ = 1)
    {ι : Type*} (s : Finset ι)
    (τ : ι →
      (D.extensionNormalizedDegreeContinuous
        (K.toFiniteResidueAbstractField D) L hLK).toMonoidHom.ker)
    (u : v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK))
    (uᵢ : ι → v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK))
    (hstar : D.frobeniusQuotientAction A K.field L hLK φ.val u.val - u.val =
      ∑ i ∈ s,
        (D.frobeniusQuotientAction A K.field L hLK (τ i).val (uᵢ i).val -
          (uᵢ i).val))
    (aK : v.unitAddSubgroup K)
    (haK :
      letI : Finite
          ((D.maximalUnramifiedField K.field).toSubgroup ⧸
            extensionSubgroup (D.maximalUnramifiedField K.field)
              (D.maximalUnramifiedField L)
              (D.maximalUnramifiedField_mono hLK)) :=
        D.maximalUnramifiedExtension_finite K.field L hLK
      fixedFieldInclusion A K.field (D.maximalUnramifiedField K.field)
        (D.maximalUnramifiedField_le K.field) aK.val =
        relativeNorm A (D.maximalUnramifiedField K.field)
          (D.maximalUnramifiedField L) (D.maximalUnramifiedField_mono hLK) u.val)
    (M : FiniteIntermediateField (D.maximalUnramifiedField L) K.field) :
    aK.val ∈ v.finiteIntermediateUnitNormRange
      (D.maximalUnramifiedField L) K M := by
  classical
  let : Finite
      ((D.maximalUnramifiedField K.field).toSubgroup ⧸
        extensionSubgroup (D.maximalUnramifiedField K.field)
          (D.maximalUnramifiedField L)
          (D.maximalUnramifiedField_mono hLK)) :=
    D.maximalUnramifiedExtension_finite K.field L hLK
  let KR := K.toFiniteResidueAbstractField D
  let I := D.maximalUnramifiedField K.field
  let E := D.maximalUnramifiedField L
  let hEI := D.maximalUnramifiedField_mono hLK
  let N := relativeNorm A I E hEI
  let J := fixedFieldInclusion A I E hEI
  let hEK := D.maximalUnramifiedField_le_of_le hLK
  let ιs := {i : ι // i ∈ s}
  obtain ⟨P, hPM, hPL, hPnormal, uS, uᵢS, huSval, hstarS⟩ :=
    exists_descent_support v K L hLK φ hφ s τ u uᵢ hstar M
  let hPfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field P.field P.below) := P.finite
  let n := P.quotientCard
  have hn : 0 < n := P.quotientCard_pos
  let σ := D.frobeniusPowerOfDegreeOne KR L hLK φ hφ n hn
  let σn := D.frobeniusPowerOfDegreeOne KR L hLK φ hφ (n * n)
    (Nat.mul_pos hn hn)
  let S := D.frobeniusFixedField KR L hLK σ
  let T := D.frobeniusFixedField KR L hLK σn
  let hSP : S.toSubgroup ≤ P.field.toSubgroup :=
    D.frobeniusPowerFixedField_le_finiteField KR L hLK P φ hφ
  let hSK := D.frobeniusFixedField_le KR L hLK σ
  let hTE := D.fieldInertia_le_frobeniusFixedField KR L hLK σn
  let hSE := D.fieldInertia_le_frobeniusFixedField KR L hLK σ
  let hSfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
    D.frobeniusFixedField_finite KR L hLK σ
  let : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) T (le_baseField T)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK σn
  let powerTower := descentPowerTower K L hLK φ hφ n hn
  let fixedTower := powerTower.toFrobeniusFixedFieldTower
  let SF := fixedTower.base
  let TF := fixedTower.field
  let τs : ιs →
      (D.extensionNormalizedDegreeContinuous KR L hLK).toMonoidHom.ker :=
    fun j => τ j.val
  have hφσ : φ.val * σ.val = σ.val * φ.val :=
    powerTower.frobenius_commute_base
  have hφσn : φ.val * σn.val = σn.val * φ.val :=
    powerTower.frobenius_commute_field
  have hτσ (j : ιs) : (τs j).val * (φ.val ^ n) =
      (φ.val ^ n) * (τs j).val := by
    exact (D.quotientPower_card_commutes_degreeZero KR L hLK P hPL
      φ.val (τs j).val (τs j).property).symm
  have hτσn (j : ιs) : (τs j).val * (φ.val ^ (n * n)) =
      (φ.val ^ (n * n)) * (τs j).val := by
    have hcomm : Commute (τs j).val (φ.val ^ n) := hτσ j
    simpa only [pow_mul] using (hcomm.pow_right n).eq
  have hσσn : σ.val * σn.val = σn.val * σ.val :=
    fixedTower.commute
  obtain ⟨uBar, uBarᵢ, yBar, huBar, huBarᵢ, hyBar⟩ :=
    v.universalNormDescent_fixedTower_solution hAxiom powerTower
      (Finset.univ : Finset ιs) τs hτσ hτσn uS uᵢS hstarS
  let uBarE := fixedFieldInclusion A T E hTE uBar.val
  let uBarᵢE := fun j : ιs => fixedFieldInclusion A T E hTE (uBarᵢ j).val
  let yBarE := fixedFieldInclusion A T E hTE yBar.val
  let φnyBarE := D.frobeniusPowerSum A K.field L hLK φ.val n yBarE
  let w := uBarE - φnyBarE
  have hstarW := v.universalNormDescent_correctedEquation KR L hLK σ σn
    (Finset.univ : Finset ιs) φ.val hφσn (fun j => (τs j).val) hτσn
      hσσn n rfl uBar uBarᵢ yBar hyBar
  have huBarEmem : uBarE ∈ v.infiniteUnitAddSubgroup E K hEK := by
    let MT := D.frobeniusFixedIntermediateField KR L hLK σn
    have hTFMT : TF = MT.toFiniteAbstractField K :=
      FiniteAbstractField.eq_of_field_eq _ _ rfl
    let uBarMT : v.unitAddSubgroup (MT.toFiniteAbstractField K) :=
      hTFMT ▸ uBar
    refine ⟨MT, uBarMT, ?_⟩
    apply Subtype.ext
    change uBarMT.val.val = uBar.val.val
    dsimp only [uBarMT]
  have hyBarEmem : yBarE ∈ v.infiniteUnitAddSubgroup E K hEK := by
    let MT := D.frobeniusFixedIntermediateField KR L hLK σn
    have hTFMT : TF = MT.toFiniteAbstractField K :=
      FiniteAbstractField.eq_of_field_eq _ _ rfl
    let yBarMT : v.unitAddSubgroup (MT.toFiniteAbstractField K) :=
      hTFMT ▸ yBar
    refine ⟨MT, yBarMT, ?_⟩
    apply Subtype.ext
    change yBarMT.val.val = yBar.val.val
    dsimp only [yBarMT]
  have hφnyMem : φnyBarE ∈ v.infiniteUnitAddSubgroup E K hEK :=
    v.frobeniusPowerSum_mem_infiniteUnit_universalNormDescent K L hLK φ.val n yBarE hyBarEmem
  have hwMem : w ∈ v.infiniteUnitAddSubgroup E K hEK :=
    (v.infiniteUnitAddSubgroup E K hEK).sub_mem huBarEmem hφnyMem
  have hfixedZ := D.maximalUnramifiedNorm_fixed_of_hstar A KR L hLK
    (Finset.univ : Finset ιs) φ.val τs w uBarᵢE hstarW
  obtain ⟨zK, hzK⟩ :=
    v.descend_maximalUnramifiedNorm_unit K L hLK φ hφ w hwMem hfixedZ
  obtain ⟨yS, hnormRelationE⟩ :=
    corrected_norm_relation v K L hLK φ hφ n hn u uS huSval uBar yBar huBar hfixedZ
  let ySraw : ambientFixedAddSubgroup A S := yS.val
  have hFrobeniusNormIdentity := (D.frobeniusNormIdentities A KR L hLK φ σ hφ ySraw).1
  have hbaseRelation :
      aK.val = relativeNorm A K.field S hSK ySraw + n • zK.val := by
    apply Subtype.ext
    have haKval := congrArg Subtype.val haK
    have hzKval := congrArg Subtype.val hzK
    have hrelVal := congrArg Subtype.val hnormRelationE
    have h53 := hFrobeniusNormIdentity
    have h53' :
        (N (D.frobeniusPowerSum A K.field L hLK φ.val n
          (fixedFieldInclusion A S E hSE ySraw))).val =
          (relativeNorm A K.field S hSK ySraw).val := by
      have h53' := h53.symm
      have hσexp : D.frobeniusExponent KR L hLK σ = n :=
        D.frobeniusExponent_powerOfDegreeOne KR L hLK φ hφ n hn
      rw [hσexp] at h53'
      change
        (N (D.frobeniusPowerSum A K.field L hLK φ.val n
          (fixedFieldInclusion A S E hSE ySraw))).val =
          (relativeNorm A K.field S hSK ySraw).val at h53'
      exact h53'
    change aK.val.val =
      (relativeNorm A K.field S hSK ySraw).val + n • zK.val.val
    change aK.val.val = (N u.val).val at haKval
    change zK.val.val = (N w).val at hzKval
    change (N u.val).val =
      (N (D.frobeniusPowerSum A K.field L hLK φ.val n
        (fixedFieldInclusion A S E hSE ySraw))).val + n • (N w).val at hrelVal
    rw [haKval, hrelVal, ← hzKval]
    rw [h53']
  let : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field SF.field hSK) := hSfinite
  exact descent_of_norm_add_multiple v K E M P hPM SF hSP hSK yS aK zK hbaseRelation

/-- **The universal norm-descent lemma.**  A finite Frobenius coboundary
relation for an infinite-level unit forces its maximal-unramified norm to
descend to a `K`-unit which is a unit norm from every finite intermediate
field. -/
theorem universalNormDescent
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (φ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (hφ : D.frobeniusExponent
      (K.toFiniteResidueAbstractField D) L hLK φ = 1)
    {ι : Type*} (s : Finset ι)
    (τ : ι →
      (D.extensionNormalizedDegreeContinuous
        (K.toFiniteResidueAbstractField D) L hLK).toMonoidHom.ker)
    (u : v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK))
    (uᵢ : ι → v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK))
    (hstar : D.frobeniusQuotientAction A K.field L hLK φ.val u.val - u.val =
      ∑ i ∈ s,
        (D.frobeniusQuotientAction A K.field L hLK (τ i).val (uᵢ i).val -
          (uᵢ i).val)) :
    let : Finite
        ((D.maximalUnramifiedField K.field).toSubgroup ⧸
          extensionSubgroup (D.maximalUnramifiedField K.field)
            (D.maximalUnramifiedField L)
            (D.maximalUnramifiedField_mono hLK)) :=
      D.maximalUnramifiedExtension_finite K.field L hLK
    ∃ aK : v.unitAddSubgroup K,
      fixedFieldInclusion A K.field (D.maximalUnramifiedField K.field)
          (D.maximalUnramifiedField_le K.field) aK.val =
        relativeNorm A (D.maximalUnramifiedField K.field)
          (D.maximalUnramifiedField L)
          (D.maximalUnramifiedField_mono hLK) u.val ∧
      aK.val ∈ v.infiniteUnitNormSubgroup (D.maximalUnramifiedField L) K := by
  intro sharedOwner1
  obtain ⟨aK, haK⟩ := v.universalNormDescent_endpoint_descent K L hLK φ hφ
    s τ u uᵢ hstar
  refine ⟨aK, haK, ?_⟩
  rw [v.mem_infiniteUnitNormSubgroup_iff]
  intro M
  exact v.universalNormDescent_mem_finiteUnitNormRange hAxiom K L hLK φ hφ
    s τ u uᵢ hstar aK haK M

end ValuationData

end
end ClassFormation
