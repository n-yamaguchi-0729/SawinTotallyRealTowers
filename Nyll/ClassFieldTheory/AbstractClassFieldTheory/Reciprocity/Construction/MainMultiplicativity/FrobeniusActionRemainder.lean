/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.FrobeniusDescent
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.Universal
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.TransferOrbitClosure

/-!
# Frobenius action remainders

This file develops the Frobenius exponent, conjugation, quotient-action, and
action-remainder identities used by reciprocity-map multiplicativity.
-/



@[expose] public section

universe u uA

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory

section frobeniusAlgebra

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- The exponent is additive under multiplication in the Frobenius
semigroup. -/
@[simp]
theorem frobeniusExponent_mul (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ₁ σ₂ : D.FrobeniusElements K L hLK) :
    D.frobeniusExponent K L hLK (σ₁ * σ₂) =
      D.frobeniusExponent K L hLK σ₁ +
      D.frobeniusExponent K L hLK σ₂ := by
  apply proCIntegerOne_pow_nat_injective
  calc
    (Multiplicative.ofAdd (1 : ZHat)) ^
        D.frobeniusExponent K L hLK (σ₁ * σ₂) =
      D.extensionNormalizedDegree K L hLK (σ₁ * σ₂).val :=
        (D.extensionNormalizedDegree_frobenius_eq_pow K L hLK
          (σ₁ * σ₂)).symm
    _ = D.extensionNormalizedDegree K L hLK σ₁.val *
        D.extensionNormalizedDegree K L hLK σ₂.val := by
      rw [frobeniusMul_coe, map_mul]
    _ = (Multiplicative.ofAdd (1 : ZHat)) ^
            D.frobeniusExponent K L hLK σ₁ *
        (Multiplicative.ofAdd (1 : ZHat)) ^
            D.frobeniusExponent K L hLK σ₂ := by
      rw [D.extensionNormalizedDegree_frobenius_eq_pow,
        D.extensionNormalizedDegree_frobenius_eq_pow]
    _ = (Multiplicative.ofAdd (1 : ZHat)) ^
            (D.frobeniusExponent K L hLK σ₁ +
              D.frobeniusExponent K L hLK σ₂) := by
      rw [pow_add]

end DegreeData

end frobeniusAlgebra

section frobeniusQuotientActions

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- A Frobenius element fixes the elements of its actual fixed field,
viewed inside `A_{\widetilde L}`. -/
theorem frobeniusQuotientAction_fixedFieldInclusion (D : DegreeData G)
    (A : Rep.{uA} ℤ G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (a : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ)) :
    D.frobeniusQuotientAction A K.field L hLK σ.val
        (fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
          (D.maximalUnramifiedField L)
          (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a) =
      fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
        (D.maximalUnramifiedField L)
        (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a := by
  let k : K.field.toSubgroup := Quotient.out σ.val
  have hσk : σ.val = QuotientGroup.mk k := (Quotient.out_eq' σ.val).symm
  have hσClosure : σ.val ∈
      (D.frobeniusClosure K L hLK σ).toSubgroup := by
    exact Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨(), rfl⟩)
  have hkFixed : k ∈ D.frobeniusFixedSubgroupWithin K L hLK σ := by
    change QuotientGroup.mk k ∈
      (D.frobeniusClosure K L hLK σ).toSubgroup
    rw [← hσk]
    exact hσClosure
  rw [← D.extensionSubgroup_frobeniusFixedField K L hLK σ] at hkFixed
  obtain ⟨s, hs⟩ := hkFixed
  rw [hσk]
  apply Subtype.ext
  change A.ρ k.val a.val = a.val
  let sFixed : (D.frobeniusFixedField K L hLK σ).toSubgroup :=
    ⟨s.val, ⟨s, hs.1, rfl⟩⟩
  have hsval : sFixed.val = k.val := hs.2
  rw [← hsval]
  exact a.property sFixed

end DegreeData

end frobeniusQuotientActions

section actionRemainderAlgebra

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- For the left `Rep` action, the remainder corresponding to the
right-action notation is `φⁿσ⁻¹`. -/
def frobeniusActionRemainder (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK) :
    K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK :=
  φ.val ^ D.frobeniusExponent K L hLK σ * σ.val⁻¹

/-- If `φ` has Frobenius exponent one, its action remainder has normalized
degree zero. -/
theorem frobeniusActionRemainder_mem_degreeKernel (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK)
    (hφ : D.frobeniusExponent K L hLK φ = 1) :
    D.frobeniusActionRemainder K L hLK φ σ ∈
      (D.extensionNormalizedDegreeContinuous K L hLK).toMonoidHom.ker := by
  change D.extensionNormalizedDegree K L hLK
      (φ.val ^ D.frobeniusExponent K L hLK σ * σ.val⁻¹) = 1
  rw [map_mul, map_pow, map_inv,
    D.extensionNormalizedDegree_frobenius_eq_pow K L hLK σ,
    D.extensionNormalizedDegree_frobenius_eq_pow K L hLK φ, hφ,
    pow_one, mul_inv_cancel]

/-- Conjugate adapted to the left action:
`σ₄ˡ = φⁿ²σ₁φ⁻ⁿ²`. -/
def frobeniusActionConjugate (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK) (m : ℕ) :
    D.FrobeniusElements K L hLK := by
  let n := D.frobeniusExponent K L hLK σ
  refine ⟨φ.val ^ m * σ.val * φ.val⁻¹ ^ m, n,
    D.frobeniusExponent_pos K L hLK σ, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_inv,
    D.extensionNormalizedDegree_frobenius_eq_pow K L hLK σ]
  simp only [inv_pow, mul_assoc, mul_inv_cancel_comm_assoc, n]

/-- The underlying quotient element of the Frobenius action conjugate. -/
@[simp]
theorem frobeniusActionConjugate_coe (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK) (m : ℕ) :
    (D.frobeniusActionConjugate K L hLK φ σ m).val =
      φ.val ^ m * σ.val * φ.val⁻¹ ^ m := by
  simp only [frobeniusActionConjugate, inv_pow]

/-- Frobenius action conjugation preserves the Frobenius exponent. -/
@[simp]
theorem frobeniusExponent_actionConjugate (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK) (m : ℕ) :
    D.frobeniusExponent K L hLK
        (D.frobeniusActionConjugate K L hLK φ σ m) =
      D.frobeniusExponent K L hLK σ := by
  apply proCIntegerOne_pow_nat_injective
  calc
    (Multiplicative.ofAdd (1 : ZHat)) ^
        D.frobeniusExponent K L hLK
          (D.frobeniusActionConjugate K L hLK φ σ m) =
      D.extensionNormalizedDegree K L hLK
        (D.frobeniusActionConjugate K L hLK φ σ m).val :=
          (D.extensionNormalizedDegree_frobenius_eq_pow K L hLK
            (D.frobeniusActionConjugate K L hLK φ σ m)).symm
    _ = (Multiplicative.ofAdd (1 : ZHat)) ^
          D.frobeniusExponent K L hLK σ := by
      rw [frobeniusActionConjugate_coe, map_mul, map_mul, map_pow, map_pow,
        map_inv,
        D.extensionNormalizedDegree_frobenius_eq_pow K L hLK σ]
      rw [inv_pow, mul_inv_cancel_comm]

/-- The fixed field of the left-action conjugate
`φᵐσφ⁻ᵐ` is the corresponding conjugate of the fixed field of
`σ`.  The representative is only used to express the quotient
conjugation in the ambient absolute Galois group. -/
theorem conjugate_frobeniusFixedField_actionConjugate
    (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK) (m : ℕ) :
    let q := φ.val ^ m
    let k : K.field.toSubgroup := Quotient.out q
    conjugateClosedSubgroup
        (D.frobeniusFixedField K L hLK σ) k.val⁻¹ =
      D.frobeniusFixedField K L hLK
        (D.frobeniusActionConjugate K L hLK φ σ m) := by
  intro q k
  let σ' := D.frobeniusActionConjugate K L hLK φ σ m
  have hkq :
      (QuotientGroup.mk k :
        K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) = q :=
    Quotient.out_eq' q
  have hσ' : σ'.val = q * σ.val * q⁻¹ := by
    simp only [frobeniusActionConjugate_coe, inv_pow, σ', q]
  ext x
  change x ∈ conjugateClosedSubgroup
      (D.frobeniusFixedField K L hLK σ) k.val⁻¹ ↔
    x ∈ D.frobeniusFixedField K L hLK σ'
  rw [conjugateClosedSubgroup_mem]
  constructor
  · intro hx
    obtain ⟨t, htClosure, htx⟩ := hx
    let xK : K.field.toSubgroup := ⟨x, by
      have htK : t.val ∈ K.field.toSubgroup := t.property
      have htxval : t.val = k.val⁻¹ * x * k.val := by simpa using htx
      have hxval : x = k.val * t.val * k.val⁻¹ := by
        calc
          x = k.val * (k.val⁻¹ * x * k.val) * k.val⁻¹ := by
            rw [mul_assoc k.val⁻¹ x k.val, mul_inv_cancel_left, mul_inv_cancel_right]
          _ = k.val * t.val * k.val⁻¹ := by rw [htxval]
      rw [hxval]
      exact K.field.toSubgroup.mul_mem
        (K.field.toSubgroup.mul_mem k.property htK) (K.field.toSubgroup.inv_mem k.property)⟩
    have htClosure' : QuotientGroup.mk t ∈
        (closedSubgroupGenerated ({σ.val} : Set
          (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK))).toSubgroup := by
      simpa [DegreeData.frobeniusClosure] using htClosure
    have hxClosure' : q * QuotientGroup.mk t * q⁻¹ ∈
        (closedSubgroupGenerated ({σ'.val} : Set
          (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK))).toSubgroup := by
      rw [hσ']
      exact (mem_closedSubgroupGenerated_conjugate_iff
        q σ.val (QuotientGroup.mk t)).mp htClosure'
    have hxClosure : QuotientGroup.mk xK ∈
        (D.frobeniusClosure K L hLK σ').toSubgroup := by
      have hxK : xK = k * t * k⁻¹ := by
        apply Subtype.ext
        dsimp [xK]
        have htxval : t.val = k.val⁻¹ * x * k.val := by simpa using htx
        calc
          x = k.val * (k.val⁻¹ * x * k.val) * k.val⁻¹ := by
            rw [mul_assoc k.val⁻¹ x k.val, mul_inv_cancel_left, mul_inv_cancel_right]
          _ = k.val * t.val * k.val⁻¹ := by rw [htxval]
      rw [hxK]
      change (QuotientGroup.mk k :
          K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) *
          QuotientGroup.mk t * (QuotientGroup.mk k)⁻¹ ∈ _
      rw [hkq]
      simpa [DegreeData.frobeniusClosure] using hxClosure'
    exact ⟨xK, hxClosure, rfl⟩
  · intro hx
    obtain ⟨t, htClosure, htx⟩ := hx
    let yK : K.field.toSubgroup := ⟨k.val⁻¹ * x * k.val, by
      have htK : t.val ∈ K.field.toSubgroup := t.property
      rw [← htx]
      exact K.field.toSubgroup.mul_mem
        (K.field.toSubgroup.mul_mem (K.field.toSubgroup.inv_mem k.property) htK) k.property⟩
    have htClosure' : QuotientGroup.mk t ∈
        (closedSubgroupGenerated ({σ'.val} : Set
          (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK))).toSubgroup := by
      simpa [DegreeData.frobeniusClosure] using htClosure
    have hyClosure' : QuotientGroup.mk yK ∈
        (closedSubgroupGenerated ({σ.val} : Set
          (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK))).toSubgroup := by
      apply (mem_closedSubgroupGenerated_conjugate_iff
        q σ.val (QuotientGroup.mk yK)).mpr
      have hyK : k * yK * k⁻¹ = t := by
        apply Subtype.ext
        dsimp [yK]
        simpa [mul_assoc] using htx.symm
      have hyKq : q * QuotientGroup.mk yK * q⁻¹ =
          (QuotientGroup.mk t :
            K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) := by
        rw [← hkq]
        simpa using congrArg
          (fun z : K.field.toSubgroup =>
            (QuotientGroup.mk z :
              K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)) hyK
      rw [hyKq]
      rw [← hσ']
      exact htClosure'
    exact ⟨yK, by simpa [DegreeData.frobeniusClosure] using hyClosure', by simp only
        [Subgroup.subtype_apply, inv_inv, yK]⟩

end DegreeData

end actionRemainderAlgebra

section actionRemainderMultiplication

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- Left-action translation of `τ₃=τ₂τ₄`: conjugation moves to
the second factor and the order reverses. -/
theorem frobeniusActionRemainder_mul (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ₁ σ₂ : D.FrobeniusElements K L hLK) :
    D.frobeniusActionRemainder K L hLK φ (σ₁ * σ₂) =
      D.frobeniusActionRemainder K L hLK φ
          (D.frobeniusActionConjugate K L hLK φ σ₂
            (D.frobeniusExponent K L hLK σ₁)) *
        D.frobeniusActionRemainder K L hLK φ σ₁ := by
  simp only [frobeniusActionRemainder, frobeniusExponent_mul,
    frobeniusActionConjugate_coe, frobeniusExponent_actionConjugate,
    frobeniusMul_coe, pow_add, mul_inv_rev, inv_pow, inv_inv, mul_assoc,
    inv_mul_cancel_left]
  have hp : φ.val ^ D.frobeniusExponent K L hLK σ₁ *
      φ.val ^ D.frobeniusExponent K L hLK σ₂ =
      φ.val ^ D.frobeniusExponent K L hLK σ₂ *
        φ.val ^ D.frobeniusExponent K L hLK σ₁ := by
    rw [← pow_add, ← pow_add, Nat.add_comm]
  calc
    φ.val ^ D.frobeniusExponent K L hLK σ₁ *
          (φ.val ^ D.frobeniusExponent K L hLK σ₂ *
            (σ₂.val⁻¹ * σ₁.val⁻¹)) =
        (φ.val ^ D.frobeniusExponent K L hLK σ₁ *
          φ.val ^ D.frobeniusExponent K L hLK σ₂) *
            (σ₂.val⁻¹ * σ₁.val⁻¹) := by rw [mul_assoc]
    _ = (φ.val ^ D.frobeniusExponent K L hLK σ₂ *
          φ.val ^ D.frobeniusExponent K L hLK σ₁) *
            (σ₂.val⁻¹ * σ₁.val⁻¹) := by rw [hp]
    _ = φ.val ^ D.frobeniusExponent K L hLK σ₂ *
          (φ.val ^ D.frobeniusExponent K L hLK σ₁ *
            (σ₂.val⁻¹ * σ₁.val⁻¹)) := by rw [mul_assoc]

end DegreeData

end actionRemainderMultiplication

section fixedFieldRemainderActions

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- On the fixed field of `σ`, the left-action remainder acts exactly as
the `n`-th power of `φ`. -/
theorem frobeniusActionRemainder_apply_fixedField (D : DegreeData G)
    (A : Rep.{uA} ℤ G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK)
    (a : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ)) :
    D.frobeniusQuotientAction A K.field L hLK
        (D.frobeniusActionRemainder K L hLK φ σ)
        (fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
          (D.maximalUnramifiedField L)
          (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a) =
      D.frobeniusQuotientAction A K.field L hLK
        (φ.val ^ D.frobeniusExponent K L hLK σ)
        (fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
          (D.maximalUnramifiedField L)
          (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a) := by
  let aI := fixedFieldInclusion A
    (D.frobeniusFixedField K L hLK σ)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a
  let B := D.frobeniusQuotientRepresentation A K.field L hLK
  have hfix : B.ρ σ.val aI = aI := by
    change D.frobeniusQuotientAction A K.field L hLK σ.val aI = aI
    exact D.frobeniusQuotientAction_fixedFieldInclusion A K L hLK σ a
  have hinv : B.ρ σ.val⁻¹ aI = aI := by
    have hmul : B.ρ (σ.val⁻¹ * σ.val) aI = aI := by
      rw [inv_mul_cancel, map_one]
      rfl
    rw [map_mul] at hmul
    change B.ρ σ.val⁻¹ (B.ρ σ.val aI) = aI at hmul
    rw [hfix] at hmul
    exact hmul
  change B.ρ
      (φ.val ^ D.frobeniusExponent K L hLK σ * σ.val⁻¹) aI =
    B.ρ (φ.val ^ D.frobeniusExponent K L hLK σ) aI
  rw [map_mul]
  change B.ρ (φ.val ^ D.frobeniusExponent K L hLK σ) (B.ρ σ.val⁻¹ aI) =
    B.ρ (φ.val ^ D.frobeniusExponent K L hLK σ) aI
  rw [hinv]

end DegreeData

end fixedFieldRemainderActions

end

end ClassFormation
