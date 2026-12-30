/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.CoreFrobeniusNorm
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.UniversalNormDescent
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.FrobeniusClosureCommutation

/-!
# Actions on Frobenius fixed fields

This module defines the action induced on a Frobenius fixed field and proves
its compatibility with conjugate-stable actions, relative norms, inclusions,
and Frobenius power sums.
-/

@[expose] public section

universe u v

namespace ClassFormation

open KummerTheory
open CyclicCohomology



noncomputable section

open CategoryTheory
open scoped BigOperators

section fixedFieldActions

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- The action on a Frobenius fixed field induced by an element commuting
with its defining generator. -/
noncomputable def frobeniusFixedFieldAction (D : DegreeData G) (A : Rep.{v} ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hq : q * σ.val = σ.val * q) :
    ambientFixedAddSubgroup A (D.frobeniusFixedField K L hLK σ) →+
      ambientFixedAddSubgroup A (D.frobeniusFixedField K L hLK σ) := by
  let k : K.field.toSubgroup := Quotient.out q
  let hstable :
      conjugateClosedSubgroup (D.frobeniusFixedField K L hLK σ) k.val⁻¹ =
        D.frobeniusFixedField K L hLK σ :=
    D.conjugate_frobeniusFixedField_eq_of_commutes K L hLK σ q hq
  exact
    { toFun := fun a => ⟨A.ρ k.val a.val, by
        intro t
        have htConj : t.val ∈ conjugateClosedSubgroup
            (D.frobeniusFixedField K L hLK σ) k.val⁻¹ := by
          rw [hstable]
          exact t.property
        have hcMem : k.val⁻¹ * t.val * k.val ∈
            D.frobeniusFixedField K L hLK σ := by
          simpa using (conjugateClosedSubgroup_mem
            (D.frobeniusFixedField K L hLK σ) k.val⁻¹ t.val).mp htConj
        let c : (D.frobeniusFixedField K L hLK σ).toSubgroup :=
          ⟨k.val⁻¹ * t.val * k.val, hcMem⟩
        calc
          A.ρ t.val (A.ρ k.val a.val) = A.ρ (t.val * k.val) a.val := by
            rw [map_mul]
            rfl
          _ = A.ρ (k.val * c.val) a.val := by simp only [map_mul, mul_apply_eq_comp, mul_assoc,
              mul_inv_cancel_left, c]
          _ = A.ρ k.val (A.ρ c.val a.val) := by rw [map_mul]; rfl
          _ = A.ρ k.val a.val := by rw [a.property c]⟩
      map_zero' := by apply Subtype.ext; exact map_zero _
      map_add' := by
        intro a b
        apply Subtype.ext
        exact map_add _ _ _ }

/-- The fixed-field action has the expected ambient automorphism after coercion. -/
@[simp]
theorem frobeniusFixedFieldAction_coe (D : DegreeData G) (A : Rep.{v} ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hq : q * σ.val = σ.val * q)
    (a : ambientFixedAddSubgroup A (D.frobeniusFixedField K L hLK σ)) :
    ((D.frobeniusFixedFieldAction A K L hLK σ q hq a :
      ambientFixedAddSubgroup A (D.frobeniusFixedField K L hLK σ)) : A.V) =
      A.ρ (Quotient.out q).val a.val := by
  rfl

/-- On a quotient representative, the fixed-field action coerces to the represented action. -/
theorem frobeniusFixedFieldAction_coe_of_mk (D : DegreeData G) (A : Rep.{v} ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hq : q * σ.val = σ.val * q)
    (k : K.field.toSubgroup) (hkq : QuotientGroup.mk k = q)
    (a : ambientFixedAddSubgroup A (D.frobeniusFixedField K L hLK σ)) :
    ((D.frobeniusFixedFieldAction A K L hLK σ q hq a :
      ambientFixedAddSubgroup A (D.frobeniusFixedField K L hLK σ)) : A.V) =
      A.ρ k.val a.val := by
  let t : K.field.toSubgroup := Quotient.out q
  have htq :
      (QuotientGroup.mk t :
        K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) = q :=
    Quotient.out_eq' q
  have hrel : t⁻¹ * k ∈ D.extensionInertiaWithin K.field L hLK :=
    QuotientGroup.eq.mp (htq.trans hkq.symm)
  have hrField : (t⁻¹ * k).val ∈
      (D.frobeniusFixedField K L hLK σ).toSubgroup := by
    let rI : (D.fieldInertia L).toSubgroup :=
      ⟨(t⁻¹ * k).val, ⟨
        (mem_extensionSubgroup_iff K.field L hLK (t⁻¹ * k)).1 hrel.1,
        hrel.2⟩⟩
    exact D.fieldInertia_le_frobeniusFixedField K L hLK σ rI.property
  let r : (D.frobeniusFixedField K L hLK σ).toSubgroup :=
    ⟨(t⁻¹ * k).val, hrField⟩
  rw [D.frobeniusFixedFieldAction_coe]
  calc
    A.ρ t.val a.val = A.ρ t.val (A.ρ r.val a.val) := by rw [a.property r]
    _ = A.ρ (t.val * r.val) a.val := by rw [map_mul]; rfl
    _ = A.ρ k.val a.val := by simp only [Subgroup.coe_mul, InvMemClass.coe_inv,
                                mul_inv_cancel_left, t, r]

/-- The fixed-field action coincides with the conjugation-stable action. -/
theorem frobeniusFixedFieldAction_eq_conjugateStableAction
    (D : DegreeData G) (A : Rep.{v} ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hq : q * σ.val = σ.val * q)
    (a : ambientFixedAddSubgroup A (D.frobeniusFixedField K L hLK σ)) :
    let k : K.field.toSubgroup := Quotient.out q
    let hstable : conjugateClosedSubgroup
        (D.frobeniusFixedField K L hLK σ) k.val⁻¹ =
      D.frobeniusFixedField K L hLK σ :=
      D.conjugate_frobeniusFixedField_eq_of_commutes K L hLK σ q hq
    D.frobeniusFixedFieldAction A K L hLK σ q hq a =
      conjugateStableAction A (D.frobeniusFixedField K L hLK σ)
        k.val⁻¹ hstable a := by
  intro k hstable
  apply Subtype.ext
  rw [D.frobeniusFixedFieldAction_coe, conjugateStableAction_coe, inv_inv]

/-- Relative norm in a power-fixed-field tower is equivariant for every
quotient element commuting with both defining powers. -/
theorem relativeNorm_frobeniusFixedFieldAction (D : DegreeData G) (A : Rep.{v} ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ σ' : D.FrobeniusElements K L hLK)
    (hTS : (D.frobeniusFixedField K L hLK σ').toSubgroup ≤
      (D.frobeniusFixedField K L hLK σ).toSubgroup)
    [Finite ((D.frobeniusFixedField K L hLK σ).toSubgroup ⧸
      extensionSubgroup (D.frobeniusFixedField K L hLK σ)
        (D.frobeniusFixedField K L hLK σ') hTS)]
    (q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hq : q * σ.val = σ.val * q)
    (hq' : q * σ'.val = σ'.val * q)
    (a : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ')) :
    relativeNorm A (D.frobeniusFixedField K L hLK σ)
        (D.frobeniusFixedField K L hLK σ') hTS
        (D.frobeniusFixedFieldAction A K L hLK σ' q hq' a) =
      D.frobeniusFixedFieldAction A K L hLK σ q hq
        (relativeNorm A (D.frobeniusFixedField K L hLK σ)
          (D.frobeniusFixedField K L hLK σ') hTS a) := by
  let k : K.field.toSubgroup := Quotient.out q
  let hSstable := D.conjugate_frobeniusFixedField_eq_of_commutes
    K L hLK σ q hq
  let hTstable := D.conjugate_frobeniusFixedField_eq_of_commutes
    K L hLK σ' q hq'
  rw [D.frobeniusFixedFieldAction_eq_conjugateStableAction
    A K L hLK σ' q hq' a]
  rw [relativeNorm_conjugateStableAction]
  rw [D.frobeniusFixedFieldAction_eq_conjugateStableAction
    A K L hLK σ q hq]

/-- Inclusion of a stabilized Frobenius fixed field intertwines its action
with the actual quotient action on the maximal unramified field. -/
theorem frobeniusFixedFieldAction_inclusion (D : DegreeData G) (A : Rep.{v} ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hq : q * σ.val = σ.val * q)
    (a : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ)) :
    fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
        (D.maximalUnramifiedField L)
        (D.fieldInertia_le_frobeniusFixedField K L hLK σ)
        (D.frobeniusFixedFieldAction A K L hLK σ q hq a) =
      D.frobeniusQuotientAction A K.field L hLK q
        (fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
          (D.maximalUnramifiedField L)
          (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a) := by
  apply Subtype.ext
  refine (D.frobeniusFixedFieldAction_coe A K L hLK σ q hq a).trans ?_
  let k : K.field.toSubgroup := Quotient.out q
  have hkq : (QuotientGroup.mk k :
      K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) = q :=
    Quotient.out_eq' q
  calc
    A.ρ (Quotient.out q).val a.val = A.ρ k.val a.val := rfl
    _ = (D.frobeniusQuotientAction A K.field L hLK (QuotientGroup.mk k)
        (fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
          (D.maximalUnramifiedField L)
          (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a)).val := rfl
    _ = _ := congrArg (fun z =>
      (D.frobeniusQuotientAction A K.field L hLK z
        (fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
          (D.maximalUnramifiedField L)
          (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a)).val) hkq

/-- A Frobenius power sum commutes with the relative norm in a fixed-field
tower whenever the quotient element stabilizes both fields. -/
theorem fixedFieldPowerSum_relativeNorm (D : DegreeData G) (A : Rep.{v} ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ σ' : D.FrobeniusElements K L hLK)
    (hTS : (D.frobeniusFixedField K L hLK σ').toSubgroup ≤
      (D.frobeniusFixedField K L hLK σ).toSubgroup)
    [Finite ((D.frobeniusFixedField K L hLK σ).toSubgroup ⧸
      extensionSubgroup (D.frobeniusFixedField K L hLK σ)
        (D.frobeniusFixedField K L hLK σ') hTS)]
    (q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hq : q * σ.val = σ.val * q) (hq' : q * σ'.val = σ'.val * q)
    (n : ℕ)
    (a : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ')) :
    relativeNorm A (D.frobeniusFixedField K L hLK σ)
        (D.frobeniusFixedField K L hLK σ') hTS
        (∑ i : Fin n,
          D.frobeniusFixedFieldAction A K L hLK σ'
            (q ^ i.val) (Commute.pow_left hq' i.val) a) =
      ∑ i : Fin n,
        D.frobeniusFixedFieldAction A K L hLK σ
          (q ^ i.val) (Commute.pow_left hq i.val)
          (relativeNorm A (D.frobeniusFixedField K L hLK σ)
            (D.frobeniusFixedField K L hLK σ') hTS a) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact D.relativeNorm_frobeniusFixedFieldAction A K L hLK
    σ σ' hTS (q ^ i.val) (Commute.pow_left hq i.val)
      (Commute.pow_left hq' i.val) a

/-- The fixed-field power sum becomes the global Frobenius power sum after
inclusion into the maximal unramified field. -/
theorem fixedFieldPowerSum_inclusion (D : DegreeData G) (A : Rep.{v} ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hq : q * σ.val = σ.val * q) (n : ℕ)
    (a : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ)) :
    fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
        (D.maximalUnramifiedField L)
        (D.fieldInertia_le_frobeniusFixedField K L hLK σ)
        (∑ i : Fin n,
          D.frobeniusFixedFieldAction A K L hLK σ
            (q ^ i.val) (Commute.pow_left hq i.val) a) =
      D.frobeniusPowerSum A K.field L hLK q n
        (fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
          (D.maximalUnramifiedField L)
          (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a) := by
  apply Subtype.ext
  rw [D.frobeniusPowerSum_coe]
  change
    (AddSubgroup.subtype (ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ)))
        (∑ i : Fin n,
          D.frobeniusFixedFieldAction A K L hLK σ
            (q ^ i.val) (Commute.pow_left hq i.val) a) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Subtype.val
    (D.frobeniusFixedFieldAction_inclusion A K L hLK σ
      (q ^ i.val) (Commute.pow_left hq i.val) a)

end DegreeData

end fixedFieldActions

end

end ClassFormation
