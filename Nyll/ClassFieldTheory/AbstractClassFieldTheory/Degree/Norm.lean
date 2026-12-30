/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.GroupTheory.Index
public import Nyll.GaloisCohomology.Kummer.Abstract.KummerDelta

/-!
# normalized degree and Frobenius theory: norms on abstract fields

This file constructs the norm attached to a finite extension of the
abstract fields.  An abstract field is represented, as in, by a closed
subgroup of the ambient profinite group.  The norm is the sum over left
cosets (the additive form of the multiplicative product), so it does
not require the extension to be Galois.
-/

@[expose] public section

universe u v

namespace ClassFormation

open KummerTheory
open CyclicCohomology



noncomputable section

open scoped BigOperators

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The value of a fixed coefficient at a left coset.  This is independent
of the representative precisely because the coefficient is fixed by the
smaller abstract-field subgroup. -/
def relativeCosetAction
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (a : ambientFixedAddSubgroup A L)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) : A.V :=
  Quotient.liftOn' q (fun k : K.toSubgroup => A.ρ k.val a.val) (by
    intro x y hxy
    have hmem : x⁻¹ * y ∈ extensionSubgroup K L hLK :=
      QuotientGroup.leftRel_apply.mp hxy
    let l : L.toSubgroup := ⟨(x⁻¹ * y).val, hmem⟩
    have hy : y = x * ⟨l.val, hLK l.property⟩ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_inv_cancel_left, l]
    rw [hy]
    change A.ρ x.val a.val = A.ρ (x.val * l.val) a.val
    rw [map_mul]
    change A.ρ x.val a.val = A.ρ x.val (A.ρ l.val a.val)
    rw [a.property l])

/-- The relative coset action on a quotient representative is the corresponding group action. -/
@[simp]
theorem relativeCosetAction_mk
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (a : ambientFixedAddSubgroup A L) (k : K.toSubgroup) :
    relativeCosetAction A K L hLK a (QuotientGroup.mk k) = A.ρ k.val a.val :=
  rfl

/-- Left multiplication permutes the cosets of an arbitrary subgroup. -/
def leftMulCosetEquiv {G : Type*} [Group G]
    (H : Subgroup G) (g : G) : (G ⧸ H) ≃ (G ⧸ H) :=
  MulAction.toPerm g

/-- Left multiplication sends the coset of `x` to the coset of `g * x`. -/
@[simp] theorem leftMulCosetEquiv_mk {G : Type*} [Group G]
    (H : Subgroup G) (g x : G) :
    leftMulCosetEquiv H g (QuotientGroup.mk x) = QuotientGroup.mk (g * x) :=
  rfl

/-- The additive norm value from `A_L` to the ambient module. -/
def relativeNormValue
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A L) : A.V := by
  letI := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
  exact ∑ q, relativeCosetAction A K L hLK a q

/-- The relative coset action is additive in the represented fixed element. -/
theorem relativeCosetAction_add
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (a b : ambientFixedAddSubgroup A L)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) :
    relativeCosetAction A K L hLK (a + b) q =
      relativeCosetAction A K L hLK a q +
        relativeCosetAction A K L hLK b q := by
  refine Quotient.inductionOn q ?_
  intro k
  simp only [relativeCosetAction_mk]
  exact map_add (A.ρ k.val) a.val b.val

/-- Every relative coset acts trivially on the zero fixed element. -/
@[simp]
theorem relativeCosetAction_zero
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) :
    relativeCosetAction A K L hLK 0 q = 0 := by
  refine Quotient.inductionOn q ?_
  intro k
  simp only [relativeCosetAction_mk]
  exact map_zero (A.ρ k.val)

/-- The relative norm value is fixed by the base subgroup action. -/
theorem relativeNormValue_fixed
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A L) (k : K.toSubgroup) :
    A.ρ k.val (relativeNormValue A K L hLK a) =
      relativeNormValue A K L hLK a := by
  let := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
  have hterm : ∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
      A.ρ k.val (relativeCosetAction A K L hLK a q) =
        relativeCosetAction A K L hLK a
          (leftMulCosetEquiv (extensionSubgroup K L hLK) k q) := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    simp only [relativeCosetAction_mk, leftMulCosetEquiv_mk]
    change A.ρ k.val (A.ρ x.val a.val) = A.ρ (k.val * x.val) a.val
    rw [map_mul]
    rfl
  rw [relativeNormValue]
  simp_rw [map_sum, hterm]
  exact (leftMulCosetEquiv (extensionSubgroup K L hLK) k).sum_comp
    (relativeCosetAction A K L hLK a)

/-- The norm homomorphism for a finite abstract extension `L | K`.

In the multiplicative notation of the construction this additive sum is the product
over a system of representatives of `G_K / G_L`.  Its codomain is the
actual fixed module `A_K`, with fixedness proved by coset reindexing. -/
def relativeNorm
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    ambientFixedAddSubgroup A L →+ ambientFixedAddSubgroup A K where
  toFun a := ⟨relativeNormValue A K L hLK a,
    relativeNormValue_fixed A K L hLK a⟩
  map_zero' := by
    apply Subtype.ext
    let := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
    simp only [relativeNormValue, relativeCosetAction_zero, Finset.sum_const_zero,
      ZeroMemClass.coe_zero]
  map_add' a b := by
    apply Subtype.ext
    let := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
    simp only [AddSubgroup.coe_add, relativeNormValue]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    exact relativeCosetAction_add A K L hLK a b q

/-- Coercing a relative norm gives the explicit sum over quotient representatives. -/
@[simp]
theorem relativeNorm_apply_coe
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A L) :
    ((relativeNorm A K L hLK a : ambientFixedAddSubgroup A K) : A.V) =
      relativeNormValue A K L hLK a :=
  rfl

end
end ClassFormation
