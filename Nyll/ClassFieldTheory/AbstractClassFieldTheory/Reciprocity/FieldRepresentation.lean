/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Degree.NormLaws

/-!
# Actual coefficient representation for an abstract extension

This file identifies the invariant carrier used by
`extensionFixedRepresentation A K L` with the actual fixed group
`A_L`, and compares the representation norm with `N_{L/K}`.
-/

@[expose] public section

universe u v

namespace ClassFormation

open KummerTheory

open CyclicCohomology



noncomputable section

open scoped BigOperators

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The invariant carrier in the descended quotient representation is the
actual fixed group `A_L`. -/
def extensionFixedRepresentationEquiv
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    (extensionFixedRepresentation A K L hLK hnormal).V ≃+
      ambientFixedAddSubgroup A L where
  toFun x := ⟨x.val, by
    intro l
    exact x.property ⟨⟨l.val, hLK l.property⟩, l.property⟩⟩
  invFun a := ⟨a.val, by
    intro s
    let l : L.toSubgroup := ⟨s.val.val, s.property⟩
    change A.ρ s.val.val a.val = a.val
    exact a.property l⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv a := by
    apply Subtype.ext
    rfl
  map_add' _ _ := by
    apply Subtype.ext
    rfl

/--
Establishes the identity `((extensionFixedRepresentationEquiv A K L hLK hnormal a :
ambientFixedAddSubgroup A L) : A.V) = a.1`.
-/
@[simp]
theorem extensionFixedRepresentationEquiv_apply_coe
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (a : (extensionFixedRepresentation A K L hLK hnormal).V) :
    ((extensionFixedRepresentationEquiv A K L hLK hnormal a :
        ambientFixedAddSubgroup A L) : A.V) = a.val :=
  rfl

/--
Establishes the identity `((extensionFixedRepresentationEquiv A K L hLK hnormal).symm a).1 = a.1`.
-/
@[simp]
theorem extensionFixedRepresentationEquiv_symm_apply_coe
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (a : ambientFixedAddSubgroup A L) :
    ((extensionFixedRepresentationEquiv A K L hLK hnormal).symm a).val = a.val :=
  rfl

/-- The quotient action on `A_L` is the same coset action used by the
relative norm. -/
theorem extensionFixedRepresentation_action_coe
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (a : (extensionFixedRepresentation A K L hLK hnormal).V) :
    ((extensionFixedRepresentation A K L hLK hnormal).ρ q a).val =
      relativeCosetAction A K L hLK
        (extensionFixedRepresentationEquiv A K L hLK hnormal a) q := by
  let := hnormal
  refine Quotient.inductionOn q ?_
  intro k
  rw [relativeCosetAction_mk]
  rfl

/-- The norm in the descended representation is the actual relative norm
on the underlying fixed coefficient. -/
theorem extensionFixedRepresentation_norm_coe
    (A : Rep.{v} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : (extensionFixedRepresentation A K L hLK hnormal).V) :
    let := hnormal
    let := Fintype.ofFinite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)
    ((extensionFixedRepresentation A K L hLK hnormal).norm.asHom.hom a).val =
      ((relativeNorm A K L hLK
        (extensionFixedRepresentationEquiv A K L hLK hnormal a) :
          ambientFixedAddSubgroup A K) : A.V) := by
  intro sharedOwner1 sharedOwner2
  rw [relativeNorm_apply_coe]
  let M := extensionFixedRepresentation A K L hLK hnormal
  let : Module ℤ M.V := M.hV2
  change ((∑ q, M.ρ q) a).val =
    ∑ q, relativeCosetAction A K L hLK
      (extensionFixedRepresentationEquiv A K L hLK hnormal a) q
  rw [LinearMap.sum_apply]
  let coeToAmbient :
      (extensionFixedRepresentation A K L hLK hnormal).V →+ A.V :=
    { toFun := fun x => x.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change coeToAmbient (∑ q, M.ρ q a) =
    ∑ q, relativeCosetAction A K L hLK
      (extensionFixedRepresentationEquiv A K L hLK hnormal a) q
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact extensionFixedRepresentation_action_coe A K L hLK hnormal q a

end
end ClassFormation
