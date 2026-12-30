/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NormalClosure
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.AbsoluteValueConjugacy
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion
public import Nyll.ValuedFieldTheory.Valuation.Completion.ExtensionFactorClassification

/-!
# Infinite places above a finite extension
-/

@[expose] public section

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section


open AlgebraicNumberTheory.Valuations

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- Restriction of an infinite place of `L` to the base field. -/
def infinitePlaceBelow
    (W : InfinitePlace L) : InfinitePlace K :=
  W.comap (algebraMap K L)

omit [NumberField K] in
/-- Restricting an infinite place along the identity extension fixes it. -/
@[simp]
theorem infinitePlaceBelow_self
    (W : InfinitePlace K) :
    infinitePlaceBelow (K := K) W = W := by
  rw [infinitePlaceBelow,
    Algebra.algebraMap_self, InfinitePlace.comap_id]

section InfinitePlaceTower

variable {M : Type*}
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]

omit [NumberField K] [NumberField L] [NumberField M]
    [FiniteDimensional K L] in
/-- Restriction of infinite places is transitive in a tower of number
fields. -/
@[simp]
theorem infinitePlaceBelow_infinitePlaceBelow
    (W : InfinitePlace L) :
    infinitePlaceBelow (K := K)
        (infinitePlaceBelow (K := M) W) =
      infinitePlaceBelow (K := K) W := by
  rw [infinitePlaceBelow, infinitePlaceBelow, infinitePlaceBelow,
    ← InfinitePlace.comap_comp,
    IsScalarTower.algebraMap_eq K M L]

end InfinitePlaceTower

/-- The map on infinite-place completions induced by the identity field
extension is the identity map. -/
@[simp]
theorem infinitePlaceCompletionMap_self_apply {K : Type u} [Field K]
    (W : InfinitePlace K)
    (x : W.Completion) :
    let : W.val.LiesOver W.val :=
      ⟨congrArg (fun q : InfinitePlace K => q.val)
        (infinitePlaceBelow_self (K := K) W)⟩
    AbsoluteValue.Completion.map W.val W.val x = x := by
  intro sharedOwner1
  refine AbsoluteValue.Completion.induction_on x ?_ ?_
  · exact isClosed_eq (AbsoluteValue.Completion.continuous_map W.val W.val) continuous_id
  · intro y
    rw [AbsoluteValue.Completion.map_coe W.val W.val]
    apply congrArg (fun z : WithAbs W.val => (z : W.Completion))
    apply (WithAbs.equiv W.val).injective
    change algebraMap K K (WithAbs.equiv W.val y) = WithAbs.equiv W.val y
    exact Algebra.algebraMap_self_apply _

/-- Completion maps at infinite places compose in a tower of number
fields. -/
theorem infinitePlaceCompletionMap_comp_apply
    {M : Type*}
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]
    (W : InfinitePlace L)
    (x :
      (infinitePlaceBelow
        (K := K) W).Completion) :
    let V :=
      infinitePlaceBelow (K := M) W
    let v :=
      infinitePlaceBelow (K := K) W
    let : V.val.LiesOver v.val :=
      ⟨congrArg (fun q : InfinitePlace K => q.val)
        (infinitePlaceBelow_infinitePlaceBelow
          (K := K) (M := M) (L := L) W)⟩
    let : W.val.LiesOver V.val := ⟨rfl⟩
    let : W.val.LiesOver v.val := ⟨rfl⟩
    AbsoluteValue.Completion.map V.val W.val
        (AbsoluteValue.Completion.map v.val V.val x) =
      AbsoluteValue.Completion.map v.val W.val x := by
  intro V v reusedStructure3 reusedStructure4 reusedStructure5
  exact AbsoluteValue.Completion.map_map v.val V.val W.val x

/-- An infinite place above `w`, regarded as an exact extension of the
underlying absolute value. -/
def infinitePlaceAboveToExtension
    (w : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w}) :
    AbsoluteValueExtension w.val L := by
  refine ⟨W.val.val, ?_⟩
  intro x
  have h :=
    congrArg (fun v : InfinitePlace K => v x) W.property
  exact h

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
/-- For a finite Galois extension, every extension of an infinite-place
absolute value is represented by an infinite place above the base
place. -/
theorem
    infinitePlaceAboveToExtension_surjective_of_isGalois
    [IsGalois K L]
    (w : InfinitePlace K) :
    Function.Surjective
      (infinitePlaceAboveToExtension
        (K := K) (L := L) w) := by
  intro u
  obtain ⟨W₀, hW₀⟩ :=
    InfinitePlace.comap_surjective
      (k := K) (K := L) w
  let W₀' :
      {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = w} :=
    ⟨W₀, hW₀⟩
  let u₀ : AbsoluteValueExtension w.val L :=
    infinitePlaceAboveToExtension
      (K := K) (L := L) w W₀'
  obtain ⟨σ, hσ⟩ :=
    absoluteValueConjugacy w.val w.isNontrivial u₀ u
  let Wσ : InfinitePlace L :=
    W₀.comap σ.toRingEquiv.toRingHom
  have hWσ :
      infinitePlaceBelow (K := K) Wσ = w := by
    apply InfinitePlace.ext
    intro x
    change W₀ (σ (algebraMap K L x)) = w x
    rw [σ.commutes]
    exact congrArg (fun v : InfinitePlace K => v x) hW₀
  refine ⟨⟨Wσ, hWσ⟩, ?_⟩
  rw [hσ]
  apply Subtype.ext
  rfl

/-- Infinite places of `L` above `w` are exactly the exact extensions of
the absolute value represented by `w`. -/
noncomputable def infinitePlaceAboveEquivExtension
    (w : InfinitePlace K) :
    {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w} ≃
      AbsoluteValueExtension w.val L := by
  apply Equiv.ofBijective
    (infinitePlaceAboveToExtension
      (K := K) (L := L) w)
  constructor
  · intro W W' h
    have habs : W.val.val = W'.val.val :=
      congrArg
        (fun u : AbsoluteValueExtension w.val L => u.val) h
    apply Subtype.ext
    apply Subtype.ext
    exact habs
  · intro u
    let M := finiteNormalClosure K L
    let e : L →ₐ[K] M :=
      finiteNormalClosureEmbedding K L
    let : Algebra L M :=
      e.toRingHom.toAlgebra
    let : IsScalarTower K L M :=
      IsScalarTower.of_algebraMap_eq'
        e.comp_algebraMap.symm
    let : FiniteDimensional L M :=
      FiniteDimensional.right K L M
    let hu : u.val.IsNontrivial :=
      u.isNontrivial w.isNontrivial
    let uOverL : AbsoluteValueExtension u.val M :=
      pullbackAbsoluteValueExtension
        u.val hu IsAlgClosed.lift
    let uM : AbsoluteValueExtension w.val M :=
      { val := uOverL.val
        property := by
          intro x
          rw [IsScalarTower.algebraMap_apply K L M,
            uOverL.property, u.property] }
    obtain ⟨WM, hWM⟩ :=
      infinitePlaceAboveToExtension_surjective_of_isGalois
        (K := K) (L := M) w uM
    let WL : InfinitePlace L :=
      WM.val.comap (algebraMap L M)
    have hWL :
        infinitePlaceBelow (K := K) WL = w := by
      apply InfinitePlace.ext
      intro x
      change
        WM.val
            (algebraMap L M
              (algebraMap K L x)) =
          w x
      rw [← IsScalarTower.algebraMap_apply K L M]
      exact congrArg (fun v : InfinitePlace K => v x) WM.property
    refine ⟨⟨WL, hWL⟩, ?_⟩
    apply Subtype.ext
    ext x
    have hWMval :
        WM.val.val = uM.val :=
      congrArg Subtype.val hWM
    change
      WM.val.val (algebraMap L M x) = u.val x
    rw [hWMval]
    exact uOverL.property x

/-- The absolute value underlying the extension corresponding to an
infinite place above `w`. -/
@[simp]
theorem infinitePlaceAboveEquivExtension_apply_val
    (w : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w}) :
    (infinitePlaceAboveEquivExtension
      (K := K) (L := L) w W).val = W.val.val :=
  rfl
