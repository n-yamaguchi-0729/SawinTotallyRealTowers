/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Adele.Equiv
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.AlgEquiv
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.PlaceEquiv

/-!
# Infinite completions under a number-field equivalence

The completion maps along an isomorphism of number fields are mutually
inverse. This is the archimedean local input for the topology of `adeleCongr`.
-/

@[expose] public section

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

universe u v

variable {K : Type u} {M : Type v}
  [Field K] [NumberField K] [Algebra ℚ K]
  [Field M] [NumberField M] [Algebra ℚ M]

/-- The map between the completions at corresponding infinite places. -/
noncomputable def infinitePlaceCompletionCongrHom
    (e : K ≃ₐ[ℚ] M) (W : InfinitePlace M) :
    ((ClassFieldTheory.infinitePlaceEquivOfRingEquiv e.toRingEquiv).symm W).Completion →+*
      W.Completion := by
  let : Algebra K M := e.toRingHom.toAlgebra
  let w := (ClassFieldTheory.infinitePlaceEquivOfRingEquiv e.toRingEquiv).symm W
  have hKM : infinitePlaceBelow (K := K) W = w := by
    change W.comap e.toRingHom = W.comap e.toRingHom
    rfl
  let : W.val.LiesOver w.val :=
    ⟨congrArg (fun v : InfinitePlace K => v.val) hKM⟩
  exact AbsoluteValue.Completion.map w.val W.val

/-- The archimedean completion map is continuous. -/
theorem infinitePlaceCompletionCongrHom_continuous
    (e : K ≃ₐ[ℚ] M) (W : InfinitePlace M) :
    Continuous (infinitePlaceCompletionCongrHom e W) := by
  let : Algebra K M := e.toRingHom.toAlgebra
  let w := (ClassFieldTheory.infinitePlaceEquivOfRingEquiv e.toRingEquiv).symm W
  have hKM : infinitePlaceBelow (K := K) W = w := by
    change W.comap e.toRingHom = W.comap e.toRingHom
    rfl
  let : W.val.LiesOver w.val :=
    ⟨congrArg (fun v : InfinitePlace K => v.val) hKM⟩
  change Continuous (AbsoluteValue.Completion.map w.val W.val)
  exact AbsoluteValue.Completion.continuous_map w.val W.val

/-- Transport along a field isomorphism is an equivalence of the
corresponding infinite-place completions. -/
noncomputable def infinitePlaceCompletionCongrEquiv
    (e : K ≃ₐ[ℚ] M) (W : InfinitePlace M) :
    ((ClassFieldTheory.infinitePlaceEquivOfRingEquiv e.toRingEquiv).symm W).Completion ≃+*
      W.Completion := by
  let : Algebra K M := e.toRingHom.toAlgebra
  let : Algebra M K := e.symm.toRingHom.toAlgebra
  let w := (ClassFieldTheory.infinitePlaceEquivOfRingEquiv e.toRingEquiv).symm W
  have hKM : infinitePlaceBelow (K := K) W = w := by
    change W.comap e.toRingHom = W.comap e.toRingHom
    rfl
  have hMK : infinitePlaceBelow (K := M) w = W := by
    change (W.comap e.toRingHom).comap e.symm.toRingHom = W
    exact (ClassFieldTheory.infinitePlaceEquivOfRingEquiv e.toRingEquiv).right_inv W
  let : W.val.LiesOver w.val :=
    ⟨congrArg (fun v : InfinitePlace K => v.val) hKM⟩
  let : w.val.LiesOver W.val :=
    ⟨congrArg (fun v : InfinitePlace M => v.val) hMK⟩
  let f : w.Completion →+* W.Completion :=
    AbsoluteValue.Completion.map w.val W.val
  let g : W.Completion →+* w.Completion :=
    AbsoluteValue.Completion.map W.val w.val
  exact RingEquiv.ofRingHom f g
    (by
      apply RingHom.ext
      intro x
      change f (g x) = x
      refine AbsoluteValue.Completion.induction_on x ?_ ?_
      · exact isClosed_eq
          ((AbsoluteValue.Completion.continuous_map w.val W.val).comp
            (AbsoluteValue.Completion.continuous_map W.val w.val))
          continuous_id
      · intro y
        dsimp only [f, g]
        rw [AbsoluteValue.Completion.map_coe
            W.val w.val y,
          AbsoluteValue.Completion.map_coe w.val W.val]
        apply congrArg (fun z : WithAbs W.val => (z : W.Completion))
        apply (WithAbs.equiv W.val).injective
        change e (e.symm (WithAbs.equiv W.val y)) =
          WithAbs.equiv W.val y
        exact e.apply_symm_apply _)
    (by
      apply RingHom.ext
      intro x
      change g (f x) = x
      refine AbsoluteValue.Completion.induction_on x ?_ ?_
      · exact isClosed_eq
          ((AbsoluteValue.Completion.continuous_map W.val w.val).comp
            (AbsoluteValue.Completion.continuous_map w.val W.val))
          continuous_id
      · intro y
        dsimp only [f, g]
        rw [AbsoluteValue.Completion.map_coe
            w.val W.val y,
          AbsoluteValue.Completion.map_coe W.val w.val]
        apply congrArg (fun z : WithAbs w.val => (z : w.Completion))
        apply (WithAbs.equiv w.val).injective
        change e.symm (e (WithAbs.equiv w.val y)) =
          WithAbs.equiv w.val y
        exact e.symm_apply_apply _)

/-- The completion map agrees with the number-field equivalence on
elements of the number field. -/
theorem infinitePlaceCompletionCongrHom_algebraMap
    (e : K ≃ₐ[ℚ] M) (W : InfinitePlace M) (x : K) :
    infinitePlaceCompletionCongrHom e W
        (algebraMap K
          ((ClassFieldTheory.infinitePlaceEquivOfRingEquiv e.toRingEquiv).symm W).Completion x) =
      algebraMap M W.Completion (e x) := by
  let : Algebra K M := e.toRingHom.toAlgebra
  let w := (ClassFieldTheory.infinitePlaceEquivOfRingEquiv e.toRingEquiv).symm W
  have hKM : infinitePlaceBelow (K := K) W = w := by
    change W.comap e.toRingHom = W.comap e.toRingHom
    rfl
  let : W.val.LiesOver w.val :=
    ⟨congrArg (fun v : InfinitePlace K => v.val) hKM⟩
  change AbsoluteValue.Completion.map w.val W.val (algebraMap K w.Completion x) =
    algebraMap M W.Completion (e x)
  have hAlg : algebraMap K M x = e x := by
    change e.toRingHom x = e x
    rfl
  rw [← hAlg]
  simpa only [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
    Algebra.algebraMap_self_apply, WithAbs.map_apply, WithAbs.ofAbs_toAbs] using
    (AbsoluteValue.Completion.map_coe w.val W.val (WithAbs.toAbs w.val x))

/-- On infinite coordinates, `adeleCongr` is the completion map at the
corresponding infinite place. -/
theorem adeleCongr_infiniteComponent
    (e : K ≃ₐ[ℚ] M)
    (a : NumberField.AdeleRing (𝓞 K) K)
    (W : InfinitePlace M) :
    (adeleCongr e a).1 W =
      infinitePlaceCompletionCongrHom e W
        (a.1 ((ClassFieldTheory.infinitePlaceEquivOfRingEquiv e.toRingEquiv).symm W)) := by
  let : Algebra K M := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ K M :=
    IsScalarTower.of_algHom e.toAlgHom
  let w := (ClassFieldTheory.infinitePlaceEquivOfRingEquiv e.toRingEquiv).symm W
  let componentK : NumberField.AdeleRing (𝓞 K) K →+* w.Completion :=
    (Pi.evalRingHom (fun v : InfinitePlace K => v.Completion) w).comp
      (RingHom.fst (NumberField.InfiniteAdeleRing K)
        (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K))
  let componentM : NumberField.AdeleRing (𝓞 M) M →+* W.Completion :=
    (Pi.evalRingHom (fun v : InfinitePlace M => v.Completion) W).comp
      (RingHom.fst (NumberField.InfiniteAdeleRing M)
        (IsDedekindDomain.FiniteAdeleRing (𝓞 M) M))
  change componentM (adeleCongr e a) =
    infinitePlaceCompletionCongrHom e W (componentK a)
  have hW : infinitePlaceBelow (K := K) W = w := by
    change W.comap e.toRingHom = W.comap e.toRingHom
    rfl
  have hq : infinitePlaceBelow (K := ℚ) w =
      infinitePlaceBelow (K := ℚ) W := by
    rw [← hW, infinitePlaceBelow_infinitePlaceBelow]
  let z := (relativeAdeleBaseChangeRingEquiv (K := ℚ) (L := K)).symm a
  have ha : relativeAdeleBaseChangeRingEquiv (K := ℚ) (L := K) z = a :=
    (relativeAdeleBaseChangeRingEquiv (K := ℚ) (L := K)).apply_symm_apply a
  rw [← ha]
  have htransport :
      componentM (relativeAdeleBaseChangeRingEquiv (K := ℚ) (L := M)
        (relativeAdeleCongr (K := ℚ) e z)) =
      componentM (adeleCongr e
        (relativeAdeleBaseChangeRingEquiv (K := ℚ) (L := K) z)) :=
    congrArg componentM
      (relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr e z)
  rw [← htransport]
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
      simpa only [map_add] using congrArg₂ (· + ·) hz₁ hz₂
  | tmul b x =>
      let v := infinitePlaceBelow (K := ℚ) W
      let : W.val.LiesOver
          (infinitePlaceBelow (K := ℚ) W).val := ⟨rfl⟩
      let : w.val.LiesOver
          (infinitePlaceBelow (K := ℚ) w).val := ⟨rfl⟩
      let : W.val.LiesOver w.val :=
        ⟨congrArg (fun q : InfinitePlace K => q.val) hW⟩
      have hcomponent
          (v' : InfinitePlace ℚ) (hv' : v' = v)
          [hWv : W.val.LiesOver v.val]
          [hwv' : w.val.LiesOver v'.val]
          [hWw : W.val.LiesOver w.val] :
          AbsoluteValue.Completion.map
              v.val W.val (b.1 v) =
            AbsoluteValue.Completion.map
              w.val W.val
              (AbsoluteValue.Completion.map
                v'.val w.val (b.1 v')) := by
        subst v'
        exact (infinitePlaceCompletionMap_comp_apply
          (K := ℚ) (M := K) (L := M) W (b.1 v)).symm
      change
        (relativeAdeleBaseChangeRingEquiv (K := ℚ) (L := M)
          (relativeAdeleCongr (K := ℚ) e (b ⊗ₜ[ℚ] x))).1 W =
        infinitePlaceCompletionCongrHom e W
          ((relativeAdeleBaseChangeRingEquiv (K := ℚ) (L := K)
            (b ⊗ₜ[ℚ] x)).1 w)
      rw [relativeAdeleCongr_tmul,
        relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul,
        relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul]
      rw [map_mul, infinitePlaceCompletionCongrHom_algebraMap]
      exact congrArg₂ (· * ·)
        (hcomponent (infinitePlaceBelow (K := ℚ) w) hq
          (hWv := ⟨rfl⟩) (hwv' := ⟨rfl⟩)
          (hWw := ⟨congrArg (fun q : InfinitePlace K => q.val) hW⟩))
        rfl

end
