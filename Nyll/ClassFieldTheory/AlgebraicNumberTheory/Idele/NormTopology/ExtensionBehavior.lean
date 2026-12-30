/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.AbsoluteNormCore
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.FiniteNormArithmetic
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.BaseChange
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormCore

/-!
# Scalar-extension behavior of idele norms

Scalar extension raises the finite, archimedean, and absolute idele norms to
the degree of the number-field extension. The rational relative-idele
base-change realization is included as the endpoint used by cyclotomic
reciprocity.
-/



@[expose] public section

open scoped BigOperators NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

omit [NumberField L] in
private theorem infinitePlaceCompletionMap_isometry
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    [W.val.LiesOver v₀.val] :
    Isometry
      (AbsoluteValue.Completion.map
        v₀.val W.val) :=
  AbsoluteValue.Completion.isometry_map v₀.val W.val

omit [NumberField L] in
/-- Mapping a unit along an infinite-place completion map preserves its
positive norm. -/
private theorem nnnormUnitHom_infinitePlaceCompletionMap
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    [W.val.LiesOver v₀.val]
    (x : v₀.Completionˣ) :
    nnnormUnitHom W.Completion
        (Units.map
          (AbsoluteValue.Completion.map
            v₀.val W.val) x) =
      nnnormUnitHom v₀.Completion x := by
  apply Units.ext
  change
    ‖AbsoluteValue.Completion.map
        v₀.val W.val (x : v₀.Completion)‖₊ =
      ‖(x : v₀.Completion)‖₊
  apply NNReal.eq
  exact
    (infinitePlaceCompletionMap_isometry
      (K := K) (L := L) v₀ W).norm_map_of_map_zero
      (map_zero
        (AbsoluteValue.Completion.map
          v₀.val W.val))
      (x : v₀.Completion)

/-- The fiber of restriction of infinite places is the set of places
lying over the chosen base place. -/
private noncomputable def infinitePlaceFiberEquivPlacesOver
    (v₀ : InfinitePlace K) :
    {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v₀} ≃
      {W : InfinitePlace L // W ∈ v₀.placesOver L} where
  toFun W :=
    ⟨W.val, ⟨congrArg (fun v : InfinitePlace K => v.val) W.property⟩⟩
  invFun W :=
    ⟨W.val, by
      change W.val.comap (algebraMap K L) = v₀
      let : W.val.val.LiesOver v₀.val := W.property
      exact InfinitePlace.LiesOver.comap_eq W.val v₀⟩
  left_inv W := Subtype.ext rfl
  right_inv W := Subtype.ext rfl

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
/-- The archimedean multiplicity upstairs is the base multiplicity
times the local inertia degree. -/
private theorem infinitePlace_mult_eq_base_mult_mul_inertiaDeg
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    (hW : W ∈ v₀.placesOver L) :
    W.mult = v₀.mult * v₀.inertiaDeg W := by
  let : W.val.LiesOver v₀.val := hW
  rcases v₀.isReal_or_isComplex with hvReal | hvComplex
  · rcases W.isReal_or_isComplex with hWReal | hWComplex
    · have hUnramified : W.IsUnramified K :=
        InfinitePlace.isUnramified_iff.mpr (Or.inl hWReal)
      rw [InfinitePlace.mult_isReal ⟨W, hWReal⟩,
        InfinitePlace.mult_isReal ⟨v₀, hvReal⟩,
        InfinitePlace.inertiaDeg_eq_one
          ⟨hW, hUnramified⟩]
    · have hComapReal :
          (W.comap (algebraMap K L)).IsReal := by
        rw [InfinitePlace.LiesOver.comap_eq W v₀]
        exact hvReal
      have hRamified : W.IsRamified K :=
        InfinitePlace.isRamified_iff.mpr
          ⟨hWComplex, hComapReal⟩
      rw [InfinitePlace.mult_isComplex ⟨W, hWComplex⟩,
        InfinitePlace.mult_isReal ⟨v₀, hvReal⟩,
        InfinitePlace.inertiaDeg_eq_two
          ⟨hW, hRamified⟩]
  · have hWComplex :
        W.IsComplex :=
      InfinitePlace.LiesOver.isComplex_of_isComplex_under
        W hvComplex
    have hComapComplex :
        (W.comap (algebraMap K L)).IsComplex := by
      rw [InfinitePlace.LiesOver.comap_eq W v₀]
      exact hvComplex
    have hUnramified : W.IsUnramified K :=
      InfinitePlace.isUnramified_iff.mpr
        (Or.inr hComapComplex)
    rw [InfinitePlace.mult_isComplex ⟨W, hWComplex⟩,
      InfinitePlace.mult_isComplex ⟨v₀, hvComplex⟩,
      InfinitePlace.inertiaDeg_eq_one
        ⟨hW, hUnramified⟩]

open scoped Classical in
omit [FiniteDimensional K L] in
/-- The inertia degrees in a restriction fiber sum to the global
extension degree. -/
private theorem infinitePlaceFiber_inertiaDeg_sum
    (v₀ : InfinitePlace K) :
    ∑ W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v₀},
      v₀.inertiaDeg W.val =
        Module.finrank K L := by
  classical
  calc
    (∑ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v₀},
        v₀.inertiaDeg W.val) =
        ∑ W : {W : InfinitePlace L //
            W ∈ v₀.placesOver L},
          v₀.inertiaDeg W.val :=
      Fintype.sum_equiv
        (infinitePlaceFiberEquivPlacesOver
          (K := K) (L := L) v₀)
        (fun W => v₀.inertiaDeg W.val)
        (fun W => v₀.inertiaDeg W.val)
        (fun _ => rfl)
    _ =
        ∑ W ∈ v₀.placesOver L,
          v₀.inertiaDeg W := by
      symm
      apply Finset.sum_subtype
      intro W
      exact Set.mem_toFinset
    _ = Module.finrank K L := by
      exact
        InfinitePlace.sum_inertiaDeg_eq_finrank
          K L v₀

open scoped Classical in
omit [FiniteDimensional K L] in
/-- The total archimedean multiplicity in a restriction fiber is the
base multiplicity times the extension degree. -/
private theorem infinitePlaceFiber_mult_sum
    (v₀ : InfinitePlace K) :
    ∑ W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v₀},
      W.val.mult =
        v₀.mult * Module.finrank K L := by
  classical
  calc
    (∑ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v₀},
        W.val.mult) =
        ∑ W : {W : InfinitePlace L //
            _root_.infinitePlaceBelow (K := K) W = v₀},
          v₀.mult * v₀.inertiaDeg W.val := by
      apply Finset.sum_congr rfl
      intro W _
      exact
        infinitePlace_mult_eq_base_mult_mul_inertiaDeg
          (K := K) (L := L) v₀ W.val
          ⟨congrArg (fun v : InfinitePlace K => v.val) W.property⟩
    _ =
        v₀.mult *
          ∑ W : {W : InfinitePlace L //
              _root_.infinitePlaceBelow (K := K) W = v₀},
            v₀.inertiaDeg W.val := by
      rw [Finset.mul_sum]
    _ = v₀.mult * Module.finrank K L := by
      rw [infinitePlaceFiber_inertiaDeg_sum
        (K := K) (L := L) v₀]

/-- Scalar extension raises the archimedean idele norm to the degree of
the extension. -/
theorem archimedeanNorm_extension
    (a : IdeleGroup K) :
    NumberField.InfiniteAdeleRing.absoluteNorm
        (IdeleGroup.infinitePart (extension K L a)) =
      NumberField.InfiniteAdeleRing.absoluteNorm (IdeleGroup.infinitePart a) ^
        Module.finrank K L := by
  classical
  have hlocal (W : InfinitePlace L) :
      nnnormUnitHom W.Completion
          (infiniteComponent W (extension K L a)) =
        nnnormUnitHom
          (_root_.infinitePlaceBelow (K := K) W).Completion
          (infiniteComponent
            (_root_.infinitePlaceBelow (K := K) W) a) := by
    let v₀ := _root_.infinitePlaceBelow (K := K) W
    let : W.val.LiesOver v₀.val := ⟨rfl⟩
    rw [extension_infiniteComponent K L a W]
    exact
      nnnormUnitHom_infinitePlaceCompletionMap
        (K := K) (L := L) v₀ W
        (infiniteComponent v₀ a)
  rw [NumberField.InfiniteAdeleRing.absoluteNorm_apply,
    NumberField.InfiniteAdeleRing.absoluteNorm_apply]
  change
    (∏ W : InfinitePlace L,
        nnnormUnitHom W.Completion
          (infiniteComponent W (extension K L a)) ^ W.mult) =
      (∏ v₀ : InfinitePlace K,
          nnnormUnitHom v₀.Completion
            (infiniteComponent v₀ a) ^ v₀.mult) ^
        Module.finrank K L
  simp_rw [hlocal]
  calc
    (∏ W : InfinitePlace L,
        nnnormUnitHom
            (_root_.infinitePlaceBelow (K := K) W).Completion
            (infiniteComponent
              (_root_.infinitePlaceBelow (K := K) W) a) ^
          W.mult) =
        ∏ v₀ : InfinitePlace K,
          ∏ W : {W : InfinitePlace L //
              _root_.infinitePlaceBelow (K := K) W = v₀},
            nnnormUnitHom
                (_root_.infinitePlaceBelow
                  (K := K) W.val).Completion
                (infiniteComponent
                  (_root_.infinitePlaceBelow
                    (K := K) W.val) a) ^
              W.val.mult :=
      (Fintype.prod_fiberwise
        (_root_.infinitePlaceBelow (K := K))
        (fun W : InfinitePlace L =>
          nnnormUnitHom
              (_root_.infinitePlaceBelow (K := K) W).Completion
              (infiniteComponent
                (_root_.infinitePlaceBelow (K := K) W) a) ^
            W.mult)).symm
    _ =
        ∏ v₀ : InfinitePlace K,
          ∏ W : {W : InfinitePlace L //
              _root_.infinitePlaceBelow (K := K) W = v₀},
            nnnormUnitHom v₀.Completion
                (infiniteComponent v₀ a) ^
              W.val.mult := by
      apply Finset.prod_congr rfl
      intro v₀ _
      apply Finset.prod_congr rfl
      intro W _
      rw [W.property]
    _ =
        ∏ v₀ : InfinitePlace K,
          nnnormUnitHom v₀.Completion
              (infiniteComponent v₀ a) ^
            (∑ W : {W : InfinitePlace L //
                _root_.infinitePlaceBelow (K := K) W = v₀},
              W.val.mult) := by
      apply Finset.prod_congr rfl
      intro v₀ _
      exact
        Finset.prod_pow_eq_pow_sum
          Finset.univ
          (fun W : {W : InfinitePlace L //
              _root_.infinitePlaceBelow (K := K) W = v₀} =>
            W.val.mult)
          (nnnormUnitHom v₀.Completion
            (infiniteComponent v₀ a))
    _ =
        ∏ v₀ : InfinitePlace K,
          nnnormUnitHom v₀.Completion
              (infiniteComponent v₀ a) ^
            (v₀.mult * Module.finrank K L) := by
      apply Finset.prod_congr rfl
      intro v₀ _
      rw [infinitePlaceFiber_mult_sum
        (K := K) (L := L) v₀]
    _ =
        ∏ v₀ : InfinitePlace K,
          (nnnormUnitHom v₀.Completion
              (infiniteComponent v₀ a) ^ v₀.mult) ^
            Module.finrank K L := by
      apply Finset.prod_congr rfl
      intro v₀ _
      rw [pow_mul]
    _ =
        (∏ v₀ : InfinitePlace K,
          nnnormUnitHom v₀.Completion
            (infiniteComponent v₀ a) ^ v₀.mult) ^
          Module.finrank K L := by
      exact
        Finset.prod_pow
          Finset.univ
          (Module.finrank K L)
          (fun v₀ : InfinitePlace K =>
            nnnormUnitHom v₀.Completion
              (infiniteComponent v₀ a) ^ v₀.mult)

/-- Scalar extension raises the absolute idele norm to the degree of the
number-field extension. -/
theorem absoluteNorm_extension
    (a : IdeleGroup K) :
    absoluteNorm (extension K L a) =
      absoluteNorm a ^ Module.finrank K L := by
  rw [absoluteNorm_apply, absoluteNorm_apply,
    finiteAbsoluteNorm_extension,
    archimedeanNorm_extension]
  calc
    FiniteIdeleGroup.absoluteNorm (IdeleGroup.finiteCoordinates a) ^ Module.finrank K L *
          (NumberField.InfiniteAdeleRing.absoluteNorm (IdeleGroup.infinitePart a) ^
            Module.finrank K L)⁻¹ =
        FiniteIdeleGroup.absoluteNorm (IdeleGroup.finiteCoordinates a) ^ Module.finrank K L *
          (NumberField.InfiniteAdeleRing.absoluteNorm (IdeleGroup.infinitePart a))⁻¹ ^
            Module.finrank K L := by
      rw [inv_pow]
    _ =
        (FiniteIdeleGroup.absoluteNorm (IdeleGroup.finiteCoordinates a) *
          (NumberField.InfiniteAdeleRing.absoluteNorm (IdeleGroup.infinitePart a))⁻¹) ^
            Module.finrank K L := by
      rw [mul_pow]

/-- If the finite part of a rational idele is trivial, then its scalar
extension has absolute norm equal to the extension degree power of the
original absolute norm. -/
theorem absoluteNorm_relativeIdeleBaseChange_inclusion_of_finite_eq_one
    (a : IdeleGroup ℚ)
    (ha : (IdeleGroup.finiteCoordinates a) = 1) :
    absoluteNorm
        (_root_.relativeIdeleBaseChangeMulEquiv
          (K := ℚ) (L := L)
          (RelativeIdeleGroup.inclusion ℚ L a)) =
      absoluteNorm a ^ Module.finrank ℚ L := by
  change
    absoluteNorm (extension ℚ L a) =
      absoluteNorm a ^ Module.finrank ℚ L
  have hfinite : (IdeleGroup.finiteCoordinates (extension ℚ L a)) = 1 := by
    apply RestrictedProduct.ext
    intro W
    change finiteComponent W (extension ℚ L a) = 1
    rw [extension_finiteComponent]
    change
      Units.map
          (finitePlaceAdicCompletionMap ℚ L
            (_root_.finitePlaceBelow (K := ℚ) W)
            ⟨W, rfl⟩).toMonoidHom
          ((IdeleGroup.finiteCoordinates a) (_root_.finitePlaceBelow (K := ℚ) W)) =
        1
    rw [ha]
    exact map_one _
  rw [absoluteNorm_apply, absoluteNorm_apply, hfinite, ha,
    map_one, one_mul,
    archimedeanNorm_extension (K := ℚ) (L := L)]
  simpa only [map_one, one_mul] using
    (inv_pow (NumberField.InfiniteAdeleRing.absoluteNorm (IdeleGroup.infinitePart a))
      (Module.finrank ℚ L)).symm


end IdeleGroup

end
