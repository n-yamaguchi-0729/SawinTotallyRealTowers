/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.Algebraic

/-! # Restriction and coarsening of valuation rings -/

@[expose] public section

/-- The valuation of a positive power of a nonzero algebraic element is the valuation of
a nonzero element of the base field. -/
theorem ValuationSubring.exists_pow_valuation_eq_valuation_algebraMap_of_isAlgebraic
    {E F : Type*} [Field E] [Field F] [Algebra E F] [Algebra.IsAlgebraic E F]
    (O : ValuationSubring F) {g : F} (hg : g ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : E, c ≠ 0 ∧ O.valuation (g ^ n) = O.valuation (algebraMap E F c) := by
  obtain ⟨n, c, hn, _, h⟩ := O.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := E) g)
  refine ⟨n, hn, c, ?_, (map_pow O.valuation g n).trans h⟩
  rintro rfl
  rw [map_zero, map_zero] at h
  exact pow_ne_zero n ((O.valuation.ne_zero_iff).mpr hg) h

/-- Comparable valuation subrings of an algebraic extension are equal if they restrict to
the same valuation subring of the base field. -/
theorem ValuationSubring.eq_of_le_of_comap_eq
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {V W : ValuationSubring L} (hle : V ≤ W)
    (hcomap : V.comap (algebraMap K L) = W.comap (algebraMap K L)) : V = W := by
  refine le_antisymm hle fun x hx ↦ ?_
  obtain ⟨n, r, hn, _, heq⟩ := V.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  have heqW : W.valuation x ^ n = W.valuation (algebraMap K L r) := by
    simpa only [map_pow, ValuationSubring.mapOfLE_valuation_apply] using
      congrArg (V.mapOfLE W hle) heq
  have hr : r ∈ W.comap (algebraMap K L) := (W.valuation_le_one_iff _).mp (by
    rw [← heqW]
    exact pow_le_one₀ zero_le ((W.valuation_le_one_iff x).mpr hx))
  have hrV : r ∈ V.comap (algebraMap K L) := hcomap.symm ▸ hr
  apply (V.valuation_le_one_iff x).mp
  apply (pow_le_one_iff_of_nonneg zero_le hn.ne').mp
  rw [heq]
  exact (V.valuation_le_one_iff _).mpr hrV

/-- A valuation subring in an algebraic extension is the whole field if its restriction is
the whole base field. -/
theorem ValuationSubring.eq_top_of_comap_eq_top
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (A : ValuationSubring L) (h : A.comap (algebraMap K L) = ⊤) : A = ⊤ := by
  have hTop : (⊤ : ValuationSubring L).comap (algebraMap K L) = ⊤ := by
    apply top_unique
    intro x _
    exact ValuationSubring.mem_comap.mpr (ValuationSubring.mem_top _)
  exact ValuationSubring.eq_of_le_of_comap_eq (ValuationSubring.le_top A) (h.trans hTop.symm)

/-- Restriction of the valuation of an overring gives the same order on the base field
as the valuation of the comap subring. -/
theorem ValuationSubring.valuation_comap_isEquiv {K L : Type*} [Field K] [Field L]
    (V : ValuationSubring L) (f : K →+* L) :
    (V.valuation.comap f).IsEquiv (V.comap f).valuation := by
  have h : (V.valuation.comap f).valuationSubring = V.comap f := by
    ext x
    simp only [Valuation.mem_valuationSubring_iff, Valuation.comap_apply,
      V.valuation_le_one_iff, ValuationSubring.mem_comap]
  rw [← h]
  exact (V.valuation.comap f).isEquiv_valuation_valuationSubring

/-- A field homomorphism restricted to the comap valuation ring. -/
def ValuationSubring.comapHom {K L : Type*} [Field K] [Field L]
    (V : ValuationSubring L) (f : K →+* L) : V.comap f →+* V :=
  f.restrict (V.comap f) V (fun _ hx => hx)

@[simp] theorem ValuationSubring.coe_comapHom_apply {K L : Type*} [Field K] [Field L]
    (V : ValuationSubring L) (f : K →+* L) (x : V.comap f) :
    ((V.comapHom f x : V) : L) = f (x : K) := rfl

theorem ValuationSubring.algebraMap_comp_comapHom {K L : Type*} [Field K] [Field L]
    (V : ValuationSubring L) (f : K →+* L) :
    (algebraMap V L).comp (V.comapHom f) = f.comp (algebraMap (V.comap f) K) :=
  RingHom.ext fun _ => rfl

instance ValuationSubring.isLocalHom_comapHom {K L : Type*} [Field K] [Field L]
    (V : ValuationSubring L) (f : K →+* L) : IsLocalHom (V.comapHom f) where
  map_nonunit := by
    intro x hx
    rw [ValuationSubring.valuation_eq_one_iff] at hx ⊢
    exact (V.valuation_comap_isEquiv f).eq_one_iff_eq_one.mp hx

section Restriction

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {O : ValuationSubring K} {V : ValuationSubring L}

theorem ValuationSubring.algebraMap_mem_iff_of_comap_eq
    (hV : V.comap (algebraMap K L) = O) (x : K) :
    algebraMap K L x ∈ V ↔ x ∈ O := by
  rw [← ValuationSubring.mem_comap (A := V) (f := algebraMap K L), hV]

theorem ValuationSubring.valuation_algebraMap_le_one_of_comap_eq
    (hV : V.comap (algebraMap K L) = O) {x : K} (hx : x ∈ O) :
    V.valuation (algebraMap K L x) ≤ 1 :=
  (V.valuation_le_one_iff _).mpr ((ValuationSubring.algebraMap_mem_iff_of_comap_eq hV x).mpr hx)

theorem ValuationSubring.valuation_algebraMap_lt_one_iff_of_comap_eq
    (hV : V.comap (algebraMap K L) = O) (x : K) :
    V.valuation (algebraMap K L x) < 1 ↔ O.valuation x < 1 := by
  subst O
  exact (V.valuation_comap_isEquiv (algebraMap K L)).lt_one_iff_lt_one

theorem ValuationSubring.valuation_algebraMap_eq_one_iff_of_comap_eq
    (hV : V.comap (algebraMap K L) = O) (x : K) :
    V.valuation (algebraMap K L x) = 1 ↔ O.valuation x = 1 := by
  subst O
  exact (V.valuation_comap_isEquiv (algebraMap K L)).eq_one_iff_eq_one

/-- Perturbing the vectors by elements in the maximal ideal preserves the valuation one
of a sum with integral coefficients from the base field. -/
theorem ValuationSubring.valuation_sum_algebraMap_mul_eq_one_of_sub
    (hV : V.comap (algebraMap K L) = O) {ι : Type*} (s : Finset ι) (a : ι → K)
    (ha : ∀ i, a i ∈ O) (w w' : ι → L) (hw : ∀ i ∈ s, a i ≠ 0 → V.valuation (w' i - w i) < 1)
    (h : V.valuation (∑ i ∈ s, algebraMap K L (a i) * w i) = 1) :
    V.valuation (∑ i ∈ s, algebraMap K L (a i) * w' i) = 1 := by
  let x := ∑ i ∈ s, algebraMap K L (a i) * w i
  let y := ∑ i ∈ s, algebraMap K L (a i) * w' i
  have hxy : y - x = ∑ i ∈ s, algebraMap K L (a i) * (w' i - w i) := by
    dsimp only [x, y]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm
  have hlt : V.valuation (y - x) < V.valuation x := by
    rw [hxy, show V.valuation x = 1 from h]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i hi
    by_cases hzero : a i = 0
    · rw [hzero, map_zero, zero_mul, map_zero]
      exact zero_lt_one
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le
        (ValuationSubring.valuation_algebraMap_le_one_of_comap_eq hV (ha i))).trans_lt
        (hw i hi hzero)
  have he := V.valuation.map_add_eq_of_lt_right hlt
  simpa only [sub_add_cancel] using he.trans (show V.valuation x = 1 from h)

end Restriction
