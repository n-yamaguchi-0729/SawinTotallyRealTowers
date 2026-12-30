/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.Basic
public import Mathlib.RingTheory.Henselian
import StacksFrontier.RingTheory.Henselian.Pair.Criteria.Characterizations

/-!
# Henselian discretely valued fields

This file contains the lightweight package for a discretely valued field whose
valuation ring is Henselian at its maximal ideal.
-/

@[expose] public section

namespace ValuationTheory

noncomputable section

universe u v

namespace DiscreteValuationField

/-- The idempotent polynomial `X^2 - X` is monic in every nontrivial
coefficient ring. -/
theorem idempotentPolynomial_monic
    {R : Type*} [CommRing R] [Nontrivial R] :
    (Polynomial.X ^ 2 - Polynomial.X : Polynomial R).Monic := by
  exact Polynomial.monic_X_pow_sub (by
    rw [Polynomial.degree_X]
    norm_num)

/-- A quotient idempotent is an approximate root of `X^2 - X`. -/
theorem idempotentPolynomial_eval_mem_of_quotient_idempotent
    {R : Type*} [CommRing R] {I : Ideal R} (a0 : R)
    (ha0 : IsIdempotentElem (Ideal.Quotient.mk I a0)) :
    (Polynomial.X ^ 2 - Polynomial.X : Polynomial R).eval a0 ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change
    Ideal.Quotient.mk I
      ((Polynomial.X ^ 2 - Polynomial.X : Polynomial R).eval a0) = 0
  simpa [pow_two] using sub_eq_zero.mpr ha0.eq

/-- At a quotient idempotent, the derivative of `X^2 - X` is a unit in the
quotient. -/
theorem idempotentPolynomial_derivative_eval_isUnit_of_quotient_idempotent
    {R : Type*} [CommRing R] {I : Ideal R} (a0 : R)
    (ha0 : IsIdempotentElem (Ideal.Quotient.mk I a0)) :
    IsUnit
      (Ideal.Quotient.mk I
        ((Polynomial.X ^ 2 - Polynomial.X : Polynomial R).derivative.eval a0)) := by
  rw [isUnit_iff_exists]
  refine
    ⟨Ideal.Quotient.mk I
      ((Polynomial.X ^ 2 - Polynomial.X : Polynomial R).derivative.eval a0),
      ?_, ?_⟩
  · simp only [pow_two, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, mul_one, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, map_sub, map_add,
      map_one]
    calc
      (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) *
          (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) =
        1 + (4 * (Ideal.Quotient.mk I a0 * Ideal.Quotient.mk I a0) -
          4 * Ideal.Quotient.mk I a0) := by
          ring
      _ = 1 := by
          rw [ha0.eq]
          ring
  · simp only [pow_two, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, mul_one, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, map_sub, map_add,
      map_one]
    calc
      (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) *
          (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) =
        1 + (4 * (Ideal.Quotient.mk I a0 * Ideal.Quotient.mk I a0) -
          4 * Ideal.Quotient.mk I a0) := by
          ring
      _ = 1 := by
          rw [ha0.eq]
          ring

/-- Quotient form of idempotent lifting for Henselian pairs: every idempotent
modulo the Henselian ideal has an idempotent representative. -/
theorem exists_idempotent_lift_of_henselianRing
    {R : Type u} [CommRing R] {I : Ideal R} [HenselianRing R I]
    (e : R ⧸ I) (he : IsIdempotentElem e) :
    ∃ e' : R, IsIdempotentElem e' ∧ Ideal.Quotient.mk I e' = e := by
  have h : InducesBijectionOnIdempotents I := by
    have hfin : ∀ (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B],
        InducesBijectionOnIdempotents (I.map (algebraMap R B)) :=
      ((henselianPair_tfae_exists.{u, u} R I).out 1 3).mp (henselianPair_of_henselianRing R I)
    simpa only [Algebra.algebraMap_self, Ideal.map_id] using hfin R
  obtain ⟨a, ha⟩ := h.2 ⟨e, he⟩
  exact ⟨a.val, a.property, congrArg Subtype.val ha⟩

/-- Chosen-representative form of idempotent lifting for Henselian pairs. -/
theorem exists_idempotent_lift_of_henselianRing_mk
    {R : Type*} [CommRing R] {I : Ideal R} [HenselianRing R I]
    (a0 : R) (ha0 : IsIdempotentElem (Ideal.Quotient.mk I a0)) :
    ∃ e : R,
      IsIdempotentElem e ∧
        Ideal.Quotient.mk I e = Ideal.Quotient.mk I a0 ∧
        e - a0 ∈ I := by
  obtain ⟨e, he, hmap⟩ := exists_idempotent_lift_of_henselianRing _ ha0
  exact ⟨e, he, hmap, Ideal.Quotient.eq.mp hmap⟩

/-- Idempotents lift along a surjective ring map whose kernel is a Henselian ideal. -/
theorem exists_idempotent_lift_of_surjective_henselianRing_ker
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f)
    [HenselianRing R (RingHom.ker f)]
    (e : S) (he : IsIdempotentElem e) :
    ∃ e' : R, IsIdempotentElem e' ∧ f e' = e := by
  obtain ⟨a, rfl⟩ := hf e
  have ha : IsIdempotentElem (Ideal.Quotient.mk (RingHom.ker f) a) := by
    rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_mul,
      he.eq, sub_self]
  obtain ⟨b, hb, _, hba⟩ := exists_idempotent_lift_of_henselianRing_mk a ha
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hba
  exact ⟨b, hb, hba⟩

/-- A Henselian discretely valued field. -/
structure HenselianDVF (K : Type u) [Field K] extends DVF.{u, v} K where
  /-- The valuation ring is Henselian along its maximal ideal. -/
  [instHenselian : HenselianRing toDVF.valuationSubring toDVF.maximalIdeal]

attribute [instance] HenselianDVF.instHenselian

namespace HenselianDVF

variable {K : Type u} [Field K]

/-- Introduces the abbreviation `valuationSubring`. -/
abbrev valuationSubring (F : HenselianDVF.{u, v} K) : Type u :=
  F.toDVF.valuationSubring

/-- Introduces the abbreviation `maximalIdeal`. -/
abbrev maximalIdeal (F : HenselianDVF.{u, v} K) : Ideal F.valuationSubring :=
  F.toDVF.maximalIdeal

/-- Introduces the abbreviation `residueField`. -/
abbrev residueField (F : HenselianDVF.{u, v} K) : Type u :=
  F.toDVF.residueField

/-- Introduces the abbreviation `residueMap`. -/
abbrev residueMap (F : HenselianDVF.{u, v} K) :
    RingHom F.valuationSubring F.residueField :=
  F.toDVF.residueMap

/-- Every residue-field polynomial admits a coefficientwise lift to the
valuation ring. -/
theorem exists_polynomial_lift_residue (F : HenselianDVF.{u, v} K)
    (fbar : Polynomial F.residueField) :
    ∃ f : Polynomial F.valuationSubring, f.map F.residueMap = fbar := by
  classical
  choose c hc using fun n : ℕ => F.toDVF.residue_surjective (fbar.coeff n)
  let f : Polynomial F.valuationSubring :=
    fbar.support.sum fun n => Polynomial.monomial n (c n)
  refine ⟨f, ?_⟩
  ext n
  rw [Polynomial.coeff_map]
  change F.residueMap
      ((fbar.support.sum fun b => Polynomial.monomial b (c b)).coeff n) = fbar.coeff n
  rw [Polynomial.finsetSum_coeff, map_sum]
  by_cases hn : n ∈ fbar.support
  · rw [Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial_same, hc n]
    · intro b hb hbn
      rw [Polynomial.coeff_monomial_of_ne (c b) hbn.symm, map_zero]
    · intro hnot
      exact False.elim (hnot hn)
  · have hcoeff : fbar.coeff n = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hn
    rw [hcoeff]
    refine Finset.sum_eq_zero ?_
    intro b hb
    have hbn : n ≠ b := by
      intro h
      exact hn (h.symm ▸ hb)
    rw [Polynomial.coeff_monomial_of_ne (c b) hbn, map_zero]

/-- The valuation subring of the henselian model is a discrete valuation ring. -/
theorem valuationSubring_isDiscreteValuationRing (F : HenselianDVF.{u, v} K) :
    IsDiscreteValuationRing F.valuationSubring :=
  F.toDVF.valuationSubring_isDiscreteValuationRing

/-- The valuation subring of the henselian discrete valuation field is henselian. -/
theorem henselianRing (F : HenselianDVF.{u, v} K) :
    HenselianRing F.valuationSubring F.maximalIdeal := by
  change HenselianRing F.toDVF.valuationSubring F.toDVF.maximalIdeal
  infer_instance

/-- The maximal ideal of a Henselian DVF valuation ring is nonzero. -/
theorem maximalIdeal_ne_bot (F : HenselianDVF.{u, v} K) :
    F.maximalIdeal ≠ ⊥ :=
  F.toDVF.maximalIdeal_ne_bot

/-- Hensel's lemma in the simple-root form used by mathlib. -/
theorem exists_lift_root_simple (F : HenselianDVF.{u, v} K)
    (f : Polynomial F.valuationSubring) (hf : f.Monic) (a0 : F.valuationSubring)
    (hroot : f.eval a0 ∈ F.maximalIdeal)
    (hsimple : IsUnit (Ideal.Quotient.mk F.maximalIdeal (f.derivative.eval a0))) :
    ∃ a : F.valuationSubring, f.IsRoot a ∧ a - a0 ∈ F.maximalIdeal :=
  HenselianRing.is_henselian f hf a0 hroot hsimple

end HenselianDVF

end DiscreteValuationField

end

end ValuationTheory
