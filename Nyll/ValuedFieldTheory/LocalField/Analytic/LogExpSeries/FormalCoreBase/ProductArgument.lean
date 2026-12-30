/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Nyll.ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalCoreBase.PowerSeriesComposition
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Finsupp

/-!
# The two-variable formal logarithm product argument

This module defines `X + Y + XY`, its logarithmic substitution, and the
support description needed for the formal product formula.
-/



@[expose] public section

noncomputable section

attribute [local instance] Classical.propDecidable

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

/-- The two-variable argument of the product formula:
`(1 + X) * (1 + Y) - 1 = X + Y + X*Y`. -/
def formalLogOnePlusProductArgument
    (A : Type*) [CommRing A] : MvPowerSeries (Fin 2) A :=
  MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) +
    MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)

/-- The polynomial incarnation of the two-variable product argument
`(1 + X) * (1 + Y) - 1 = X + Y + XY`. -/
def formalLogOnePlusProductArgumentPolynomial
    (A : Type*) [CommSemiring A] : MvPolynomial (Fin 2) A :=
  MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) +
    MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)

/-- The formal product argument is the power-series image of the corresponding
finite polynomial. -/
theorem formalLogOnePlusProductArgument_eq_coe_polynomial
    (A : Type*) [CommRing A] :
    formalLogOnePlusProductArgument A =
      (formalLogOnePlusProductArgumentPolynomial A :
        MvPowerSeries (Fin 2) A) := by
  simp only [formalLogOnePlusProductArgument,
    formalLogOnePlusProductArgumentPolynomial, MvPolynomial.coe_add,
    MvPolynomial.coe_mul, MvPolynomial.coe_X]

/-- Evaluating the polynomial product argument at `(x,y)` gives
`x + y + xy`. -/
@[simp] theorem formalLogOnePlusProductArgumentPolynomial_eval_pair
    (A : Type*) [CommSemiring A] (x y : A) :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y)
        (formalLogOnePlusProductArgumentPolynomial A) =
      x + y + x * y := by
  simp only [Fin.isValue, formalLogOnePlusProductArgumentPolynomial, map_add, MvPolynomial.eval_X,
    ↓reduceIte, one_ne_zero, map_mul]

/--
Establishes the identity `formalLogOnePlusProductArgument A = (1 + MvPowerSeries.X (0 : Fin 2)) *
(1 + MvPowerSeries.X (1 : Fin 2)) - 1`.
-/
theorem formalLogOnePlusProductArgument_eq_mul_sub_one
    (A : Type*) [CommRing A] :
    formalLogOnePlusProductArgument A =
      (1 + MvPowerSeries.X (0 : Fin 2)) *
          (1 + MvPowerSeries.X (1 : Fin 2)) - 1 := by
  let X0 : MvPowerSeries (Fin 2) A := MvPowerSeries.X (0 : Fin 2)
  let X1 : MvPowerSeries (Fin 2) A := MvPowerSeries.X (1 : Fin 2)
  change X0 + X1 + X0 * X1 = (1 + X0) * (1 + X1) - 1
  ring

/-- Adding one to the product argument recovers
`(1 + X) * (1 + Y)`. -/
theorem formalLogOnePlusProductArgument_one_add
    (A : Type*) [CommRing A] :
    1 + formalLogOnePlusProductArgument A =
      (1 + MvPowerSeries.X (0 : Fin 2)) *
        (1 + MvPowerSeries.X (1 : Fin 2)) := by
  rw [formalLogOnePlusProductArgument_eq_mul_sub_one]
  ring

/--
Establishes the identity `MvPowerSeries.constantCoeff (formalLogOnePlusProductArgument A) = 0`.
-/
theorem formalLogOnePlusProductArgument_constantCoeff
    (A : Type*) [CommRing A] :
    MvPowerSeries.constantCoeff (formalLogOnePlusProductArgument A) = 0 := by
  rw [formalLogOnePlusProductArgument_eq_mul_sub_one]
  simp only [map_sub, map_mul, map_add, map_one,
    MvPowerSeries.constantCoeff_X, add_zero, mul_one, sub_self]

/--
The formal product argument has zero constant coefficient, so it admits substitution into the
logarithm power series.
-/
theorem formalLogOnePlusProductArgument_hasSubst
    (A : Type*) [CommRing A] :
    PowerSeries.HasSubst (formalLogOnePlusProductArgument A) :=
  PowerSeries.HasSubst.of_constantCoeff_zero
    (formalLogOnePlusProductArgument_constantCoeff A)

/--
Establishes the identity `MvPowerSeries.coeff e (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1
: Fin 2) : MvPowerSeries (Fin 2) A) = if e = Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 :
Fin 2) 1 then 1 else 0`.
-/
theorem formalLogOnePlusProductArgument_mulVariables_coeff
    (A : Type*) [CommRing A] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
        (MvPowerSeries.X (0 : Fin 2) *
          MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) =
      if e =
          Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1
      then 1 else 0 := by
  change MvPowerSeries.coeff e
      (MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 1) (1 : A) *
        MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 1) (1 : A)) =
    if e =
        Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1
    then 1 else 0
  rw [MvPowerSeries.monomial_mul_monomial]
  simp only [MvPowerSeries.coeff_monomial, mul_one]

/--
Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductArgument A) = (if e =
Finsupp.single (0 : Fin 2) 1 then 1 else 0) + (if e = Finsupp.single (1 : Fin 2) 1 then 1 else 0)
+ (if e = Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 then 1 else 0)`.
-/
theorem formalLogOnePlusProductArgument_coeff
    (A : Type*) [CommRing A] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (formalLogOnePlusProductArgument A) =
      (if e = Finsupp.single (0 : Fin 2) 1 then 1 else 0) +
        (if e = Finsupp.single (1 : Fin 2) 1 then 1 else 0) +
          (if e =
              Finsupp.single (0 : Fin 2) 1 +
                Finsupp.single (1 : Fin 2) 1
            then 1 else 0) := by
  simp only [formalLogOnePlusProductArgument, map_add, MvPowerSeries.coeff_X,
    formalLogOnePlusProductArgument_mulVariables_coeff]

/-- Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductArgument A) = 0`. -/
theorem formalLogOnePlusProductArgument_coeff_eq_zero_of_not_basic
    (A : Type*) [CommRing A] (e : Fin 2 →₀ ℕ)
    (hleft : e ≠ Finsupp.single (0 : Fin 2) 1)
    (hright : e ≠ Finsupp.single (1 : Fin 2) 1)
    (hmixed :
      e ≠
        Finsupp.single (0 : Fin 2) 1 +
          Finsupp.single (1 : Fin 2) 1) :
    MvPowerSeries.coeff e (formalLogOnePlusProductArgument A) = 0 := by
  rw [formalLogOnePlusProductArgument_coeff]
  rw [ite_eq_right hleft, ite_eq_right hright, ite_eq_right hmixed, add_zero, add_zero]

/-- Establishes the inequality `Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1`. -/
theorem finsupp_fin_two_single_left_ne_single_right :
    Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
  intro h
  have hcoord := congrArg (fun e : Fin 2 →₀ ℕ => e (0 : Fin 2)) h
  norm_num [Finsupp.single_apply, add_apply] at hcoord

/--
Establishes the inequality `Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 +
Finsupp.single (1 : Fin 2) 1`.
-/
theorem finsupp_fin_two_single_left_ne_mixed :
    Finsupp.single (0 : Fin 2) 1 ≠
      Finsupp.single (0 : Fin 2) 1 +
        Finsupp.single (1 : Fin 2) 1 := by
  intro h
  have hcoord := congrArg (fun e : Fin 2 →₀ ℕ => e (1 : Fin 2)) h
  norm_num [Finsupp.single_apply, add_apply] at hcoord

/--
Establishes the inequality `Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 +
Finsupp.single (1 : Fin 2) 1`.
-/
theorem finsupp_fin_two_single_right_ne_mixed :
    Finsupp.single (1 : Fin 2) 1 ≠
      Finsupp.single (0 : Fin 2) 1 +
        Finsupp.single (1 : Fin 2) 1 := by
  intro h
  have hcoord := congrArg (fun e : Fin 2 →₀ ℕ => e (0 : Fin 2)) h
  norm_num [Finsupp.single_apply, add_apply] at hcoord

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)
(formalLogOnePlusProductArgument A) = 1`.
-/
@[simp] theorem formalLogOnePlusProductArgument_coeff_single_left
    (A : Type*) [CommRing A] :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)
        (formalLogOnePlusProductArgument A) = 1 := by
  rw [formalLogOnePlusProductArgument_coeff]
  rw [ite_eq_left rfl, ite_eq_right finsupp_fin_two_single_left_ne_single_right,
    ite_eq_right finsupp_fin_two_single_left_ne_mixed, add_zero, add_zero]

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)
(formalLogOnePlusProductArgument A) = 1`.
-/
@[simp] theorem formalLogOnePlusProductArgument_coeff_single_right
    (A : Type*) [CommRing A] :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)
        (formalLogOnePlusProductArgument A) = 1 := by
  rw [formalLogOnePlusProductArgument_coeff]
  have hrightLeft :
      Finsupp.single (1 : Fin 2) 1 ≠
        Finsupp.single (0 : Fin 2) 1 :=
    finsupp_fin_two_single_left_ne_single_right.symm
  rw [ite_eq_right hrightLeft, ite_eq_left rfl,
    ite_eq_right finsupp_fin_two_single_right_ne_mixed, zero_add, add_zero]

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 :
Fin 2) 1) (formalLogOnePlusProductArgument A) = 1`.
-/
@[simp] theorem formalLogOnePlusProductArgument_coeff_mixed
    (A : Type*) [CommRing A] :
    MvPowerSeries.coeff
        (Finsupp.single (0 : Fin 2) 1 +
          Finsupp.single (1 : Fin 2) 1)
        (formalLogOnePlusProductArgument A) = 1 := by
  rw [formalLogOnePlusProductArgument_coeff]
  have hmixedLeft :
      Finsupp.single (0 : Fin 2) 1 +
          Finsupp.single (1 : Fin 2) 1 ≠
        Finsupp.single (0 : Fin 2) 1 :=
    finsupp_fin_two_single_left_ne_mixed.symm
  have hmixedRight :
      Finsupp.single (0 : Fin 2) 1 +
          Finsupp.single (1 : Fin 2) 1 ≠
        Finsupp.single (1 : Fin 2) 1 :=
    finsupp_fin_two_single_right_ne_mixed.symm
  rw [ite_eq_right hmixedLeft, ite_eq_right hmixedRight, ite_eq_left rfl, add_zero, zero_add]

/-- Proves the bound `e (0 : Fin 2) ≤ 1`. -/
theorem formalLogOnePlusProductArgument_coeff_ne_zero_left_coord_le_one
    (A : Type*) [CommRing A] (e : Fin 2 →₀ ℕ)
    (hcoeff : MvPowerSeries.coeff e
      (formalLogOnePlusProductArgument A) ≠ 0) :
    e (0 : Fin 2) ≤ 1 := by
  by_contra hle
  have hgt : 1 < e (0 : Fin 2) := Nat.lt_of_not_ge hle
  have hleft : e ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro he
    have hcoord : e (0 : Fin 2) ≤ 1 := by rw [he, Finsupp.single_eq_same]
    exact (not_le_of_gt hgt) hcoord
  have hright : e ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro he
    have hcoord : e (0 : Fin 2) ≤ 1 := by
      rw [he, Finsupp.single_eq_of_ne zero_ne_one]
      exact Nat.zero_le _
    exact (not_le_of_gt hgt) hcoord
  have hmixed :
      e ≠
        Finsupp.single (0 : Fin 2) 1 +
          Finsupp.single (1 : Fin 2) 1 := by
    intro he
    have hcoord : e (0 : Fin 2) ≤ 1 := by
      rw [he, add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne zero_ne_one, add_zero]
    exact (not_le_of_gt hgt) hcoord
  exact hcoeff
    (formalLogOnePlusProductArgument_coeff_eq_zero_of_not_basic
      A e hleft hright hmixed)

/-- Proves the bound `e (1 : Fin 2) ≤ 1`. -/
theorem formalLogOnePlusProductArgument_coeff_ne_zero_right_coord_le_one
    (A : Type*) [CommRing A] (e : Fin 2 →₀ ℕ)
    (hcoeff : MvPowerSeries.coeff e
      (formalLogOnePlusProductArgument A) ≠ 0) :
    e (1 : Fin 2) ≤ 1 := by
  by_contra hle
  have hgt : 1 < e (1 : Fin 2) := Nat.lt_of_not_ge hle
  have hleft : e ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro he
    have hcoord : e (1 : Fin 2) ≤ 1 := by
      rw [he, Finsupp.single_eq_of_ne one_ne_zero]
      exact Nat.zero_le _
    exact (not_le_of_gt hgt) hcoord
  have hright : e ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro he
    have hcoord : e (1 : Fin 2) ≤ 1 := by rw [he, Finsupp.single_eq_same]
    exact (not_le_of_gt hgt) hcoord
  have hmixed :
      e ≠
        Finsupp.single (0 : Fin 2) 1 +
          Finsupp.single (1 : Fin 2) 1 := by
    intro he
    have hcoord : e (1 : Fin 2) ≤ 1 := by
      rw [he, add_apply, Finsupp.single_eq_of_ne one_ne_zero,
        Finsupp.single_eq_same, zero_add]
    exact (not_le_of_gt hgt) hcoord
  exact hcoeff
    (formalLogOnePlusProductArgument_coeff_eq_zero_of_not_basic
      A e hleft hright hmixed)

/-- Establishes the identity `e = 0`. -/
theorem finsupp_fin_two_eq_zero_of_coords_eq_zero
    (e : Fin 2 →₀ ℕ)
    (hleft : e (0 : Fin 2) = 0) (hright : e (1 : Fin 2) = 0) :
    e = 0 := by
  ext i
  fin_cases i
  · exact hleft
  · exact hright

/-- Establishes the identity `e = Finsupp.single (0 : Fin 2) 1`. -/
theorem finsupp_fin_two_eq_single_left_of_coords_eq
    (e : Fin 2 →₀ ℕ)
    (hleft : e (0 : Fin 2) = 1) (hright : e (1 : Fin 2) = 0) :
    e = Finsupp.single (0 : Fin 2) 1 := by
  ext i
  fin_cases i
  · exact hleft.trans Finsupp.single_eq_same.symm
  · exact hright.trans (Finsupp.single_eq_of_ne one_ne_zero).symm

/-- Establishes the identity `e = Finsupp.single (1 : Fin 2) 1`. -/
theorem finsupp_fin_two_eq_single_right_of_coords_eq
    (e : Fin 2 →₀ ℕ)
    (hleft : e (0 : Fin 2) = 0) (hright : e (1 : Fin 2) = 1) :
    e = Finsupp.single (1 : Fin 2) 1 := by
  ext i
  fin_cases i
  · exact hleft.trans (Finsupp.single_eq_of_ne zero_ne_one).symm
  · exact hright.trans Finsupp.single_eq_same.symm

/-- Establishes the identity `e = Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1`. -/
theorem finsupp_fin_two_eq_mixed_of_coords_eq_one
    (e : Fin 2 →₀ ℕ)
    (hleft : e (0 : Fin 2) = 1) (hright : e (1 : Fin 2) = 1) :
    e =
      Finsupp.single (0 : Fin 2) 1 +
        Finsupp.single (1 : Fin 2) 1 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, hleft, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne zero_ne_one, add_zero]
  · simp only [Fin.mk_one, Fin.isValue, hright, add_apply,
      Finsupp.single_eq_of_ne one_ne_zero, Finsupp.single_eq_same, zero_add]

/--
Establishes the identity `e = Finsupp.single (0 : Fin 2) 1 ∨ e = Finsupp.single (1 : Fin 2) 1 ∨ e
= Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1`.
-/
theorem formalLogOnePlusProductArgument_coeff_ne_zero_eq_basic
    (A : Type*) [CommRing A] (e : Fin 2 →₀ ℕ)
    (hcoeff : MvPowerSeries.coeff e
      (formalLogOnePlusProductArgument A) ≠ 0) :
    e = Finsupp.single (0 : Fin 2) 1 ∨
      e = Finsupp.single (1 : Fin 2) 1 ∨
        e =
          Finsupp.single (0 : Fin 2) 1 +
            Finsupp.single (1 : Fin 2) 1 := by
  have hleftle :
      e (0 : Fin 2) ≤ 1 :=
    formalLogOnePlusProductArgument_coeff_ne_zero_left_coord_le_one A e hcoeff
  have hrightle :
      e (1 : Fin 2) ≤ 1 :=
    formalLogOnePlusProductArgument_coeff_ne_zero_right_coord_le_one A e hcoeff
  have hzeroCoeff :
      MvPowerSeries.coeff (0 : Fin 2 →₀ ℕ)
        (formalLogOnePlusProductArgument A) = 0 := by
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using
      formalLogOnePlusProductArgument_constantCoeff A
  have hnotzero : e ≠ 0 := by
    intro he
    exact hcoeff (by simpa [he] using hzeroCoeff)
  rcases (Nat.le_one_iff_eq_zero_or_eq_one).1 hleftle with hleft0 | hleft1
  · rcases (Nat.le_one_iff_eq_zero_or_eq_one).1 hrightle with hright0 | hright1
    · exfalso
      exact hnotzero
        (finsupp_fin_two_eq_zero_of_coords_eq_zero e hleft0 hright0)
    · exact Or.inr <| Or.inl <|
        finsupp_fin_two_eq_single_right_of_coords_eq e hleft0 hright1
  · rcases (Nat.le_one_iff_eq_zero_or_eq_one).1 hrightle with hright0 | hright1
    · exact Or.inl <|
        finsupp_fin_two_eq_single_left_of_coords_eq e hleft1 hright0
    · exact Or.inr <| Or.inr <|
        finsupp_fin_two_eq_mixed_of_coords_eq_one e hleft1 hright1

/--
Establishes the identity `l i = Finsupp.single (0 : Fin 2) 1 ∨ l i = Finsupp.single (1 : Fin 2) 1
∨ l i = Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1`.
-/
theorem formalLogOnePlusProductArgument_pow_term_factor_eq_basic_of_prod_ne_zero
    (A : Type*) [CommRing A] {q : ℕ}
    {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hprod :
      (∏ i ∈ Finset.range q,
        MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A)) ≠ 0)
    {i : ℕ} (hi : i ∈ Finset.range q) :
    l i = Finsupp.single (0 : Fin 2) 1 ∨
      l i = Finsupp.single (1 : Fin 2) 1 ∨
        l i =
          Finsupp.single (0 : Fin 2) 1 +
            Finsupp.single (1 : Fin 2) 1 := by
  have hfactor :
      MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A) ≠ 0 := by
    intro hzero
    exact hprod (Finset.prod_eq_zero hi hzero)
  exact formalLogOnePlusProductArgument_coeff_ne_zero_eq_basic A (l i) hfactor


end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
