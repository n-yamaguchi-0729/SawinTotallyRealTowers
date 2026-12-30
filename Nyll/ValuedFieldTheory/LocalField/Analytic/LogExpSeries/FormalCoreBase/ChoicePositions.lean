/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Nyll.ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalCoreBase.ExplicitChoiceCounts

/-!
# Realizing formal-product choices by position sets

This module constructs a basic-factor choice from its mixed and left position
sets and proves the resulting position-count formulas.
-/



@[expose] public section

noncomputable section

attribute [local instance] Classical.propDecidable

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

/-- The left basic exponent vector. -/
noncomputable def formalLogOnePlusProductArgumentBasicFactorLeft :
    Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) 1

/-- The right basic exponent vector. -/
noncomputable def formalLogOnePlusProductArgumentBasicFactorRight :
    Fin 2 →₀ ℕ :=
  Finsupp.single (1 : Fin 2) 1

/-- The mixed basic exponent vector. -/
noncomputable def formalLogOnePlusProductArgumentBasicFactorMixed :
    Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1

/--
Characterizes `formalLogOnePlusProductArgumentBasicFactorLabel m = (2 : Fin 3)` by the equivalent
condition `m = formalLogOnePlusProductArgumentBasicFactorMixed`.
-/
theorem formalLogOnePlusProductArgumentBasicFactorLabel_eq_two_iff_of_basic
    {m : Fin 2 →₀ ℕ}
    (hm : formalLogOnePlusProductArgumentBasicFactor m) :
    formalLogOnePlusProductArgumentBasicFactorLabel m = (2 : Fin 3) ↔
      m = formalLogOnePlusProductArgumentBasicFactorMixed := by
  constructor
  · intro h
    rcases hm with hleft | hright | hmixed
    · rw [hleft, formalLogOnePlusProductArgumentBasicFactorLabel_left] at h
      exact False.elim ((by decide : (0 : Fin 3) ≠ 2) h)
    · rw [hright, formalLogOnePlusProductArgumentBasicFactorLabel_right] at h
      exact False.elim ((by decide : (1 : Fin 3) ≠ 2) h)
    · simpa [formalLogOnePlusProductArgumentBasicFactorMixed] using hmixed
  · intro h
    rw [h, formalLogOnePlusProductArgumentBasicFactorMixed,
      formalLogOnePlusProductArgumentBasicFactorLabel_mixed]

/-- The basic-factor sequence with mixed positions `M`, left positions `L`,
and right factors in every remaining position below `q`. -/
noncomputable def formalLogOnePlusProductArgumentChoiceFromMixedLeft
    (q : ℕ) (M L : Finset ℕ) : ℕ →₀ (Fin 2 →₀ ℕ) :=
  Finsupp.onFinset (Finset.range q)
    (fun i =>
      if i ∈ Finset.range q then
        if i ∈ M then formalLogOnePlusProductArgumentBasicFactorMixed
        else if i ∈ L then formalLogOnePlusProductArgumentBasicFactorLeft
        else formalLogOnePlusProductArgumentBasicFactorRight
      else 0)
    (by
      intro i hi
      by_cases hq : i ∈ Finset.range q
      · exact hq
      · exact False.elim (hi (ite_eq_right hq)))

/--
Establishes the identity `formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i = if i ∈ M
then formalLogOnePlusProductArgumentBasicFactorMixed else if i ∈ L then
formalLogOnePlusProductArgumentBasicFactorLeft else
formalLogOnePlusProductArgumentBasicFactorRight`.
-/
@[simp] theorem formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem
    {q : ℕ} {M L : Finset ℕ} {i : ℕ} (hi : i ∈ Finset.range q) :
    formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i =
      if i ∈ M then formalLogOnePlusProductArgumentBasicFactorMixed
      else if i ∈ L then formalLogOnePlusProductArgumentBasicFactorLeft
      else formalLogOnePlusProductArgumentBasicFactorRight := by
  exact ite_eq_left hi

/-- Establishes the identity `formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i = 0`. -/
@[simp] theorem formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_not_mem
    {q : ℕ} {M L : Finset ℕ} {i : ℕ} (hi : i ∉ Finset.range q) :
    formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i = 0 := by
  exact ite_eq_right hi

/-- Positions below `q` at which `l` has the mixed-factor label. -/
noncomputable def formalLogOnePlusProductArgumentMixedPositions
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) : Finset ℕ :=
  (Finset.range q).filter fun i =>
    formalLogOnePlusProductArgumentBasicFactorLabel (l i) = (2 : Fin 3)

/-- Positions below `q` at which `l` has the left-factor label. -/
noncomputable def formalLogOnePlusProductArgumentLeftPositions
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) : Finset ℕ :=
  (Finset.range q).filter fun i =>
    formalLogOnePlusProductArgumentBasicFactorLabel (l i) = (0 : Fin 3)

/-- Positions below `q` at which `l` has the right-factor label. -/
noncomputable def formalLogOnePlusProductArgumentRightPositions
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) : Finset ℕ :=
  (Finset.range q).filter fun i =>
    formalLogOnePlusProductArgumentBasicFactorLabel (l i) = (1 : Fin 3)

/--
Establishes the identity `(formalLogOnePlusProductArgumentMixedPositions q l).card =
formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2`.
-/
theorem formalLogOnePlusProductArgumentMixedPositions_card
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) :
    (formalLogOnePlusProductArgumentMixedPositions q l).card =
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 := by
  exact (Finset.sum_boole
    (fun i => formalLogOnePlusProductArgumentBasicFactorLabel (l i) = (2 : Fin 3))
    (Finset.range q)).symm

/--
Establishes the identity `(formalLogOnePlusProductArgumentLeftPositions q l).card =
formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0`.
-/
theorem formalLogOnePlusProductArgumentLeftPositions_card
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) :
    (formalLogOnePlusProductArgumentLeftPositions q l).card =
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 := by
  exact (Finset.sum_boole
    (fun i => formalLogOnePlusProductArgumentBasicFactorLabel (l i) = (0 : Fin 3))
    (Finset.range q)).symm

/--
Establishes the identity `(formalLogOnePlusProductArgumentRightPositions q l).card =
formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1`.
-/
theorem formalLogOnePlusProductArgumentRightPositions_card
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) :
    (formalLogOnePlusProductArgumentRightPositions q l).card =
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 := by
  exact (Finset.sum_boole
    (fun i => formalLogOnePlusProductArgumentBasicFactorLabel (l i) = (1 : Fin 3))
    (Finset.range q)).symm

/--
Establishes the identity `formalLogOnePlusProductArgumentMixedPositions q
(formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) = M`.
-/
theorem formalLogOnePlusProductArgumentMixedPositions_choiceFromMixedLeft
    {q : ℕ} {M L : Finset ℕ} (hM : M ⊆ Finset.range q) :
    formalLogOnePlusProductArgumentMixedPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) = M := by
  ext i
  constructor
  · intro hi
    rcases Finset.mem_filter.mp hi with ⟨hq, hlabel⟩
    by_cases hMi : i ∈ M
    · exact hMi
    rw [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
      ite_eq_right hMi] at hlabel
    by_cases hLi : i ∈ L
    · rw [ite_eq_left hLi, formalLogOnePlusProductArgumentBasicFactorLeft,
        formalLogOnePlusProductArgumentBasicFactorLabel_left] at hlabel
      exact False.elim ((by decide : (0 : Fin 3) ≠ 2) hlabel)
    · rw [ite_eq_right hLi, formalLogOnePlusProductArgumentBasicFactorRight,
        formalLogOnePlusProductArgumentBasicFactorLabel_right] at hlabel
      exact False.elim ((by decide : (1 : Fin 3) ≠ 2) hlabel)
  · intro hMi
    have hq : i ∈ Finset.range q := hM hMi
    refine Finset.mem_filter.mpr ⟨hq, ?_⟩
    rw [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq, ite_eq_left hMi]
    exact formalLogOnePlusProductArgumentBasicFactorLabel_mixed

/--
Establishes the identity `formalLogOnePlusProductArgumentLeftPositions q
(formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) = L`.
-/
theorem formalLogOnePlusProductArgumentLeftPositions_choiceFromMixedLeft
    {q : ℕ} {M L : Finset ℕ} (hL : L ⊆ Finset.range q \ M) :
    formalLogOnePlusProductArgumentLeftPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) = L := by
  ext i
  constructor
  · intro hi
    rcases Finset.mem_filter.mp hi with ⟨hq, hlabel⟩
    rw [formalLogOnePlusProductArgumentBasicFactorLabel_eq_zero,
      formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq] at hlabel
    by_cases hMi : i ∈ M
    · rw [ite_eq_left hMi] at hlabel
      exact False.elim (finsupp_fin_two_single_left_ne_mixed hlabel.symm)
    by_cases hLi : i ∈ L
    · exact hLi
    rw [ite_eq_right hMi, ite_eq_right hLi] at hlabel
    exact False.elim (finsupp_fin_two_single_left_ne_single_right hlabel.symm)
  · intro hLi
    have hq : i ∈ Finset.range q := (Finset.mem_sdiff.mp (hL hLi)).1
    have hMi : i ∉ M := (Finset.mem_sdiff.mp (hL hLi)).2
    refine Finset.mem_filter.mpr ⟨hq, ?_⟩
    rw [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
      ite_eq_right hMi, ite_eq_left hLi]
    exact formalLogOnePlusProductArgumentBasicFactorLabel_left

/--
Establishes the identity `formalLogOnePlusProductArgumentRightPositions q
(formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) = Finset.range q \ (M ∪ L)`.
-/
theorem formalLogOnePlusProductArgumentRightPositions_choiceFromMixedLeft
    {q : ℕ} {M L : Finset ℕ} (hL : L ⊆ Finset.range q \ M) :
    formalLogOnePlusProductArgumentRightPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) =
      Finset.range q \ (M ∪ L) := by
  ext i
  constructor
  · intro hi
    rw [Finset.mem_sdiff]
    rcases Finset.mem_filter.mp hi with ⟨hq, hlabel⟩
    rw [formalLogOnePlusProductArgumentBasicFactorLabel_eq_one,
      formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq] at hlabel
    refine ⟨hq, ?_⟩
    intro hML
    rcases Finset.mem_union.mp hML with hMi | hLi
    · rw [ite_eq_left hMi] at hlabel
      exact finsupp_fin_two_single_right_ne_mixed hlabel.symm
    · have hMi : i ∉ M := (Finset.mem_sdiff.mp (hL hLi)).2
      rw [ite_eq_right hMi, ite_eq_left hLi] at hlabel
      exact finsupp_fin_two_single_left_ne_single_right hlabel
  · intro hi
    rw [Finset.mem_sdiff] at hi
    rcases hi with ⟨hq, hnot⟩
    have hMi : i ∉ M := by
      intro h
      exact hnot (Finset.mem_union_left L h)
    have hLi : i ∉ L := by
      intro h
      exact hnot (Finset.mem_union_right M h)
    refine Finset.mem_filter.mpr ⟨hq, ?_⟩
    rw [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
      ite_eq_right hMi, ite_eq_right hLi]
    exact formalLogOnePlusProductArgumentBasicFactorLabel_right

/--
Establishes the identity `(formalLogOnePlusProductArgumentRightPositions q
(formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L)).card = q - a`.
-/
theorem formalLogOnePlusProductArgumentRightPositions_choiceFromMixedLeft_card
    {q a b : ℕ} {M L : Finset ℕ}
    (hMsub : M ⊆ Finset.range q) (hMcard : M.card = a + b - q)
    (hLsub : L ⊆ Finset.range q \ M) (hLcard : L.card = q - b)
    (hleft : a ≤ q) (hright : b ≤ q) (hsum : q ≤ a + b) :
    (formalLogOnePlusProductArgumentRightPositions q
      (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L)).card =
        q - a := by
  rw [formalLogOnePlusProductArgumentRightPositions_choiceFromMixedLeft hLsub]
  have hLrange : L ⊆ Finset.range q := fun i hi =>
    (Finset.mem_sdiff.mp (hLsub hi)).1
  have hdisj : Disjoint M L := by
    rw [Finset.disjoint_left]
    intro i hMi hLi
    exact (Finset.mem_sdiff.mp (hLsub hLi)).2 hMi
  have hunionSub : M ∪ L ⊆ Finset.range q := by
    intro i hi
    rcases Finset.mem_union.mp hi with hMi | hLi
    · exact hMsub hMi
    · exact hLrange hLi
  rw [Finset.card_sdiff_of_subset hunionSub, Finset.card_range]
  rw [Finset.card_union_of_disjoint hdisj, hMcard, hLcard]
  omega


end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
