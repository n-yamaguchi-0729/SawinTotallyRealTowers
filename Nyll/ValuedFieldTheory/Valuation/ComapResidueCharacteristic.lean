/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ResidueField
import Mathlib.Algebra.Ring.CharZero
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-!
# Residue characteristic under pullback of a valuation subring

A field embedding preserves the nonunit condition for the pulled-back
valuation subring. The induced map on residue fields transfers characteristic zero.
No algebraicity, Henselianity, or rank assumption is used.
-/

@[expose] public section

namespace ValuationSubring

universe u v

variable {K : Type u} {L : Type v} [Field K] [Field L]

/-- The actual field embedding preserves and reflects nonunits of a
pulled-back valuation subring. -/
theorem mem_nonunits_comap_iff (A : ValuationSubring L) (f : K →+* L) (x : K) :
    x ∈ (A.comap f).nonunits ↔ f x ∈ A.nonunits := by
  rw [mem_nonunits_iff, mem_nonunits_iff]
  exact (A.valuation_comap_isEquiv f).lt_one_iff_lt_one.symm

/-- Residue characteristic zero descends along any field embedding by
pulling back the specified valuation subring. -/
theorem charZero_residueField_comap (A : ValuationSubring L) (f : K →+* L)
    [CharZero (IsLocalRing.ResidueField A)] :
    CharZero (IsLocalRing.ResidueField (A.comap f)) :=
  (IsLocalRing.ResidueField.map (A.comapHom f)).charZero

end ValuationSubring
