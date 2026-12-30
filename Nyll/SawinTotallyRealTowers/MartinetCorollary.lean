module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Galois.UnboundedDegree
public import Nyll.SawinTotallyRealTowers.MaximalRealProPOutside
public import Nyll.SawinTotallyRealTowers.RealProPFrobeniusFixedFieldSplitting
public import Nyll.SawinTotallyRealTowers.SawinDiscriminantBound

/-!
# Martinet's discriminant bound inside a single Galois tower

The ramification estimate applies to every finite Galois layer of the
chosen field. The degree requirement can therefore be imposed separately.
-/

@[expose] public section

namespace ClassFieldTower.Sawin

/-- One totally real Galois extension contains finite Galois layers of
unbounded degree. Every finite Galois layer in it is totally real and
satisfies the exponential discriminant estimate with base 255255. -/
theorem exists_totallyReal_tower_discr_natAbs_le :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      IsGalois ℚ L ∧ NumberField.IsTotallyReal L ∧
      (∀ n : ℕ, ∃ E : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
        E.toIntermediateField ≤ L ∧ n ≤ Module.finrank ℚ E) ∧
      ∀ E : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
        E.toIntermediateField ≤ L →
        let _ : NumberField E := NumberField.of_module_finite ℚ E
        NumberField.IsTotallyReal E ∧
          (NumberField.discr E).natAbs ≤ 255255 ^ Module.finrank ℚ E := by
  obtain ⟨_, L, hGal, hReal, hAut, hTower, _⟩ :=
    exists_sawinInfinite_totallyReal_split_field
  refine ⟨L, hGal, hReal, ?_, ?_⟩
  · exact @AlgebraicNumberTheory.exists_finiteGaloisIntermediateField_le_finrank_ge_of_infinite_aut
      ℚ (AlgebraicClosure ℚ) _ _ _ L hGal hAut
  · intro E hE
    let _ : NumberField E := NumberField.of_module_finite ℚ E
    let _ : IsGalois ℚ E := E.isGalois
    obtain ⟨hGroup, hFinite, hInfinite⟩ :=
      (isAdmissibleFiniteLayer_iff_le_maximalRealProPOutside 2 sawinRationalPrimeSupport E).mpr
        (hE.trans hTower)
    exact ⟨(isUnramifiedAtInfinitePlaces_rat_iff_isTotallyReal E).mp hInfinite,
      discr_natAbs_le_of_sawin_ramification E hGroup hFinite⟩

end ClassFieldTower.Sawin
