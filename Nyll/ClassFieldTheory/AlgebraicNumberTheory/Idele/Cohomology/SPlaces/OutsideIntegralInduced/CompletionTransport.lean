/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.CompletionIntegers

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.LocalizedValuation
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalBlocks.Tensor
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion

/-!
# Transporting integer rings across finite-place cosets

This file transports completion fields and their valuation rings from every
right coset of a decomposition group to the chosen algebraic localization.
-/



@[expose] public section

open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section CompletionTransport

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)

/-- A completion belonging to a right coset, transported first by
Galois conjugation and then into the chosen algebraic localization. -/
noncomputable def rightCosetCompletionRingEquivLocalized
    (q : InducedRightCosets (absoluteValueDecompositionGroup K w.val)) :
    let hK : Algebra K w.val.Completion :=
      AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let _ : SMul K w.val.Completion := hK.toSMul
    let _ : Algebra vK.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra vK w.val w.property
    (rightCosetExtensionEquiv vK hvK w q).val.Completion ≃+*
      LocalizedCompletion vK w := by
  intro hK hSMulK hCompletionAlgebra
  change
    (absoluteValueExtensionConjugate
      vK w (Quotient.out q)).val.Completion ≃+*
      LocalizedCompletion vK w
  exact
    (conjugateExtensionCompletionRingEquiv
      vK w (Quotient.out q)).trans
      (localizedCompletionEquivCompletion vK hvK w).symm.toRingEquiv

omit [NumberField K] [NumberField L] in
/-- The right-coset transport is an isometry for the inherited norms. -/
theorem rightCosetCompletionRingEquivLocalized_norm_eq
    (q : InducedRightCosets (absoluteValueDecompositionGroup K w.val))
    (x : (absoluteValueExtensionConjugate
      vK w (Quotient.out q)).val.Completion) :
    let hK : Algebra K w.val.Completion :=
      AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let _ : SMul K w.val.Completion := hK.toSMul
    let _ : Algebra vK.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra vK w.val w.property
    ‖rightCosetCompletionRingEquivLocalized vK hvK w q x‖ = ‖x‖ := by
  intro hK hSMulK hCompletionAlgebra
  let z :=
    conjugateExtensionCompletionRingEquiv
      vK w (Quotient.out q) x
  have hcoe :
      (((localizedCompletionEquivCompletion vK hvK w).symm z :
          LocalizedCompletion vK w) : w.val.Completion) = z := by
    have h :=
      localizedCompletionEquivCompletion_coe
        vK hvK w
          ((localizedCompletionEquivCompletion vK hvK w).symm z)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  change
    ‖(((localizedCompletionEquivCompletion vK hvK w).symm z :
        LocalizedCompletion vK w) : w.val.Completion)‖ = ‖x‖
  rw [hcoe]
  exact
    conjugateExtensionCompletionRingEquiv_norm_eq
      vK w (Quotient.out q) x

/-- The same transport restricted to the two valuation integer rings. -/
noncomputable def rightCosetCompletionIntegersRingEquivLocalized
    (hvKna : IsNonarchimedean (vK : K → ℝ))
    (q : InducedRightCosets (absoluteValueDecompositionGroup K w.val)) :
    let hK : Algebra K w.val.Completion :=
      AbsoluteValue.extensionCompletionAlgebra (K := K) w.val
    let _ : SMul K w.val.Completion := hK.toSMul
    let _ : Algebra vK.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra vK w.val w.property
    let _ : Valued (LocalizedCompletion vK w) ℝ≥0 :=
      localizedCompletionFinitePlaceValued vK w hvKna
    let _ : ValuativeRel (LocalizedCompletion vK w) :=
      localizedCompletionFinitePlaceValuativeRel vK w hvKna
    (absoluteValueCompletionIntegers
      (absoluteValueExtensionConjugate
        vK w (Quotient.out q)).val
      (absoluteValueExtension_isNonarchimedean
        vK hvKna
        (absoluteValueExtensionConjugate
          vK w (Quotient.out q)))) ≃+*
      𝒪[LocalizedCompletion vK w] := by
  intro hK hSMulK hCompletionAlgebra hLocalValued hLocalRel
  let e :
      (absoluteValueExtensionConjugate
        vK w (Quotient.out q)).val.Completion ≃+*
        LocalizedCompletion vK w :=
    rightCosetCompletionRingEquivLocalized vK hvK w q
  refine e.restrict _ _ ?_
  intro x
  have hmem : e x ∈ 𝒪[LocalizedCompletion vK w] ↔ ‖e x‖ ≤ 1 :=
    localizedCompletion_mem_integers_iff_norm_le_one vK w hvKna (e x)
  rw [mem_absoluteValueCompletionIntegers_iff, hmem]
  have hnorm : ‖e x‖ = ‖x‖ :=
    rightCosetCompletionRingEquivLocalized_norm_eq vK hvK w q x
  rw [hnorm]

end CompletionTransport
