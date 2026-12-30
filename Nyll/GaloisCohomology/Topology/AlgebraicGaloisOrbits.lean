/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.LocallyConstant.Basic
import StacksCore.FieldTheory.KrullTopology

/-!
# Locally constant orbit maps in algebraic Galois groups

The fibers of evaluation at an algebraic element are open by Stacks Tag 0BMJ.
The resulting orbit maps on the field and its units are locally constant.
-/

@[expose] public section

namespace GaloisCohomology
universe u v
variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]
  [Algebra.IsIntegral K Ω]

/-- Evaluation at an algebraic element is locally constant. -/
theorem isLocallyConstant_galois_apply (x : Ω) :
    IsLocallyConstant (fun σ : Gal(Ω/K) => σ x) :=
  IsLocallyConstant.iff_isOpen_fiber.mpr fun y => _root_.isOpen_krullTopology_apply_eq' K x y

/-- The Galois orbit of an algebraic unit is locally constant. -/
theorem isLocallyConstant_galois_units (x : Ωˣ) :
    IsLocallyConstant (fun σ : Gal(Ω/K) => σ • x) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro σ
  obtain ⟨U, hU, hσ, hconst⟩ := (isLocallyConstant_galois_apply (K := K) (x : Ω)).exists_open σ
  refine ⟨U, hU, hσ, ?_⟩
  intro τ hτ
  apply Units.ext
  exact hconst τ hτ

end GaloisCohomology
