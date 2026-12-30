/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Cyclic.Herbrand.Induced
public import Nyll.ProCGroups.InducedFunctions
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.AlgebraicLocalization

/-!
# Local blocks of the idele group

For a place `w` of a Galois extension above a base absolute value `v`, its
decomposition group acts on the local multiplicative group.  The product of
all conjugate local factors is therefore the induced module from that
decomposition group. This is the algebraic content of the induced local block.

The local field is expressed as the canonical algebraic localization.
For finite extensions this is the entire metric completion by
`absoluteValueExtension_finiteLocalization_eq_top`.
-/

@[expose] public section

open scoped TensorProduct

noncomputable section

namespace LocalClassFieldTheory

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

universe u v

variable {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [IsGalois K L]

/-- The decomposition group acts on the units of the chosen local field,
through the canonical global-to-local Galois equivalence. -/
@[reducible]
noncomputable def decompositionGroupLocalUnitsAction
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    MulDistribMulAction
      (absoluteValueDecompositionGroup K w.val)
      (LocalizedCompletion vK w)ˣ :=
  MulDistribMulAction.compHom
    (LocalizedCompletion vK w)ˣ
    (decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w).toMonoidHom

omit [FiniteDimensional K L] in
@[simp]
theorem decompositionGroup_smul_localUnit_coe
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : absoluteValueDecompositionGroup K w.val)
    (x : (LocalizedCompletion vK w)ˣ) :
    let _ : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.val) (LocalizedCompletion vK w)ˣ :=
      decompositionGroupLocalUnitsAction vK hvK w
    ((σ • x : (LocalizedCompletion vK w)ˣ) :
        LocalizedCompletion vK w) =
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK w σ (x : LocalizedCompletion vK w) := by
  intro hAction
  rfl

/-- The block of local multiplicative groups above `v`, after choosing
one extension `w`.  It is the induced module from the decomposition group
at `w`. -/
abbrev LocalPlaceBlock
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    Subgroup ((L ≃ₐ[K] L) → (LocalizedCompletion vK w)ˣ) :=
  let _ : MulDistribMulAction
      (absoluteValueDecompositionGroup K w.val) (LocalizedCompletion vK w)ˣ :=
    decompositionGroupLocalUnitsAction vK hvK w
  InducedModule (B := (LocalizedCompletion vK w)ˣ)
    (absoluteValueDecompositionGroup K w.val)

/-- In cyclic coordinates, the local block is a finite product
of conjugate copies of the chosen completion. -/
noncomputable def localPlaceBlockEquivProduct
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let _ : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.val) (LocalizedCompletion vK w)ˣ :=
      decompositionGroupLocalUnitsAction vK hvK w
    LocalPlaceBlock vK hvK w ≃*
      (Fin (absoluteValueDecompositionGroup K w.val).index →
        (LocalizedCompletion vK w)ˣ) :=
  by
    intro hAction
    exact inducedCoordinatesOfFiniteCyclic
      (absoluteValueDecompositionGroup K w.val) σ hgen

/-- Degree-zero cohomology for one local block. -/
noncomputable def localPlaceBlockHerbrandH0Equiv
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let _ : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.val) (LocalizedCompletion vK w)ˣ :=
      decompositionGroupLocalUnitsAction vK hvK w
    let _ : Fintype (absoluteValueDecompositionGroup K w.val) :=
      Fintype.ofFinite (absoluteValueDecompositionGroup K w.val)
    HerbrandH0 (L ≃ₐ[K] L)
        (LocalPlaceBlock vK hvK w) ≃*
      HerbrandH0 (absoluteValueDecompositionGroup K w.val)
        (LocalizedCompletion vK w)ˣ :=
  by
    intro hAction hFintype
    exact inducedHerbrandH0EquivOfFiniteCyclic
      (absoluteValueDecompositionGroup K w.val) σ hgen

/-- Degree-minus-one cohomology for one local block. -/
noncomputable def localPlaceBlockHerbrandHMinusOneEquiv
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let _ : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.val) (LocalizedCompletion vK w)ˣ :=
      decompositionGroupLocalUnitsAction vK hvK w
    let _ : Fintype (absoluteValueDecompositionGroup K w.val) :=
      Fintype.ofFinite (absoluteValueDecompositionGroup K w.val)
    HerbrandHMinusOne (L ≃ₐ[K] L)
        (LocalPlaceBlock vK hvK w) σ ≃*
      HerbrandHMinusOne
        (absoluteValueDecompositionGroup K w.val)
        (LocalizedCompletion vK w)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K w.val) σ hgen) :=
  by
    intro hAction hFintype
    exact inducedHerbrandHMinusOneEquivOfFiniteCyclic
      (absoluteValueDecompositionGroup K w.val) σ hgen

end LocalClassFieldTheory
