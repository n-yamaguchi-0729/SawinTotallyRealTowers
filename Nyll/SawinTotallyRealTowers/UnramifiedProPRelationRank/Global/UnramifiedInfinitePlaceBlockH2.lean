/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.MultiplicativeInducedShapiro
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.LocalBlocks

/-!
# H² of an unramified infinite-place idele block

The stabilizer of an unramified infinite place has order one. Its higher
cohomology therefore vanishes, and the proved Shapiro and tensor-block
comparisons transfer this to the actual archimedean idele factor. No
cyclicity of the global Galois group is assumed.
-/

@[expose] public section

open CategoryTheory NumberField
open scoped NumberField TensorProduct

noncomputable section

namespace ClassFieldTower.Martinet.Shafarevich

open ClassFieldTower.Cohomology CyclicCohomology
open AlgebraicNumberTheory.Valuations HilbertRamification LocalClassFieldTheory

variable (K L : Type) [Field K] [NumberField K]
variable [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L] [IsGalois K L]
variable (v : InfinitePlace K)

local notation "w" => chosenInfinitePlaceAbove (L := L) v
local notation "u" => infinitePlaceAbsoluteValueExtension v w
  (chosenInfinitePlaceAbove_comap (L := L) v)

local instance : MulDistribMulAction Gal(L / K) (v.Completion ⊗[K] L)ˣ :=
  scalarTensorUnitsAction (K := K) (L := L) (A := v.Completion)

local instance : MulDistribMulAction (absoluteValueDecompositionGroup K (u).val)
    (LocalizedCompletion v.val u)ˣ :=
  decompositionGroupLocalUnitsAction v.val v.isNontrivial u

omit [NumberField K] [NumberField L] in
/-- The actual infinite tensor-unit factor has zero degree-two cohomology
when the chosen place above it is unramified. -/
theorem unramifiedInfinitePlaceBlockH2_subsingleton
    (hunram : (w).IsUnramified K) :
    Subsingleton (groupCohomology
      (Rep.ofMulDistribMulAction Gal(L / K) (v.Completion ⊗[K] L)ˣ) 2) := by
  have hcard : Nat.card (absoluteValueDecompositionGroup K (u).val) = 1 := by
    change Nat.card (absoluteValueDecompositionGroup K (w).val) = 1
    rw [absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer w,
      InfinitePlace.card_stabilizer, ite_eq_left hunram]
  let _ : Subsingleton (absoluteValueDecompositionGroup K (u).val) :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  let _ : Subsingleton (groupCohomology (Rep.ofMulDistribMulAction
      (absoluteValueDecompositionGroup K (u).val) (LocalizedCompletion v.val u)ˣ) 2) :=
    ModuleCat.isZero_iff_subsingleton.1
      (isZero_groupCohomology_succ_of_subsingleton
        (Rep.ofMulDistribMulAction (absoluteValueDecompositionGroup K (u).val)
          (LocalizedCompletion v.val u)ˣ) 1)
  let _ := multiplicativeInducedCohomology_subsingleton
    (absoluteValueDecompositionGroup K (u).val) (LocalizedCompletion v.val u)ˣ 2
  let e := infinitePlaceTensorUnitsEquivLocalPlaceBlock (K := K) (L := L)
    v v.isNontrivial u
  let i : Rep.ofMulDistribMulAction Gal(L / K) (v.Completion ⊗[K] L)ˣ ≅
      Rep.ofMulDistribMulAction Gal(L / K) (LocalPlaceBlock v.val v.isNontrivial u) :=
    Rep.mkIso (Representation.Equiv.mk e.toAdditive.toIntLinearEquiv (by
      intro g
      apply LinearMap.ext
      intro x
      exact congrArg Additive.ofMul (infinitePlaceTensorUnitsEquivLocalPlaceBlock_smul
        v v.isNontrivial u g x.toMul)))
  let hi : groupCohomology
      (Rep.ofMulDistribMulAction Gal(L / K) (v.Completion ⊗[K] L)ˣ) 2 ≅
      groupCohomology (Rep.ofMulDistribMulAction Gal(L / K)
        (LocalPlaceBlock v.val v.isNontrivial u)) 2 :=
    (groupCohomology.functor ℤ Gal(L / K) 2).mapIso i
  exact Function.Injective.subsingleton hi.toLinearEquiv.injective

end ClassFieldTower.Martinet.Shafarevich
