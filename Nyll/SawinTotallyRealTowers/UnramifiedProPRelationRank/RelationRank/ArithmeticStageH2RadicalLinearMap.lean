/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Instances.ZMod
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.RelationRank.ArithmeticStageH2AdditionDifference
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FiniteSupportDecompositionRadicalPairing
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FinitePlaceUnramifiedRadicalPairing
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.AbsoluteCharacterRadicalReciprocity
public import Mathlib.Algebra.Field.ZMod
public import Nyll.ProCGroups.ProP.ContinuousH1

/-!
# Linearity of the actual arithmetic-stage radical obstruction

The local additivity defect agrees on inertia with one actual global
character. Global reciprocity annihilates that character on the ideal
radical, while unramified local changes do not affect the pairing. Thus
the chosen lifts give an additive obstruction. Additivity over the prime
field supplies scalar compatibility without any additional choices.
-/

@[expose] public section

open NumberField IsDedekindDomain
open scoped NumberField Topology BigOperators
noncomputable section
namespace ClassFieldTower.Martinet.Shafarevich

open ClassFieldTower.Cohomology ClassFieldTower.ProP ClassFieldTower.Martinet ProCGroups

variable (F : Type) [Field F] [NumberField F]
variable (n : ℕ+) [Fact (n : ℕ).Prime] (hpOdd : Odd (n : ℕ))
variable (U : OpenNormalSubgroup (MaxEverywhereUnramifiedProPGaloisGroup F (n : ℕ)))

attribute [local instance] ZMod.addCommGroup

local notation "StageQuotient" => MaxEverywhereUnramifiedProPGaloisGroup F (n : ℕ) ⧸
  (U : Subgroup (MaxEverywhereUnramifiedProPGaloisGroup F (n : ℕ)))
local notation "StageH2" => continuousCohomologyZModPLifted (n : ℕ) StageQuotient 2

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

/-- The actual chosen-lift radical obstruction is additive. -/
theorem arithmeticStageH2RadicalFunctional_add (x y : StageH2) :
    arithmeticStageH2RadicalFunctional F n hpOdd U (x + y) =
      arithmeticStageH2RadicalFunctional F n hpOdd U x +
        arithmeticStageH2RadicalFunctional F n hpOdd U y := by
  let S := arithmeticStageH2UniformRamifiedPlaces F n hpOdd U
  let c : StageH2 → ∀ v : ↥S, ContinuousH1ZMod (p := (n : ℕ))
      (G := finitePlaceAbsoluteDecompositionGroup F v.val) :=
    fun z v => h1OfCharacter (arithmeticStageH2GlobalLocalDifferenceCharacter F n hpOdd U z v.val)
  let psi := arithmeticStageH2AdditionDifference F n hpOdd U x y
  let d : ∀ v : ↥S, ContinuousH1ZMod (p := (n : ℕ))
      (G := finitePlaceAbsoluteDecompositionGroup F v.val) :=
    fun v => h1OfCharacter (psi.comp (finitePlaceAbsoluteDecompositionInclusion F v.val))
  let P := finiteSupportDecompositionRadicalPairing F (n : ℕ) S
  have hg : P d = 0 :=
    absoluteCharacter_finiteSupport_radical_annihilator F n psi hpOdd S
      (arithmeticStageH2AdditionDifference_inertia_of_not_mem F n hpOdd U x y)
  have heq : P (c (x + y) - (c x + c y)) = P d := by
    ext a
    rw [finiteSupportDecompositionRadicalPairing_apply,
      finiteSupportDecompositionRadicalPairing_apply]
    apply Finset.sum_congr rfl
    intro v _
    apply finitePlaceDecompositionReciprocityPairing_idealRadical_eq_of_inertiaRestriction_eq
      F n v.val
    ext sigma
    exact arithmeticStageH2AdditionDifference_inertia F n hpOdd U x y v.val sigma.toMul
  have h := heq.trans hg
  rw [map_sub, map_add, sub_eq_zero] at h
  exact h

/-- The zero class has zero radical obstruction. -/
theorem arithmeticStageH2RadicalFunctional_zero :
    arithmeticStageH2RadicalFunctional F n hpOdd U 0 = 0 := by
  have h := arithmeticStageH2RadicalFunctional_add F n hpOdd U 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- The source-produced linear map from finite-stage H² to the ideal-radical dual. -/
def arithmeticStageH2RadicalLinearMap :
    StageH2 →ₗ[ZMod (n : ℕ)] Module.Dual (ZMod (n : ℕ)) (idealPowerRadicalModP F (n : ℕ)) :=
  AddMonoidHom.toZModLinearMap (n : ℕ)
    { toFun := arithmeticStageH2RadicalFunctional F n hpOdd U
      map_zero' := arithmeticStageH2RadicalFunctional_zero F n hpOdd U
      map_add' := arithmeticStageH2RadicalFunctional_add F n hpOdd U }

@[simp]
theorem arithmeticStageH2RadicalLinearMap_apply (x : StageH2) :
    arithmeticStageH2RadicalLinearMap F n hpOdd U x =
      arithmeticStageH2RadicalFunctional F n hpOdd U x := rfl

end ClassFieldTower.Martinet.Shafarevich
