/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.HigherUnitFixedFieldMembership
public import Nyll.ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedFrobeniusFixedFieldAlgebra

/-!
# LubinTate the explicit norm-subgroup computation: the standard level embedded in the
higher-unit fixed field

For a coefficient unit in `U^(n+1)`, the standard completed-level embedding
lands in the completed theta-intertwining theorem fixed field.  This leaf packages its canonical
codomain restriction for the finite-dimensional comparison.
-/



@[expose] public section

universe u v

noncomputable section


open scoped LaurentSeries PowerSeries

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

attribute [local instance]
  equalCharacteristicCompletedLevelBaseAlgebra
  equalCharacteristicLubinTateLevelFieldAlgebra
  equalCharacteristicLubinTateLevelFieldSMul
  equalCharacteristicLubinTateLevelFieldModule
  equalCharacteristicCompletedFrobeniusFixedFieldAlgebra
  equalCharacteristicCompletedFrobeniusFixedFieldSMul
  equalCharacteristicCompletedFrobeniusFixedFieldModule

/-- The canonical standard-level embedding into the fixed field attached to
a higher unit, regarded as a ring homomorphism.  This lightweight helper
keeps the codomain restriction independent of algebra-instance search. -/
noncomputable def
    equalCharacteristicLubinTateLevelFieldToFixedFieldOfHigherUnitRingHom
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (ha : a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n) :
    equalCharacteristicLubinTateLevelField F n →+*
      equalCharacteristicCompletedFrobeniusFixedField F a n :=
  (equalCharacteristicLubinTateLevelFieldToCompletedRingHom F n).codRestrict
    (equalCharacteristicCompletedFrobeniusFixedFieldSubring F a n)
    (equalCharacteristicLubinTateLevelFieldToCompleted_mem_fixedField_of_mem_higherUnit
      F a n ha)

/-- The canonical standard-level algebra embedding into the fixed field
attached to a higher unit. -/
noncomputable def equalCharacteristicLubinTateLevelFieldToFixedFieldOfHigherUnit
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (ha : a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n) :
    @AlgHom
      F.residueField⸨X⸩
      ↥(equalCharacteristicLubinTateLevelField F n)
      ↥(equalCharacteristicCompletedFrobeniusFixedField F a n)
      inferInstance
      inferInstance
      inferInstance
      (equalCharacteristicLubinTateLevelFieldAlgebra F n)
      (equalCharacteristicCompletedFrobeniusFixedFieldAlgebra F a n) :=
  { toRingHom := equalCharacteristicLubinTateLevelFieldToFixedFieldOfHigherUnitRingHom
      F a n ha
    commutes' := fun b => Subtype.ext
      (equalCharacteristicLubinTateLevelFieldToCompletedRingHom_algebraMap F n b) }

end EqualCharacteristic
end LubinTate
