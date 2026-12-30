module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.MaximalKummerNorm
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.CyclotomicKummerDescent
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ConcreteReciprocityTransport
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.NormTopology
public import Nyll.ValuedFieldTheory.LocalField.GroupTheory.PowerIndex
public import Nyll.GaloisCohomology.Kummer.Concrete.LocalMaximalKummerExtension
public import Nyll.GaloisCohomology.Kummer.Concrete.MaximalKummerSubgroup
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.NormSubgroupSurjectivity

/-!
# Kummer criteria for openness in the norm topology

Let `H ≤ Kˣ` have finite index `n`, with `n` nonzero in `K`, and suppose
that `K` contains a primitive `n`-th root of unity.  Lagrange's theorem
gives `Kˣⁿ ≤ H`; the maximal Kummer extension constructed above has norm
group exactly `Kˣⁿ`.  Hence `H`, transported to the coefficient
group, is open for the norm topology.
-/

public section

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation

variable (K : Type) [Field K]

/-- Prime-to-characteristic Kummer existence in the norm topology, with
cyclotomic descent carried out inside the fixed separable
closure. -/
theorem finiteIndexSubgroup_isNormOpen_of_natCast_ne_zero
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (H : Subgroup Kˣ) [H.FiniteIndex]
    (hnK : (H.index : K) ≠ 0) :
    let A := galoisAmbientUnitsRep K (SeparableClosure K)
    let B := closedFixingSubgroup K (SeparableClosure K)
      (⊥ : IntermediateField K (SeparableClosure K))
    let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
    IsNormOpen A B
      ((H.toAddSubgroup.map e.toAddMonoidHom :
        AddSubgroup (ambientFixedAddSubgroup A B)) :
        Set (ambientFixedAddSubgroup A B)) := by
  let n : ℕ+ := ⟨H.index, Subgroup.index_pos⟩
  obtain ⟨F, hnorm⟩ := exists_finiteGalois_normSubgroup_le_powMonoidHom_range K n hnK
  let E : IntermediateField K (SeparableClosure K) := F
  let : FiniteDimensional K E := F.finiteDimensional
  let : IsGalois K E := F.isGalois
  exact finiteIndexSubgroup_isNormOpen_of_normSubgroup_le K E H
    (hnorm.trans (LocalFieldTheory.powMonoidHom_range_index_le Kˣ H))

/-- In characteristic zero every finite-index subgroup is norm-open. -/
theorem finiteIndexSubgroup_isNormOpen_of_charZero
    [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : Subgroup Kˣ) [H.FiniteIndex] :
    let A := galoisAmbientUnitsRep K (SeparableClosure K)
    let B := closedFixingSubgroup K (SeparableClosure K)
      (⊥ : IntermediateField K (SeparableClosure K))
    let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
    IsNormOpen A B
      ((H.toAddSubgroup.map e.toAddMonoidHom :
        AddSubgroup (ambientFixedAddSubgroup A B)) :
        Set (ambientFixedAddSubgroup A B)) := by
  exact finiteIndexSubgroup_isNormOpen_of_natCast_ne_zero K H
    (Nat.cast_ne_zero.mpr Subgroup.index_ne_zero)

/-- Prime-to-characteristic Kummer existence: a finite-index subgroup becomes
norm-open once the corresponding roots of unity are in the base field. -/
theorem finiteIndexSubgroup_isNormOpen_of_primitiveRoots
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (H : Subgroup Kˣ) [H.FiniteIndex]
    (hnK : (H.index : K) ≠ 0)
    (hmu : (primitiveRoots H.index K).Nonempty) :
    let A := galoisAmbientUnitsRep K (SeparableClosure K)
    let B := closedFixingSubgroup K (SeparableClosure K)
      (⊥ : IntermediateField K (SeparableClosure K))
    let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
    IsNormOpen A B
      ((H.toAddSubgroup.map e.toAddMonoidHom :
        AddSubgroup (ambientFixedAddSubgroup A B)) :
        Set (ambientFixedAddSubgroup A B)) := by
  let n : ℕ+ := ⟨H.index, Subgroup.index_pos⟩
  let Δ := KummerTheory.maximalKummerSubgroup K n
  let E := kummerRadicalExtension (K := K) (Omega := SeparableClosure K) n Δ.val
  let : IsGalois K E :=
    kummerRadicalExtension_isGalois (K := K) (Omega := SeparableClosure K) n Δ.val
  let : FiniteDimensional K E :=
    KummerTheory.maximalKummerRadicalExtension_finiteDimensional
      (K := K) (Omega := SeparableClosure K) n hnK hmu
  have hnorm : localNormSubgroup K E = (powMonoidHom H.index : Kˣ →* Kˣ).range :=
    maximalKummerNormSubgroup_eq_powMonoidHom_range
      (K := K) (Omega := SeparableClosure K) n hnK hmu
  exact finiteIndexSubgroup_isNormOpen_of_normSubgroup_le K E H
    (hnorm.le.trans (LocalFieldTheory.powMonoidHom_range_index_le Kˣ H))

end LocalClassFieldTheory

end
