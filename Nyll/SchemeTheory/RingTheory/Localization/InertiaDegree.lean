/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! # Ramification and inertia at the localization of a Dedekind domain -/

@[expose] public section

open IsLocalRing

namespace IsLocalization.AtPrime

/-- Every residue class at a maximal ideal of a localization comes from the original ring. -/
theorem residue_comp_algebraMap_surjective {R : Type*} [CommRing R]
    (p : Ideal R) [p.IsMaximal] (T : Type*) [CommRing T] [Algebra R T]
    [IsLocalization.AtPrime T p] [IsLocalRing T] :
    Function.Surjective ((residue T).comp (algebraMap R T)) := by
  intro z
  obtain ⟨q, hq⟩ := (equivQuotMaximalIdeal p T).surjective z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨r, (equivQuotMaximalIdeal_apply_mk p T r).symm.trans hq⟩

/-- Localization at the given maximal ideal preserves its actual residue field,
so the maximal ideal of the localization has inertia degree one. -/
theorem inertiaDeg_maximalIdeal_eq_one {R : Type*} [CommRing R]
    (p : Ideal R) [p.IsMaximal] (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ]
    [IsLocalization.AtPrime Rₚ p] [IsLocalRing Rₚ] :
    (maximalIdeal Rₚ).inertiaDeg R = 1 := by
  have : (maximalIdeal Rₚ).LiesOver p :=
    ⟨(IsLocalization.AtPrime.under_maximalIdeal Rₚ p).symm⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal p (maximalIdeal Rₚ)]
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  refine Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    ⟨(algebraMap (R ⧸ p) (Rₚ ⧸ maximalIdeal Rₚ)).injective, fun z ↦ ?_⟩
  obtain ⟨r, hr⟩ := residue_comp_algebraMap_surjective p Rₚ z
  exact ⟨Ideal.Quotient.mk p r, hr⟩

/-- The order of a nonzero ideal along a proper ideal, expressed using divisibility. -/
theorem _root_.Ideal.sSup_pow_eq_multiplicity {S : Type*} [CommRing S] [IsDedekindDomain S]
    {I q : Ideal S} (hq : q ≠ ⊤) (hI : I ≠ ⊥) :
    sSup {n : ℕ | I ≤ q ^ n} = multiplicity q I := by
  refine IsGreatest.csSup_eq ⟨Ideal.dvd_iff_le.mp (pow_multiplicity_dvd _ _), fun n hn ↦ ?_⟩
  exact (Ideal.finiteMultiplicity hq hI).pow_dvd_iff_le_multiplicity.mp (Ideal.dvd_iff_le.mpr hn)

/-- The maximal ideal at a prime has ramification index one over the original ring. -/
theorem ramificationIdx_maximalIdeal_eq_one {S T : Type*} [CommRing S] [CommRing T]
    [IsLocalRing T] [IsDedekindDomain T] [Algebra S T]
    (q : Ideal S) [q.IsPrime] [IsLocalization.AtPrime T q] (hmax : maximalIdeal T ≠ ⊥) :
    (maximalIdeal T).ramificationIdx S = 1 := by
  have : (maximalIdeal T).LiesOver q := ⟨(under_maximalIdeal T q).symm⟩
  have hmap := map_eq_maximalIdeal q T
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity q _ (hmap.trans_ne hmax), hmap]
  exact multiplicity_self (Ideal.finiteMultiplicity (maximalIdeal.isMaximal T).ne_top hmax)

/-- Localizing a prime preserves its ramification index over the base. -/
theorem ramificationIdx_maximalIdeal (R : Type*) [CommRing R]
    {S T : Type*} [CommRing S] [CommRing T] [IsLocalRing T] [IsDedekindDomain T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (q : Ideal S) [q.IsPrime] [IsLocalization.AtPrime T q] (hmax : maximalIdeal T ≠ ⊥) :
    (maximalIdeal T).ramificationIdx R = q.ramificationIdx R := by
  have : (maximalIdeal T).LiesOver q := ⟨(under_maximalIdeal T q).symm⟩
  let : Module.Flat S T := IsLocalization.flat T q.primeCompl
  rw [Ideal.ramificationIdx_tower (R := R) q, ramificationIdx_maximalIdeal_eq_one q hmax, mul_one]

/-- The product of ramification index and inertia degree is unchanged by localization. -/
theorem ramificationIdx_mul_inertiaDeg_maximalIdeal (R : Type*) [CommRing R]
    {S T : Type*} [CommRing S] [CommRing T] [IsLocalRing T] [IsDedekindDomain T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (q : Ideal S) [q.IsMaximal] [IsLocalization.AtPrime T q] (hmax : maximalIdeal T ≠ ⊥) :
    (maximalIdeal T).ramificationIdx R * (maximalIdeal T).inertiaDeg R =
      q.ramificationIdx R * q.inertiaDeg R := by
  have : (maximalIdeal T).LiesOver q := ⟨(under_maximalIdeal T q).symm⟩
  rw [ramificationIdx_maximalIdeal R q hmax, Ideal.inertiaDeg_tower (R := R) q,
    inertiaDeg_maximalIdeal_eq_one q T, mul_one]
/-- Passing from a maximal ideal of a Dedekind domain to the maximal ideal of its
localization preserves the product of the ramification index and inertia degree. -/
theorem ramificationIdx'_mul_inertiaDeg_maximalIdeal
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [IsLocalRing T]
    [IsDedekindDomain S] [IsDedekindDomain T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (p : Ideal R) (q : Ideal S) [q.IsMaximal] [IsLocalization.AtPrime T q]
    (hbase : p.map (algebraMap R T) ≠ ⊥) (hmax : maximalIdeal T ≠ ⊥) :
    sSup {n : ℕ | p.map (algebraMap R T) ≤ maximalIdeal T ^ n} * (maximalIdeal T).inertiaDeg R =
      sSup {n : ℕ | p.map (algebraMap R S) ≤ q ^ n} * q.inertiaDeg R := by
  have : (maximalIdeal T).LiesOver q := ⟨(under_maximalIdeal T q).symm⟩
  have hp : p.map (algebraMap R S) ≠ ⊥ := by
    intro h
    apply hbase
    rw [IsScalarTower.algebraMap_eq R S T, ← Ideal.map_map, h, Ideal.map_bot]
  rw [Ideal.sSup_pow_eq_multiplicity (maximalIdeal.isMaximal T).ne_top hbase,
    Ideal.sSup_pow_eq_multiplicity (Ideal.IsMaximal.ne_top (inferInstance : q.IsMaximal)) hp,
    IsScalarTower.algebraMap_eq R S T, ← Ideal.map_map,
    Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul q _ hmax,
    ramificationIdx_maximalIdeal_eq_one q hmax, Ideal.inertiaDeg_tower (R := R) q,
    inertiaDeg_maximalIdeal_eq_one q T, one_mul, mul_one]

end IsLocalization.AtPrime
