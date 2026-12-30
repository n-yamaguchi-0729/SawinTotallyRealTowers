/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Algebraic.Integral
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.EqValuationSubringAtPrime
import StacksFrontier.RingTheory.IntegralClosure.DedekindDomain
import StacksFrontier.RingTheory.Valuation.Extension.HenselianIntegralClosure

/-! # Integral closures of Henselian valuation rings -/

@[expose] public section

namespace ValuationTheory.Henselian

/-- For every algebraic extension of a Henselian valued field, an element
or its inverse lies in the actual integral closure of the valuation ring. -/
theorem integralClosure_mem_or_inv_of_henselianRing
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (V : ValuationSubring K) [HenselianRing V (IsLocalRing.maximalIdeal V)]
    (z : L) :
    z ∈ (integralClosure V L).toSubring ∨
      z⁻¹ ∈ (integralClosure V L).toSubring := by
  let : HenselianLocalRing V :=
    { toIsLocalRing := ValuationSubring.isLocalRing V
      is_henselian := fun f hf a ha hunit ↦
        HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal V) f hf a ha
          (hunit.map (Ideal.Quotient.mk _)) }
  let : Algebra.IsAlgebraic V K := IsLocalization.isAlgebraic K (nonZeroDivisors V)
  let : Algebra.IsAlgebraic V L := Algebra.IsAlgebraic.trans V K L
  have : FaithfulSMul V L := (faithfulSMul_iff_algebraMap_injective V L).mpr (by
    rw [IsScalarTower.algebraMap_eq V K L]
    exact (algebraMap K L).injective.comp V.subtype_injective)
  exact ValuationRing.mem_or_inv_mem_integralClosure_of_henselian V L z

end ValuationTheory.Henselian

/-- A nonconstant monic polynomial over a valuation subring of an algebraically closed field
has a root in the valuation subring. -/
theorem ValuationSubring.exists_root_mem_of_monic {K : Type*} [Field K] [IsAlgClosed K]
    (A : ValuationSubring K) (f : Polynomial A) (hf : f.Monic) (hd : f.natDegree ≠ 0) :
    ∃ x : A, Polynomial.aeval (x : K) f = 0 := by
  have hdeg : (f.map (algebraMap A K)).degree ≠ 0 := by
    rw [hf.degree_map]
    intro h
    exact hd (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (f.map (algebraMap A K)) hdeg
  have hx' : Polynomial.aeval x f = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  obtain ⟨y, hy⟩ :=
    IsIntegrallyClosed.algebraMap_eq_of_integral (⟨f, hf, hx'⟩ : IsIntegral A x)
  rw [← hy] at hx'
  exact ⟨y, hx'⟩

/-- Every element in a proper extension valuation subring is integral over a Henselian
Noetherian base of dimension at most one. -/
theorem ValuationSubring.isIntegral_of_mem_of_henselian_noetherian
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [HenselianLocalRing A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    {L : Type*} [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [FiniteDimensional K L]
    (O : ValuationSubring L) (hA : ∀ a : A, algebraMap A L a ∈ O) (hO : O ≠ ⊤)
    (x : L) (hx : x ∈ O) : IsIntegral A x := by
  let B := integralClosure A L
  let : Ring.DimensionLEOne A := ⟨fun {_} h0 hp ↦ hp.isMaximal_of_ne_bot h0⟩
  let : IsDedekindDomain B :=
    (IsIntegralClosure.isDedekindDomain_and_comap_surjective_and_quasiFinite A K L B).1
  let : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  have : IsLocalRing B :=
    Stacks.DiscreteValuationRing.Ramification.isLocalRing_of_isIntegral_of_henselianLocalRing A B
  have hBO (b : B) : algebraMap B L b ∈ O :=
    (ValuationSubring.DVR.integralClosureHom O hA b).property
  obtain ⟨P, hP, _⟩ := O.exists_eq_valuationSubringAtPrime_of_forall_algebraMap_mem hBO hO
  rw [hP] at hx
  obtain ⟨b, s, hs, h⟩ := (P.mem_valuationSubringAtPrime_iff x).mp hx
  -- In a local Dedekind domain, localization at any nonzero prime
  -- introduces only denominators that were already units.
  rw [IsLocalRing.eq_maximalIdeal P.isMaximal] at hs
  obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hs
  have he : x = algebraMap B L (b * (↑(u⁻¹) : B)) := by
    rw [map_mul, ← h, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  rw [he]
  exact (b * (↑(u⁻¹) : B) : B).property

/-- Over a henselian DVR, the valuation ring in a finite separable extension equals the
integral closure. That closure is again a DVR and is finite over the base. -/
theorem
  ValuationSubring.toSubring_eq_integralClosure_and_finite_and_isDiscreteValuationRing_of_henselian
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (O : ValuationSubring K) [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [Algebra O F] [IsScalarTower O K F]
    (O' : ValuationSubring F) (hO' : ∀ x : K, algebraMap K F x ∈ O' ↔ x ∈ O) :
    O'.toSubring = (integralClosure O F).toSubring ∧ Module.Finite O (integralClosure O F) ∧
      IsDiscreteValuationRing (integralClosure O F) := by
  have inside (a : O) : algebraMap O F a ∈ O' := by
    rw [IsScalarTower.algebraMap_apply O K F]
    exact (hO' _).mpr a.property
  have proper : O' ≠ ⊤ := by
    intro h
    apply IsDiscreteValuationRing.not_isField O
    apply (IsFractionRing.surjective_iff_isField (R := O) (K := K)).mp
    intro x
    exact ⟨⟨x, (hO' x).mp (by rw [h]; exact ValuationSubring.mem_top _)⟩, rfl⟩
  refine ⟨?_, Stacks.DiscreteValuationRing.Ramification.module_finite_integralClosure O K F,
    Stacks.DiscreteValuationRing.Ramification.isDiscreteValuationRing_integralClosure O K F⟩
  exact le_antisymm
    (fun x hx ↦ O'.isIntegral_of_mem_of_henselian_noetherian (K := K) inside proper x hx)
    (fun x hx ↦ (ValuationSubring.DVR.integralClosureHom O' inside ⟨x, hx⟩).property)
