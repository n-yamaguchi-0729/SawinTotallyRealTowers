/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.EqValuationSubringAtPrime

/-! # Centers of valuation rings over a discrete valuation ring -/

@[expose] public section

namespace ValuationSubring.DVR

open IsDedekindDomain IsLocalRing

variable {C F : Type*} [CommRing C] [Field F] [Algebra C F]

/-- A valuation ring contains the local base ring and contracts its maximal ideal correctly. -/
structure Over (C : Type*) [CommRing C] [IsLocalRing C] {F : Type*} [Field F]
    [Algebra C F] (B : ValuationSubring F) : Prop where
  /-- The base-ring map takes values in the valuation ring. -/
  mem : ∀ c : C, algebraMap C F c ∈ B
  /-- The nonunits pull back to the base maximal ideal. -/
  nonunit_iff : ∀ c : C, algebraMap C F c ∈ B.nonunits ↔ c ∈ maximalIdeal C

/-- Pulling back along a field embedding compatible with the base preserves domination. -/
theorem Over.comap [IsLocalRing C] {L : Type*} [Field L] [Algebra C L]
    {B : ValuationSubring F} (h : Over C B) (φ : L →+* F)
    (hφ : ∀ c : C, φ (algebraMap C L c) = algebraMap C F c) : Over C (B.comap φ) := by
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [ValuationSubring.mem_comap, hφ]
    exact h.mem c
  · rw [B.mem_nonunits_comap_iff, hφ]
    exact h.nonunit_iff c

/-- Dominating a base valuation ring is equivalent to restricting to it. -/
theorem over_iff_comap_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring K) (B : ValuationSubring L) :
    Over ↥A B ↔ B.comap (algebraMap K L) = A := by
  constructor
  · intro h
    refine le_antisymm (nonunits_le_nonunits.mp ?_) ?_
    · intro x hx
      let a : A := ⟨x, A.nonunits_subset hx⟩
      exact (B.mem_nonunits_comap_iff (algebraMap K L) x).2
        ((h.nonunit_iff a).2 (A.coe_mem_nonunits_iff.mp hx))
    · intro x hx
      exact h.mem ⟨x, hx⟩
  · intro h
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · change (a : K) ∈ B.comap (algebraMap K L)
      rw [h]
      exact a.property
    · change algebraMap K L (a : K) ∈ B.nonunits ↔ a ∈ maximalIdeal A
      rw [← B.mem_nonunits_comap_iff, h, A.coe_mem_nonunits_iff]

/-- The algebra obtained by restricting the codomain of the base-ring map. -/
abbrev overAlgebra (B : ValuationSubring F) (h : ∀ c : C, algebraMap C F c ∈ B) : Algebra C B :=
  ((algebraMap C F).codRestrict B h).toAlgebra

/-- Containment and preservation of nonunits suffice for domination of a local ring. -/
theorem Over.of_nonunits [IsLocalRing C] (B : ValuationSubring F)
    (h : ∀ c : C, algebraMap C F c ∈ B)
    (hn : ∀ c ∈ maximalIdeal C, algebraMap C F c ∈ B.nonunits) : Over C B := by
  let : Algebra C B := overAlgebra B h
  refine ⟨h, fun c ↦ ⟨?_, hn c⟩⟩
  intro hc
  apply (IsLocalRing.mem_maximalIdeal c).2
  intro hu
  have hmax : algebraMap C B c ∈ maximalIdeal B := B.coe_mem_nonunits_iff.mp hc
  exact (IsLocalRing.mem_maximalIdeal _).1 hmax (hu.map (algebraMap C B))

/-- The natural map from the normalization of the base into the valuation ring. -/
noncomputable def integralClosureHom (B : ValuationSubring F)
    (h : ∀ c : C, algebraMap C F c ∈ B) : integralClosure C F →+* B := by
  refine (algebraMap (integralClosure C F) F).codRestrict B fun s ↦ ?_
  let : Algebra C B := overAlgebra B h
  let : IsScalarTower C B F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact LocalSubring.mem_of_isMax_of_isIntegral B.isMax_toLocalSubring (s.property.tower_top
    (A := B))

/-- The center on the integral closure of the base. -/
noncomputable def center (B : ValuationSubring F) (h : ∀ c : C, algebraMap C F c ∈ B) :
    Ideal (integralClosure C F) :=
  Ideal.comap (integralClosureHom B h) (maximalIdeal B)

theorem mem_center_iff (B : ValuationSubring F) (h : ∀ c : C, algebraMap C F c ∈ B)
    (s : integralClosure C F) : s ∈ center B h ↔ (s : F) ∈ B.nonunits := by
  change integralClosureHom B h s ∈ maximalIdeal B ↔ _
  exact (B.coe_mem_nonunits_iff (a := integralClosureHom B h s)).symm

theorem center_isPrime (B : ValuationSubring F) (h : ∀ c : C, algebraMap C F c ∈ B) :
    (center B h).IsPrime := by
  rw [center, ← ker_residue, RingHom.comap_ker]
  exact RingHom.ker_isPrime _

theorem center_liesOver [IsLocalRing C] (B : ValuationSubring F) (h : Over C B) :
    (center B h.mem).LiesOver (maximalIdeal C) := by
  constructor
  ext c
  exact (h.nonunit_iff c).symm.trans
    (mem_center_iff B h.mem (algebraMap C (integralClosure C F) c)).symm

/-- A proper valuation ring over the base is the localization at its center. -/
theorem valuationSubringAtPrime_eq_of_center
    [IsFractionRing (integralClosure C F) F] [IsDedekindDomain (integralClosure C F)]
    (B : ValuationSubring F) (h : ∀ c : C, algebraMap C F c ∈ B) (hB : B ≠ ⊤)
    (v : HeightOneSpectrum (integralClosure C F)) (hv : v.asIdeal = center B h) :
    v.valuationSubringAtPrime F = B := by
  obtain ⟨w, hW, hw⟩ := B.exists_eq_valuationSubringAtPrime_of_forall_algebraMap_mem
    (R := ↥(integralClosure C F)) (fun s ↦ (integralClosureHom B h s).property) hB
  have he : v = w := by
    apply HeightOneSpectrum.ext
    rw [hv]
    ext s
    exact (mem_center_iff B h s).trans (hw s).symm
  exact (congrArg (HeightOneSpectrum.valuationSubringAtPrime F) he).trans hW.symm

section FractionField

variable (K : Type*) [Field K] [Algebra C K] [IsFractionRing C K]
variable [Algebra K F] [IsScalarTower C K F]

include K in
private theorem algebraMapToField_injective : Function.Injective (algebraMap C F) := by
  let : FaithfulSMul C F := FaithfulSMul.trans C K F
  exact FaithfulSMul.algebraMap_injective C F

include K in
theorem algebraMap_overAlgebra_injective (B : ValuationSubring F)
    (h : ∀ c : C, algebraMap C F c ∈ B) :
    let := overAlgebra B h
    Function.Injective (algebraMap C B) := by
  intro _ a b hab
  exact algebraMapToField_injective K (congrArg ((↑) : B → F) hab)

include K in
theorem algebraMap_integralClosure_injective :
    Function.Injective (algebraMap C (integralClosure C F)) :=
  fun _ _ h ↦ algebraMapToField_injective K (congrArg Subtype.val h)

variable [IsDomain C]

include K in
theorem isTorsionFree_integralClosure [IsDiscreteValuationRing C] :
    Module.IsTorsionFree C (integralClosure C F) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap_integralClosure_injective K)

variable [IsDiscreteValuationRing C]

include K in
theorem center_ne_bot (B : ValuationSubring F) (h : Over C B) : center B h.mem ≠ ⊥ := by
  have := isTorsionFree_integralClosure (C := C) (F := F) K
  have := center_liesOver B h
  exact Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field C) (center B h.mem)

include K in
theorem ne_top_of_over (B : ValuationSubring F) (h : Over C B) : B ≠ ⊤ := by
  obtain ⟨x, hx, hx0⟩ :=
    (Submodule.ne_bot_iff (maximalIdeal C)).mp (IsDiscreteValuationRing.not_a_field C)
  have hn := (h.nonunit_iff x).2 hx
  rw [ValuationSubring.mem_nonunits_iff_or] at hn
  rintro rfl
  exact hn.elim (fun e ↦ hx0 (algebraMapToField_injective K (e.trans (map_zero _).symm)))
    (fun e ↦ e (ValuationSubring.mem_top _))

/-- The height-one prime determined by the center on the integral closure. -/
noncomputable def primeAtCenter (B : ValuationSubring F) (h : Over C B) :
    HeightOneSpectrum (integralClosure C F) :=
  ⟨center B h.mem, center_isPrime B h.mem, center_ne_bot K B h⟩

end FractionField

section Localizations

variable [IsDomain C] [IsDiscreteValuationRing C]

theorem liesOver_maximalIdeal (v : HeightOneSpectrum (integralClosure C F)) :
    v.asIdeal.LiesOver (maximalIdeal C) := by
  let q : PrimeSpectrum C := ⟨v.asIdeal.under C, Ideal.IsPrime.under C v.asIdeal⟩
  rcases IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top q with h | h
  · exact (v.ne_bot (Ideal.eq_bot_of_under_eq_bot (congrArg PrimeSpectrum.asIdeal h))).elim
  · exact ⟨(congrArg PrimeSpectrum.asIdeal h).symm⟩

variable [IsFractionRing (integralClosure C F) F] [IsDedekindDomain (integralClosure C F)]

local notation "W" => HeightOneSpectrum.valuationSubringAtPrime F

theorem over_valuationSubringAtPrime (v : HeightOneSpectrum (integralClosure C F)) :
    Over C (W v) := by
  have hover := liesOver_maximalIdeal v
  let lift (c : C) : W v :=
    algebraMap (integralClosure C F) (W v) (algebraMap C (integralClosure C F) c)
  have hlift (c : C) : algebraMap C F c = (lift c : F) := rfl
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [hlift]
    exact (lift c).property
  · rw [hlift, ValuationSubring.coe_mem_nonunits_iff]
    change algebraMap (integralClosure C F) (W v) (algebraMap C (integralClosure C F) c) ∈
      maximalIdeal (W v) ↔ c ∈ maximalIdeal C
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (W v) v.asIdeal, ← Ideal.mem_comap,
      ← Ideal.under_def, ← hover.over]

variable (K : Type*) [Field K] [Algebra C K] [IsFractionRing C K]
variable [Algebra K F] [IsScalarTower C K F]

theorem valuationSubringAtCenter_eq (B : ValuationSubring F) (h : Over C B) :
    W (primeAtCenter K B h) = B :=
  valuationSubringAtPrime_eq_of_center B h.mem (ne_top_of_over K B h) (primeAtCenter K B h) rfl

include K in
/-- The center on the normalization determines a valuation ring dominating the base. -/
theorem eq_iff_center_eq (B B' : ValuationSubring F) (h : Over C B) (h' : Over C B') :
    B = B' ↔ center B h.mem = center B' h'.mem := by
  constructor
  · rintro rfl
    rfl
  · intro hc
    have hv : primeAtCenter K B h = primeAtCenter K B' h' := HeightOneSpectrum.ext hc
    rw [← valuationSubringAtCenter_eq K B h, hv, valuationSubringAtCenter_eq K B' h']

theorem primeAtCenter_valuationSubringAtPrime (v : HeightOneSpectrum (integralClosure C F)) :
    primeAtCenter K (W v) (over_valuationSubringAtPrime v) = v := by
  apply HeightOneSpectrum.ext
  ext s
  rw [show (primeAtCenter K (W v) (over_valuationSubringAtPrime v)).asIdeal =
    center (W v) (over_valuationSubringAtPrime v).mem from rfl, mem_center_iff]
  change ((algebraMap (integralClosure C F) (W v) s : W v) : F) ∈ (W v).nonunits ↔ s ∈ v.asIdeal
  rw [ValuationSubring.coe_mem_nonunits_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff (W v) v.asIdeal]

end Localizations

end ValuationSubring.DVR
