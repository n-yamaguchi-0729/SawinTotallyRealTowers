/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Henselian.AlgebraicExtensionUniqueness
public import Nyll.ValuedFieldTheory.Valuation.Henselian.UniqueAlgebraicExtensions
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension
public import Nyll.ValuedFieldTheory.Valuation.Henselian.MonicFactorization
import StacksFrontier.RingTheory.Henselian.IntegralDomain

/-!
# Henselianity of algebraic extension valuation rings

The extension valuation ring is the integral closure of the base valuation ring.
An integral map from a Henselian local ring to a domain makes the target Henselian local.
-/

@[expose] public section

namespace ValuationTheory.Henselian

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  (V : ValuationSubring K) [HenselianRing V (IsLocalRing.maximalIdeal V)]
  (W : ValuationSubring L) [V.valuation.HasExtension W.valuation]

include V in
/-- An algebraic extension of a Henselian valuation ring is Henselian,
without rank, discreteness, completeness, or separability assumptions. -/
theorem henselianRing_of_algebraic_extension :
    HenselianRing W (IsLocalRing.maximalIdeal W) := by
  let : HenselianLocalRing V :=
    { toIsLocalRing := ValuationSubring.isLocalRing V
      is_henselian := fun f hf a ha hunit ↦
        HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal V) f hf a ha
          (hunit.map (Ideal.Quotient.mk _)) }
  have hsub : W.toSubring = (integralClosure V L).toSubring := by
    simpa only [ValuationSubring.valuationSubring_valuation] using
      valuationSubring_eq_integralClosure_of_henselianRing V W.valuation
  let e : W ≃+* integralClosure V L := RingEquiv.subringCongr hsub
  have hintegral : (algebraMap V (integralClosure V L)).IsIntegral :=
    Algebra.IsIntegral.isIntegral (R := V) (A := integralClosure V L)
  obtain ⟨hW, _, _⟩ := RingHom.exists_henselianLocalRing_of_isIntegral_of_isDomain
    (e.symm.toRingHom.comp (algebraMap V (integralClosure V L)))
    (RingHom.IsIntegral.trans _ _ hintegral (RingHom.isIntegral_of_surjective _ e.symm.surjective))
  let : HenselianLocalRing W := hW
  infer_instance

end ValuationTheory.Henselian
