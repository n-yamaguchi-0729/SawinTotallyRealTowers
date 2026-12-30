/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension

/-!
# uniqueness from the integral-closure valuation ring

Once the actual integral closure of a valuation subring satisfies the
valuative dichotomy, it is contained in every extension valuation ring.  Its
integrality over the base then forces the center of every such overring to be
the unique maximal ideal, so the overring is the integral closure itself.
-/

@[expose] public section

noncomputable section

universe u v w

namespace DiscreteValuationField

open ValuationTheory.DiscreteValuationField.Valuation

namespace Valuation

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- the finite norm-formula theorem, uniqueness source after the actual integral closure has been
shown to be a valuation ring.

No finiteness, separability, discreteness, or completeness assumption is used:
every valuation of `L` extending the canonical valuation of `V` has valuation
subring equal to the valuation subring built from the actual integral closure
of `V` in `L`. -/
theorem normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv
    (V : ValuationSubring K)
    (hval :
      ∀ z : L,
        z ∈
            (integralClosure V.valuation.valuationSubring L).toSubring ∨
          z⁻¹ ∈
            (integralClosure V.valuation.valuationSubring L).toSubring)
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (wL : _root_.Valuation L Γ) [V.valuation.HasExtension wL] :
    wL.valuationSubring =
      integralClosureValuationSubringOfMemOrInv
        (L := L) V.valuation hval := by
  let B : ValuationSubring L :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) V.valuation hval
  change wL.valuationSubring = B
  let : V.valuation.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension
      (L := L) V.valuation hval
  have hBW : B ≤ wL.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) V.valuation wL hval
  let i : V.valuation.valuationSubring →+* B :=
    (algebraMap K L).restrict V.valuation.valuationSubring.toSubring B.toSubring
      (fun a ha => (integralClosureValuationSubringOfMemOrInv_pullback
        (L := L) V.valuation hval a).2 ha)
  let : Algebra V.valuation.valuationSubring B := i.toAlgebra
  let : IsScalarTower V.valuation.valuationSubring B L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let P : Ideal B :=
    ValuationSubring.idealOfLE B wL.valuationSubring hBW
  have hcomp : (B.inclusion wL.valuationSubring hBW).comp i =
      algebraMap V.valuation.valuationSubring wL.valuationSubring :=
    RingHom.ext fun _ => Subtype.ext rfl
  have hPcomap :
      P.under V.valuation.valuationSubring =
        IsLocalRing.maximalIdeal V.valuation.valuationSubring := by
    change ((IsLocalRing.maximalIdeal wL.valuationSubring).comap
      (B.inclusion wL.valuationSubring hBW)).comap i = _
    rw [Ideal.comap_comap, hcomp]
    exact _root_.Valuation.HasExtension.maximalIdeal_comap_algebraMap_eq_maximalIdeal
      V.valuation wL
  have : IsIntegralClosure B V.valuation.valuationSubring L :=
    integralClosureValuationSubringOfMemOrInv_isIntegralClosure (L := L) V.valuation hval
  have : Algebra.IsIntegral V.valuation.valuationSubring B :=
    IsIntegralClosure.isIntegral_algebra V.valuation.valuationSubring L
  have hPmax : P.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under P
      (hPcomap.symm ▸ IsLocalRing.maximalIdeal.isMaximal V.valuation.valuationSubring)
  exact valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal
    B wL.valuationSubring hBW (IsLocalRing.eq_maximalIdeal hPmax)

end Valuation
end DiscreteValuationField

end
