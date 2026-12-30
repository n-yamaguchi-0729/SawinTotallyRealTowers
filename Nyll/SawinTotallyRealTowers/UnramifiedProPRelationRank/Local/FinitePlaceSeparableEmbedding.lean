/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.FinitePlaceModel

public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Local.FinitePlaceInertiaTransport
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion

/-!
# The actual global-to-local separable-closure embedding

The chosen algebraic localization embeds the global algebraic closure into
the local separable closure. Its pointwise equivariance identifies the
actual action used by the decomposition-group comparison. Two canonical
scalar towers are each installed once; no valuation preservation is assumed.
-/

@[expose] public section

open NumberField IsDedekindDomain
open scoped NumberField
noncomputable section
namespace ClassFieldTower.Martinet.Shafarevich
open AlgebraicNumberTheory.Valuations HilbertRamification

variable (F : Type) [Field F] [NumberField F]
variable (v : HeightOneSpectrum (𝓞 F))

local notation "Kv" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv F v)
local notation "w" => finitePlaceAbsoluteValueExtension F v

local instance finitePlaceSeparableEmbeddingBaseAlgebra : Algebra F (SeparableClosure Kv) :=
  Algebra.compHom (SeparableClosure Kv) (algebraMap F Kv)
local instance finitePlaceSeparableEmbeddingBaseTower : IsScalarTower F Kv (SeparableClosure Kv) :=
  IsScalarTower.of_algebraMap_eq' rfl
local instance finitePlaceSeparableEmbeddingAbsoluteAlgebra : Algebra F (w).val.Completion :=
  AbsoluteValue.extensionCompletionAlgebra (K := F) (w).val
local instance finitePlaceSeparableEmbeddingCompletionAlgebra : Algebra Kv (w).val.Completion :=
  AbsoluteValue.completionAlgebra (HeightOneSpectrum.adicAbv F v) (w).val (w).property

/-- The selected global algebraic closure inside the local separable closure. -/
def finitePlaceSeparableEmbedding : AlgebraicClosure F →ₐ[F] SeparableClosure Kv where
  toRingHom := (finitePlaceAlgebraicLocalizationAlgEquivSeparableClosure F v).toRingHom.comp
    (AbsoluteValue.toAlgebraicLocalization (HeightOneSpectrum.adicAbv F v) (w).val (w).property)
  commutes' x := by
    change (finitePlaceAlgebraicLocalizationAlgEquivSeparableClosure F v)
      (AbsoluteValue.toAlgebraicLocalization (HeightOneSpectrum.adicAbv F v) (w).val (w).property
        (algebraMap F (AlgebraicClosure F) x)) = _
    rw [AbsoluteValue.toAlgebraicLocalization_algebraMap]
    exact (finitePlaceAlgebraicLocalizationAlgEquivSeparableClosure F v).commutes
      (algebraMap F Kv x)

/-- Pointwise compatibility with the actual decomposition-group comparison. -/
theorem finitePlaceSeparableEmbedding_equivariant
    (sigma : finitePlaceAbsoluteDecompositionGroup F v) (x : AlgebraicClosure F) :
    finitePlaceDecompositionGroupContinuousMulEquivSeparableAbsoluteGaloisGroup F v sigma
        (finitePlaceSeparableEmbedding F v x) =
      finitePlaceSeparableEmbedding F v (sigma.val x) := by
  rw [finitePlaceDecompositionTransport_apply]
  change (AlgEquiv.autCongr (finitePlaceAlgebraicLocalizationAlgEquivSeparableClosure F v)
    (decompositionGroupEquivAlgebraicLocalizationAut
      (HeightOneSpectrum.adicAbv F v) (RayClass.adicAbv_isNontrivial v) w sigma))
      ((finitePlaceAlgebraicLocalizationAlgEquivSeparableClosure F v)
        (AbsoluteValue.toAlgebraicLocalization
          (HeightOneSpectrum.adicAbv F v) (w).val (w).property x)) = _
  simp only [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  change (finitePlaceAlgebraicLocalizationAlgEquivSeparableClosure F v)
    ((decompositionGroupToLocalization (HeightOneSpectrum.adicAbv F v)
      (RayClass.adicAbv_isNontrivial v) w sigma)
        (AbsoluteValue.toAlgebraicLocalization
          (HeightOneSpectrum.adicAbv F v) (w).val (w).property x)) = _
  rw [decompositionGroupToLocalization_toLocalization]
  rfl

end ClassFieldTower.Martinet.Shafarevich
