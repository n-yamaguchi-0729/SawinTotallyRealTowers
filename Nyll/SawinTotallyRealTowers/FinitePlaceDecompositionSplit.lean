/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.FinitePlaceModel

public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Local.FinitePlaceH2Localization
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Galois.CyclicPrimeSubextension
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.FinitePlace
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionGroup
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.Normal.Defs
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal

/-!
# Absolute decomposition at a completely split finite place

Restrict the chosen absolute valuation to the actual finite Galois layer.
An absolute decomposition automorphism preserves this restricted valuation
class. Complete splitting makes its decomposition group trivial, independently
of the chosen exact extension of the base absolute value.
-/

@[expose] public section

open scoped NumberField
open NumberField IsDedekindDomain

namespace ClassFieldTower.Sawin

open ClassFieldTower.Martinet.Shafarevich AlgebraicNumberTheory.Valuations

/-- At a completely split place, every element of the actual absolute
decomposition subgroup restricts trivially to the finite Galois layer. -/
theorem finitePlaceAbsoluteDecomposition_restrictNormal_eq_one_of_splitsCompletely
    (F : Type) [Field F] [NumberField F]
    (M : FiniteGaloisIntermediateField F (AlgebraicClosure F))
    (v : HeightOneSpectrum (𝓞 F))
    (hsplit : FinitePlaceSplitsCompletely (K := F) (L := M) v)
    (σ : finitePlaceAbsoluteDecompositionGroup F v) :
    AlgEquiv.restrictNormalHom M σ.val = 1 := by
  let w := finitePlaceAbsoluteValueExtension F v
  let wM := restrictAbsoluteValueExtensionToIntermediate
    (HeightOneSpectrum.adicAbv F v) w M.toIntermediateField
  have hmem : σ.val.restrictNormal M ∈
      HilbertRamification.absoluteValueDecompositionGroup F wM.val := by
    intro x
    change w.val (algebraMap M (AlgebraicClosure F) (σ.val.restrictNormal M x)) < 1 ↔
      w.val (algebraMap M (AlgebraicClosure F) x) < 1
    rw [AlgEquiv.restrictNormal_commutes]
    exact σ.property (algebraMap M (AlgebraicClosure F) x)
  have hbot : HilbertRamification.absoluteValueDecompositionGroup F wM.val = ⊥ :=
    absoluteValueDecompositionGroup_eq_bot_independent_extension
      (HeightOneSpectrum.adicAbv F v) (RayClass.adicAbv_isNontrivial v)
      (chosenFinitePlaceExtension (L := M) v) wM hsplit
  exact Subgroup.mem_bot.mp (hbot ▸ hmem)

end ClassFieldTower.Sawin
