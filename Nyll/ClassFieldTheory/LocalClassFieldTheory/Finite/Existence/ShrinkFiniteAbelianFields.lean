/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.ShrinkIntermediateFields
public import Nyll.ClassFieldTheory.Definitions.LocalClassFieldTheory.FiniteAbelianLocalExtension
public import Nyll.ClassFieldTheory.Algebra.AbelianGaloisEquiv

/-!
# Finite abelian intermediate fields under a small change of base

The intermediate field itself is unchanged as a subfield of the original
separable closure.  Its finite-dimensional and abelian Galois properties are
transported along the base-field equivalence.
-/

@[expose] public section

noncomputable section

namespace LocalFieldTheory

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The same underlying intermediate field, now considered over `Shrink K`. -/
def shrinkIntermediateFieldRingEquiv
    (E : IntermediateField K (SeparableClosure K)) :
    let : Small.{0} K := nonarchimedeanLocalField_small K
    let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    E ≃+* shrinkIntermediateField K E := by
  intro sharedOwner1 sharedOwner2
  exact RingEquiv.refl E

/-- The base-field and intermediate-field equivalences commute with their
algebra embeddings. -/
theorem shrinkIntermediateFieldRingEquiv_commutes
    (E : IntermediateField K (SeparableClosure K)) :
    let : Small.{0} K := nonarchimedeanLocalField_small K
    let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    (algebraMap (Shrink.{0} K) (shrinkIntermediateField K E)).comp
        (Shrink.ringEquiv K).symm.toRingHom =
      (shrinkIntermediateFieldRingEquiv K E).toRingHom.comp
        (algebraMap K E) := by
  intro sharedOwner1 sharedOwner2
  ext x
  have hAlg (a : Shrink.{0} K) :
      algebraMap (Shrink.{0} K) (SeparableClosure K) a =
        algebraMap K (SeparableClosure K) (Shrink.ringEquiv K a) := by
    rfl
  have hbase :
      algebraMap (Shrink.{0} K) (SeparableClosure K)
          ((Shrink.ringEquiv K).symm x) =
        algebraMap K (SeparableClosure K) x := by
    rw [hAlg, RingEquiv.apply_symm_apply]
  have hfield :
      algebraMap K (SeparableClosure K) x =
        ((algebraMap K E x : E) : SeparableClosure K) :=
    (IntermediateField.coe_algebraMap_apply E x).symm
  exact congrArg (fun y : SeparableClosure K => (y : AlgebraicClosure K))
    (hbase.trans hfield)

/-- Finite-dimensionality is invariant under the base-field equivalence. -/
theorem shrinkIntermediateField_finiteDimensional
    (E : ClassFieldTheory.FiniteAbelianLocalExtension K) :
    let : Small.{0} K := nonarchimedeanLocalField_small K
    let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    FiniteDimensional (Shrink.{0} K) (shrinkIntermediateField K E.val) := by
  intro sharedOwner1 sharedOwner2
  let : FiniteDimensional K E.val := E.property.1
  exact Module.Finite.of_equiv_equiv
    (Shrink.ringEquiv K).symm (shrinkIntermediateFieldRingEquiv K E.val)
    (shrinkIntermediateFieldRingEquiv_commutes K E.val)

/-- The abelian Galois property is invariant under the base-field
equivalence. -/
theorem shrinkIntermediateField_isAbelianGalois
    (E : ClassFieldTheory.FiniteAbelianLocalExtension K) :
    let : Small.{0} K := nonarchimedeanLocalField_small K
    let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    IsAbelianGalois (Shrink.{0} K) (shrinkIntermediateField K E.val) := by
  intro sharedOwner1 sharedOwner2
  let : IsAbelianGalois K E.val := E.property.2
  exact ClassFieldTheory.isAbelianGalois_of_equiv_equiv
    (Shrink.ringEquiv K).symm (shrinkIntermediateFieldRingEquiv K E.val)
    (shrinkIntermediateFieldRingEquiv_commutes K E.val)

end LocalFieldTheory
