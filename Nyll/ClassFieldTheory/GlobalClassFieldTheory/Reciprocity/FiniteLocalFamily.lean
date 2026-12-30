/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.NormQuotient
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SinglePlace
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Basic
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Approximation

/-!
# Finite local families of ideles

A finite family of local elements, extended by `1`, is the product of its
one-place ideles.  Applying the global norm-quotient map gives the finite
product identity.  The quotient map itself factors through idele classes
and therefore kills principal ideles.
-/



@[expose] public section

open scoped NumberField BigOperators
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable {K : Type*} [Field K] [NumberField K]

/-- A finite local family is the product of its one-place ideles. -/
theorem prod_finitePlaceIdele_eq_ideleOfFiniteLocalFamily
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.val.adicCompletion K)ˣ) :
    (∏ v : ↥S, finitePlaceIdele v.val (a v)) =
      IdeleGroup.ideleOfFiniteLocalFamily S a := by
  classical
  apply IdeleGroup.ext_parts
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      IdeleGroup.infiniteComponent w
          (∏ v : ↥S, finitePlaceIdele v.val (a v)) =
        IdeleGroup.infiniteComponent w
          (IdeleGroup.ideleOfFiniteLocalFamily S a)
    rw [map_prod]
    have hfactor :
        ∀ v : ↥S,
          IdeleGroup.infiniteComponent w
              (finitePlaceIdele v.val (a v)) = 1 := by
      intro v
      exact finitePlaceIdele_infiniteComponent v.val w (a v)
    have hright :
        IdeleGroup.infiniteComponent w
            (IdeleGroup.ideleOfFiniteLocalFamily S a) = 1 := by
      simp only [IdeleGroup.ideleOfFiniteLocalFamily, IdeleGroup.infiniteComponent_apply,
        IdeleGroup.infinitePart_ofComponents, map_one, Pi.one_apply]
    rw [hright]
    simp_rw [hfactor]
    exact Finset.prod_const_one
  · apply RestrictedProduct.ext
    intro w
    change
      IdeleGroup.finiteComponent w
          (∏ v : ↥S, finitePlaceIdele v.val (a v)) =
        IdeleGroup.finiteCoordinates (IdeleGroup.ideleOfFiniteLocalFamily S a) w
    rw [map_prod]
    by_cases hw : w ∈ S
    · let vw : ↥S := ⟨w, hw⟩
      rw [Finset.prod_eq_single vw]
      · calc
          IdeleGroup.finiteComponent w
              (finitePlaceIdele vw.val (a vw)) =
              a vw := by
                simpa [vw] using
                  finitePlaceIdele_finiteComponent_same
                    w (a vw)
          _ = IdeleGroup.finiteCoordinates (IdeleGroup.ideleOfFiniteLocalFamily S a) w :=
            by
              rw [IdeleGroup.ideleOfFiniteLocalFamily, IdeleGroup.finiteCoordinates_ofComponents]
              exact (IdeleGroup.finiteIdeleOfFinset_apply_mem S a vw).symm
      · intro b _ hbw
        apply finitePlaceIdele_finiteComponent_of_ne
        intro h
        apply hbw
        apply Subtype.ext
        exact h.symm
      · intro hvw
        exact (hvw (Finset.mem_univ vw)).elim
    · calc
        ∏ v : ↥S,
            IdeleGroup.finiteComponent w
              (finitePlaceIdele v.val (a v)) =
            1 := by
              apply Finset.prod_eq_one
              intro v _
              apply finitePlaceIdele_finiteComponent_of_ne
              intro h
              apply hw
              rw [h]
              exact v.property
        _ = IdeleGroup.finiteCoordinates (IdeleGroup.ideleOfFiniteLocalFamily S a) w :=
          by
            rw [IdeleGroup.ideleOfFiniteLocalFamily, IdeleGroup.finiteCoordinates_ofComponents,
              IdeleGroup.finiteIdeleOfFinset_apply_notMem S a w hw]

/-- Applying any multiplicative global symbol to a finite local family
gives the product of the one-place symbols. -/
theorem map_ideleOfFiniteLocalFamily_eq_prod_local
    {A : Type*} [CommGroup A]
    (f : IdeleGroup K →* A)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.val.adicCompletion K)ˣ) :
    f (IdeleGroup.ideleOfFiniteLocalFamily S a) =
      ∏ v : ↥S, f (finitePlaceIdele v.val (a v)) := by
  rw [← map_prod,
    prod_finitePlaceIdele_eq_ideleOfFiniteLocalFamily]

section NormQuotient

variable
    (L : Type*) [Field L] [NumberField L] [Algebra K L]

/-- The finite-support product formula for the global
norm-quotient symbol. -/
theorem globalNormClass_finiteLocalFamily
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.val.adicCompletion K)ˣ) :
    globalNormClassFromIdele K L
        (IdeleGroup.ideleOfFiniteLocalFamily S a) =
      ∏ v : ↥S,
        globalNormClassFromIdele K L
          (finitePlaceIdele v.val (a v)) :=
  map_ideleOfFiniteLocalFamily_eq_prod_local
    (globalNormClassFromIdele K L) S a

end NormQuotient

end Reciprocity
end GlobalClassFieldTheory
