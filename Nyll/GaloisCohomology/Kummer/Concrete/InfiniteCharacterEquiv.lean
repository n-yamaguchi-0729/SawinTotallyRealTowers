/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Kummer.Concrete.ContinuousCharacters
public import Nyll.GaloisCohomology.Kummer.Concrete.FiniteGeneration
public import Nyll.GaloisCohomology.Kummer.Concrete.InfiniteContinuity
public import Nyll.GaloisCohomology.Kummer.Concrete.RootCharacters
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Topology.LocallyConstant.Basic
import Nyll.GaloisCohomology.Kummer.Concrete.ContinuousKummerScalar

/-!
# Infinite Kummer character equivalence

When the base contains the roots of unity, a continuous character gives a
locally constant unit-valued cocycle. Continuous Hilbert 90 supplies a
radical representative in the ambient extension.
-/

@[expose] public section

noncomputable section

namespace KummerTheory

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- Every continuous `μₙ(Ω)`-valued character is represented by a radical
class when a primitive `n`-th root of unity lies in the base field. -/
theorem infiniteKummerContinuousQuotientCharacter_surjective_of_primitiveRoots
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Function.Surjective
      (infiniteKummerContinuousQuotientCharacter n
        (nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := Ω) n hmu)) := by
  let hfixed := nthRootsOfUnity_fixed (K := K) (L := Ω) n
    (nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := Ω) n hmu)
  let DΩ := chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n
  intro χ
  let c : Gal(Ω/K) → Ωˣ := fun σ => (χ σ).val
  have hc : groupCohomology.IsMulCocycle₁ c := by
    intro σ τ
    change (χ (σ * τ)).val = σ • (χ τ).val * (χ σ).val
    rw [hfixed σ (χ τ).val (χ τ).property]
    exact (congrArg (fun u : DiscreteNthRootsSubgroup Ω (n : ℕ) => (u : Ωˣ))
      (map_mul χ σ τ)).trans (mul_comm _ _)
  have hlc : IsLocallyConstant c :=
    ((IsLocallyConstant.iff_continuous χ).2 χ.continuous).comp
      (fun u : DiscreteNthRootsSubgroup Ω (n : ℕ) => (u : Ωˣ))
  obtain ⟨a, β, hβ, hχ⟩ :=
    exists_scalar_radical_of_isLocallyConstant_mulCocycle (n : ℕ) c hc hlc
      (fun σ => (χ σ).property)
  let δ : DΩ.carrier := ⟨a, β, hβ⟩
  refine ⟨DΩ.radicalQuotientMk δ, ?_⟩
  apply ContinuousMonoidHom.ext
  intro σ
  apply Subtype.ext
  change DΩ.rootCharacter δ hfixed σ = c σ
  exact (DΩ.rootCharacter_eq_of_same_pow hfixed δ hβ σ).symm.trans (hχ σ)

/-- Continuous Kummer characters of an infinite Galois extension are
multiplicatively equivalent to its radical quotient. -/
def infiniteKummerContinuousCharacterEquivOfPrimitiveRoots
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).RadicalQuotient ≃*
      (Gal(Ω/K) →ₜ* DiscreteNthRootsSubgroup Ω (n : ℕ)) :=
  MulEquiv.ofBijective
    (infiniteKummerContinuousQuotientCharacter n
      (nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := Ω) n hmu))
    ⟨infiniteKummerContinuousQuotientCharacter_injective n
        (nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := Ω) n hmu),
      infiniteKummerContinuousQuotientCharacter_surjective_of_primitiveRoots n hmu⟩

end KummerTheory
