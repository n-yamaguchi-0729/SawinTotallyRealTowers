/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Instances.ZMod
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FiniteSupportIdeleCorrection
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FinitePlaceAbsoluteArtinCompatibility
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FinitePlaceAdicInertiaTransport
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FinitePlaceReciprocityUnramifiedUnits
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SinglePlace
public import Nyll.ProCGroups.ProP.ContinuousH1

/-!
# Global characters with prescribed finite inertia values

The ideal-radical annihilator condition supplies a genuine global abelian
character. Actual local Artin compatibility and the integral-unit criterion
turn its idele values into equality on inertia, including places outside the
prescribed finite support. No roots-of-unity assumption is needed.
-/

@[expose] public section

open NumberField IsDedekindDomain
open scoped NumberField Topology

noncomputable section
namespace ClassFieldTower.Martinet.Shafarevich
open ClassFieldTower.ProP GlobalClassFieldTheory.Reciprocity LocalClassFieldTheory

variable (F : Type) [Field F] [NumberField F]
variable (n : ℕ+) [Fact (n : ℕ).Prime]

attribute [local instance] ZMod.addCommGroup

attribute [local instance]
  ClassFieldTower.Martinet.Shafarevich.finitePlaceAdicCompletionValuativeRel
attribute [local instance]
  ClassFieldTower.Martinet.Shafarevich.finitePlaceAdicCompletionIsNonarchimedeanLocalField
attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

private theorem localReciprocityUnitCharacter_sub_eq_one
    (v : HeightOneSpectrum (𝓞 F))
    (chi psi : ContinuousH1ZMod (p := (n : ℕ))
      (G := Field.absoluteGaloisGroup (v.adicCompletion F)))
    (a : (v.adicCompletion F)ˣ)
    (h : localReciprocityUnitCharacter (v.adicCompletion F) (n : ℕ) chi a =
      localReciprocityUnitCharacter (v.adicCompletion F) (n : ℕ) psi a) :
    localReciprocityUnitCharacter (v.adicCompletion F) (n : ℕ) (chi - psi) a = 1 := by
  apply Multiplicative.toAdd.injective
  let qa : absolutePowerClassModP (v.adicCompletion F) (n : ℕ) :=
    Additive.ofMul (QuotientGroup.mk'
      (powMonoidHom (n : ℕ) : (v.adicCompletion F)ˣ →* (v.adicCompletion F)ˣ).range a)
  change localReciprocityH1PowerClassPairing (v.adicCompletion F) (n : ℕ) (chi - psi)
    qa = 0
  rw [map_sub]
  change localReciprocityH1PowerClassPairing (v.adicCompletion F) (n : ℕ) chi qa -
    localReciprocityH1PowerClassPairing (v.adicCompletion F) (n : ℕ) psi qa = 0
  have hchi : localReciprocityH1PowerClassPairing (v.adicCompletion F) (n : ℕ) chi qa =
      (localReciprocityAbelianCharacter (v.adicCompletion F) (n : ℕ) chi
        (absoluteLocalArtinMap (v.adicCompletion F) a)).toAdd := by
    simpa only [qa] using
      localReciprocityH1PowerClassPairing_mk (v.adicCompletion F) (n : ℕ) chi a
  have hpsi : localReciprocityH1PowerClassPairing (v.adicCompletion F) (n : ℕ) psi qa =
      (localReciprocityAbelianCharacter (v.adicCompletion F) (n : ℕ) psi
        (absoluteLocalArtinMap (v.adicCompletion F) a)).toAdd := by
    simpa only [qa] using
      localReciprocityH1PowerClassPairing_mk (v.adicCompletion F) (n : ℕ) psi a
  rw [hchi, hpsi]
  have hvalue := congrArg Multiplicative.toAdd h
  change
    (localReciprocityAbelianCharacter (v.adicCompletion F) (n : ℕ) chi
      (absoluteLocalArtinMap (v.adicCompletion F) a)).toAdd =
    (localReciprocityAbelianCharacter (v.adicCompletion F) (n : ℕ) psi
      (absoluteLocalArtinMap (v.adicCompletion F) a)).toAdd at hvalue
  exact sub_eq_zero.mpr hvalue

/-- A finite local family annihilating the ideal radical is realized on
actual inertia by one global character, unramified outside that family. -/
theorem exists_absoluteCharacter_of_finiteSupport_radical_annihilator
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (chi : ∀ v : ↥S, finitePlaceAbsoluteDecompositionGroup F v.val →ₜ*
      Multiplicative (ZMod (n : ℕ)))
    (hchi : absolutePowerClassDualRestriction F (n : ℕ)
      (finiteSupportLocalReciprocityPowerClassFunctional F (n : ℕ) S
        (fun v => finitePlaceDecompositionH1ToAdic F (n : ℕ) v.val
          (h1OfCharacter (chi v)))) = 0) :
    ∃ gamma : Field.absoluteGaloisGroup F →ₜ* Multiplicative (ZMod (n : ℕ)),
      (∀ (v : ↥S) (sigma : finitePlaceAbsoluteInertiaSubgroup F v.val),
        chi v sigma.val = gamma (finitePlaceAbsoluteDecompositionInclusion F v.val sigma.val)) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)), v ∉ S →
        ∀ sigma : finitePlaceAbsoluteInertiaSubgroup F v,
          gamma (finitePlaceAbsoluteDecompositionInclusion F v sigma.val) = 1) := by
  let family := fun v : ↥S => finitePlaceDecompositionH1ToAdic F (n : ℕ) v.val
    (h1OfCharacter (chi v))
  obtain ⟨psi, hpsi⟩ :=
    exists_maximalAbelianCharacter_of_finiteSupport_radical_annihilator F (n : ℕ) S family hchi
  let gamma := psi.comp (globalMaximalAbelianRestriction F)
  have hvalue (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
      (ha : a ∈ (v.adicCompletionIntegers F).units) :
      localReciprocityUnitCharacter (v.adicCompletion F) (n : ℕ)
        (finitePlaceAbsoluteH1AdicRestriction F (n : ℕ) v (Additive.ofMul gamma)) a =
        finiteSupportLocalReciprocityIdeleCharacter F (n : ℕ) S family
          (IdeleGroup.finitePlaceIdele v a) := by
    exact (localReciprocityUnitCharacter_globalMaximalAbelian F v (n : ℕ) psi a).trans
      (hpsi v a ha)
  refine ⟨gamma, ?_, ?_⟩
  · intro v sigma
    have hunram : finitePlaceDecompositionH1ToAdic F (n : ℕ) v.val
        (h1OfCharacter (chi v) -
          finitePlaceAbsoluteH1DecompositionRestriction F (n : ℕ) v.val
            (Additive.ofMul gamma)) ∈ localStandardUnramifiedH1 (v.val.adicCompletion F) n := by
      apply (finitePlaceLocalReciprocityUnitCharacter_integralUnits_iff_unramified
        F n v.val _).1
      intro a ha
      rw [map_sub]
      apply localReciprocityUnitCharacter_sub_eq_one F n v.val
      exact ((hvalue v.val a ha).trans
        (finiteSupportLocalReciprocityIdeleCharacter_finitePlace_mem
          F (n : ℕ) S family v a)).symm
    rw [finitePlaceDecompositionH1ToAdic_mem_unramified_iff,
      mem_finitePlaceUnramifiedH1_iff] at hunram
    apply Multiplicative.toAdd.injective
    exact sub_eq_zero.mp (hunram sigma)
  · intro v hv sigma
    have hunram : finitePlaceDecompositionH1ToAdic F (n : ℕ) v
        (finitePlaceAbsoluteH1DecompositionRestriction F (n : ℕ) v
          (Additive.ofMul gamma)) ∈ localStandardUnramifiedH1 (v.adicCompletion F) n := by
      apply (finitePlaceLocalReciprocityUnitCharacter_integralUnits_iff_unramified
        F n v _).1
      intro a ha
      exact (hvalue v a ha).trans
        (finiteSupportLocalReciprocityIdeleCharacter_finitePlace_notMem F (n : ℕ) S family v hv a)
    rw [finitePlaceDecompositionH1ToAdic_mem_unramified_iff,
      mem_finitePlaceUnramifiedH1_iff] at hunram
    exact Multiplicative.toAdd.injective (hunram sigma)

end ClassFieldTower.Martinet.Shafarevich
