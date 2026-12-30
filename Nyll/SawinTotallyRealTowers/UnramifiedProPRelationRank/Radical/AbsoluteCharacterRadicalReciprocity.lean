/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Instances.ZMod
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Global.GlobalReciprocityCharacter
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FinitePlaceAbsoluteArtinCompatibility
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FinitePlaceAdicInertiaTransport
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FinitePlaceReciprocityUnramifiedUnits
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FiniteSupportGlobalReciprocity
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FiniteSupportLocalReciprocityIdeleCharacter
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.EmptySupportKummerCokernel
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SinglePlace

/-!
# Reciprocity annihilates global-character ramification on the ideal radical

An absolute finite character supplies an actual principal-trivial idele
character. Outside a finite support, inertia-triviality kills integral units.
Global reciprocity then proves that the sum of its local pairings on that
support annihilates the ideal-power radical. This is the choice-independence
input for the Shafarevich obstruction functional.
-/

@[expose] public section

open NumberField IsDedekindDomain
open scoped NumberField Topology BigOperators
noncomputable section
namespace ClassFieldTower.Martinet.Shafarevich
open ClassFieldTower.ProP KummerTheory

variable (F : Type) [Field F] [NumberField F]
variable (n : ℕ+) [Fact (n : ℕ).Prime]

attribute [local instance]
  ClassFieldTower.Martinet.Shafarevich.finitePlaceAdicCompletionValuativeRel
attribute [local instance]
  ClassFieldTower.Martinet.Shafarevich.finitePlaceAdicCompletionIsNonarchimedeanLocalField
attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

variable (chi : Field.absoluteGaloisGroup F →ₜ* Multiplicative (ZMod (n : ℕ)))

/-- Actual local reciprocity evaluates a restricted absolute character by
the associated global idele character. -/
theorem localReciprocityUnitCharacter_absoluteCharacter
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) :
    localReciprocityUnitCharacter (v.adicCompletion F) (n : ℕ)
      (finitePlaceAbsoluteH1AdicRestriction F (n : ℕ) v (Additive.ofMul chi)) a =
    globalReciprocityIdeleCharacter F (n : ℕ) chi (IdeleGroup.finitePlaceIdele v a) := by
  conv_lhs => rw [← globalReciprocityMaximalAbelianCharacter_comp_restriction F (n : ℕ) chi]
  exact localReciprocityUnitCharacter_globalMaximalAbelian F v (n : ℕ)
    (globalReciprocityMaximalAbelianCharacter F (n : ℕ) chi) a

/-- Killing actual absolute inertia kills the actual adic integral units
under the associated global idele character. -/
theorem globalReciprocityIdeleCharacter_integral_eq_one_of_inertia
    (v : HeightOneSpectrum (𝓞 F))
    (hchi : ∀ sigma : finitePlaceAbsoluteInertiaSubgroup F v,
      chi (finitePlaceAbsoluteDecompositionInclusion F v sigma.val) = 1)
    (a : (v.adicCompletion F)ˣ) (ha : a ∈ (v.adicCompletionIntegers F).units) :
    globalReciprocityIdeleCharacter F (n : ℕ) chi (IdeleGroup.finitePlaceIdele v a) = 1 := by
  rw [← localReciprocityUnitCharacter_absoluteCharacter]
  apply (finitePlaceLocalReciprocityUnitCharacter_integralUnits_iff_unramified
    F n v _).2 ?_ a ha
  change finitePlaceDecompositionH1ToAdic F (n : ℕ) v
    (finitePlaceAbsoluteH1DecompositionRestriction F (n : ℕ) v (Additive.ofMul chi)) ∈ _
  rw [finitePlaceDecompositionH1ToAdic_mem_unramified_iff,
    mem_finitePlaceUnramifiedH1_iff]
  intro sigma
  exact congrArg Multiplicative.toAdd (hchi sigma)

/-- The finite-support reciprocity functional of a global character is zero
on the ideal radical whenever all ramification is contained in the support. -/
theorem absoluteCharacter_finiteSupport_radical_annihilator
    (hpOdd : Odd (n : ℕ)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (houtside : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      ∀ sigma : finitePlaceAbsoluteInertiaSubgroup F v,
        chi (finitePlaceAbsoluteDecompositionInclusion F v sigma.val) = 1) :
    absolutePowerClassDualRestriction F (n : ℕ)
      (finiteSupportLocalReciprocityPowerClassFunctional F (n : ℕ) S
        (fun v => finitePlaceAbsoluteH1AdicRestriction
          F (n : ℕ) v.val (Additive.ofMul chi))) = 0 := by
  ext x
  change finiteSupportLocalReciprocityPowerClassFunctional F (n : ℕ) S
    (fun v => finitePlaceAbsoluteH1AdicRestriction F (n : ℕ) v.val (Additive.ofMul chi))
    (idealPowerRadicalToAbsolutePowerClassLinearMap F (n : ℕ) x) = 0
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
  have hx : Additive.ofMul (QuotientGroup.mk a) = x := congrArg Additive.ofMul ha
  rw [← hx]
  let qa : absolutePowerClassModP F (n : ℕ) :=
    Additive.ofMul
      (QuotientGroup.mk' (powMonoidHom (n : ℕ) : Fˣ →* Fˣ).range a.val)
  change finiteSupportLocalReciprocityPowerClassFunctional F (n : ℕ) S
    (fun v => finitePlaceAbsoluteH1AdicRestriction F (n : ℕ) v.val (Additive.ofMul chi))
    qa = 0
  have hprincipal :
      (finiteSupportLocalReciprocityIdeleCharacter F (n : ℕ) S
        (fun v => finitePlaceAbsoluteH1AdicRestriction F (n : ℕ) v.val (Additive.ofMul chi))
        (IdeleGroup.principalIdele F a.val)).toAdd =
        finiteSupportLocalReciprocityPowerClassFunctional F (n : ℕ) S
          (fun v => finitePlaceAbsoluteH1AdicRestriction F (n : ℕ) v.val (Additive.ofMul chi))
          qa :=
    finiteSupportLocalReciprocityIdeleCharacter_principal_functional
      F (n : ℕ) S
        (fun v => finitePlaceAbsoluteH1AdicRestriction F (n : ℕ) v.val (Additive.ofMul chi))
        a.val
  rw [← hprincipal]
  have hprod := principalTrivialIdeleCharacter_finite_product_radical F n hpOdd S
    (globalReciprocityIdeleCharacter F (n : ℕ) chi)
    (globalReciprocityIdeleCharacter_principal F (n : ℕ) chi)
    (fun v hv a ha => globalReciprocityIdeleCharacter_integral_eq_one_of_inertia
      F n chi v (houtside v hv) a ha) a
  have heq : finiteSupportLocalReciprocityIdeleCharacter F (n : ℕ) S
      (fun v => finitePlaceAbsoluteH1AdicRestriction F (n : ℕ) v.val (Additive.ofMul chi))
      (IdeleGroup.principalIdele F a.val) = 1 := by
    rw [finiteSupportLocalReciprocityIdeleCharacter_apply]
    convert hprod using 1
    apply Finset.prod_congr rfl
    intro v _
    rw [localReciprocityUnitCharacter_absoluteCharacter]
    rfl
  exact congrArg Multiplicative.toAdd heq

end ClassFieldTower.Martinet.Shafarevich
