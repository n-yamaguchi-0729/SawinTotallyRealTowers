/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.IsUnramifiedAtFinitePlaces
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.RelationRank.AbsoluteUnramifiedGaloisSequence
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Local.FinitePlaceUnramifiedH1
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.FinitePlaceIdeal
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.CompositumUnramified
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.BaseChange
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.Basic
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.LocalizationDensity
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.ValuationSubring

/-!
# Absolute finite-place inertia and the unramified kernel

This file compares the chosen absolute inertia subgroup at a finite place with
finite Galois subextensions of the algebraic closure.  The finite-level
restriction statement is the arithmetic input for showing that absolute
inertia fixes the maximal everywhere-unramified pro-`p` extension.
-/

@[expose] public section

open NumberField IsDedekindDomain
open scoped NumberField

noncomputable section

namespace ClassFieldTower.Martinet.Shafarevich

open AlgebraicNumberTheory.Valuations

variable (F : Type) [Field F] [NumberField F]

/-- Restricting an element of the chosen absolute inertia group to a finite
Galois subextension puts it in the inertia group at the induced finite place. -/
theorem finitePlaceAbsoluteInertia_restrictNormal_mem_finiteInertia
    (M : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F M] [IsGalois F M] [NumberField M]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers F))
    (sigma : finitePlaceAbsoluteInertiaSubgroup F v) :
    (sigma.val.val : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F).restrictNormal M ∈
      HilbertRamification.Dedekind.inertiaGroup
        (finitePlaceExtensionCentre
          (K := F) (L := M) v
          (restrictAbsoluteValueExtensionToIntermediate
            (HeightOneSpectrum.adicAbv F v)
            (finitePlaceAbsoluteValueExtension F v) M)).asIdeal
        (M ≃ₐ[F] M) := by
  let w := finitePlaceAbsoluteValueExtension F v
  let wM := restrictAbsoluteValueExtensionToIntermediate
    (HeightOneSpectrum.adicAbv F v) w M
  let A := finitePlaceAbsoluteValuationSubring F v
  let tau := finitePlaceAbsoluteDecompositionValuationEquiv F v sigma.val
  have htau : tau ∈
      RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup F A :=
    sigma.property
  rw [HilbertRamification.Dedekind.mem_inertiaGroup_iff]
  intro x
  rw [finitePlaceExtensionCentre_asIdeal,
    mem_finitePlaceExtensionCentreIdeal_iff]
  let xA : A :=
    ⟨(x : M), by
      change wM.val (x : M) ≤ 1
      exact (mem_absoluteValueValuationSubring_iff wM.val
        (finitePlaceExtension_nonarchimedean (K := F) (L := M) v wM) _).mp
          (ringOfIntegers_mem_finitePlaceExtensionValuationSubring v wM x)⟩
  have hnonunit :=
    (HilbertRamification.ValuationSubring.mem_inertiaGroup_iff_sub_mem_nonunits
      A tau).mp htau xA
  have hlt :=
    (HilbertRamification.algebraicLocalizationDensity_mem_nonunits_iff_abs_lt_one
      w.val (finitePlaceAbsoluteValueExtension_nonarchimedean F v) _).mp hnonunit
  let sigmaAbs : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := sigma.val.val
  have hcompat :
      algebraMap M (AlgebraicClosure F)
          (((sigmaAbs.restrictNormal M) • x : NumberField.RingOfIntegers M) : M) =
        sigmaAbs (algebraMap M (AlgebraicClosure F) (x : M)) := by
    change algebraMap M (AlgebraicClosure F)
        (sigmaAbs.restrictNormal M x.val) =
      sigmaAbs (algebraMap M (AlgebraicClosure F) x.val)
    exact AlgEquiv.restrictNormal_commutes sigmaAbs M x.val
  change wM.val
    ((((sigmaAbs.restrictNormal M) • x - x : NumberField.RingOfIntegers M) : M)) < 1
  calc
    wM.val
        ((((sigmaAbs.restrictNormal M) • x - x : NumberField.RingOfIntegers M) : M)) =
        w.val
          (sigmaAbs (algebraMap M (AlgebraicClosure F) (x : M)) -
            algebraMap M (AlgebraicClosure F) (x : M)) := by
      change w.val
          (algebraMap M (AlgebraicClosure F)
            ((((sigmaAbs.restrictNormal M) • x - x :
              NumberField.RingOfIntegers M) : M))) = _
      congr 1
      change algebraMap M (AlgebraicClosure F)
          (((((sigmaAbs.restrictNormal M) • x :
            NumberField.RingOfIntegers M) : M)) - (x : M)) = _
      rw [map_sub, hcompat]
    _ < 1 := by
      change w.val
        (sigmaAbs (algebraMap M (AlgebraicClosure F) (x : M)) -
          algebraMap M (AlgebraicClosure F) (x : M)) < 1 at hlt
      exact hlt

/-- Every element of the chosen absolute inertia group at a finite place fixes
the maximal everywhere-unramified pro-`p` extension. -/
theorem finitePlaceAbsoluteInertia_mem_absoluteUnramifiedKernel
    (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers F))
    (sigma : finitePlaceAbsoluteInertiaSubgroup F v) :
    (sigma.val.val : Field.absoluteGaloisGroup F) ∈
      (absoluteUnramifiedKernel F p).toSubgroup := by
  let sigmaAbs : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := sigma.val.val
  change sigmaAbs ∈ (maximalEverywhereUnramifiedProP F p).fixingSubgroup
  rw [← Subgroup.zpowers_le, ← IntermediateField.le_fixedField_iff_le_fixingSubgroup]
  apply maximalEverywhereUnramifiedProP_le_of_forall_le
  intro M _ _ _ _ hM
  rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup, Subgroup.zpowers_le]
  let wM := restrictAbsoluteValueExtensionToIntermediate
    (HeightOneSpectrum.adicAbv F v)
    (finitePlaceAbsoluteValueExtension F v) M
  let P := finitePlaceExtensionCentre (K := F) (L := M) v wM
  have hmem :
      sigmaAbs.restrictNormal M ∈
        HilbertRamification.Dedekind.inertiaGroup P.asIdeal
          (M ≃ₐ[F] M) :=
    finitePlaceAbsoluteInertia_restrictNormal_mem_finiteInertia F M v sigma
  have hbot :
      HilbertRamification.Dedekind.inertiaGroup P.asIdeal
          (M ≃ₐ[F] M) = ⊥ :=
    HilbertRamification.Dedekind.inertiaGroup_eq_bot_of_isUnramifiedAt
      P.asIdeal (hM.1.atPrime P)
  rw [← IntermediateField.restrictNormalHom_ker M, MonoidHom.mem_ker]
  rw [hbot, Subgroup.mem_bot] at hmem
  exact hmem

end ClassFieldTower.Martinet.Shafarevich
