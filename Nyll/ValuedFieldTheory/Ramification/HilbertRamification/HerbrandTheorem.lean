/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Ramification.Herbrand.DepthSum
public import Mathlib.SetTheory.Cardinal.Finite
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.RamificationNumberFormula
public import Nyll.ValuedFieldTheory.Ramification.Herbrand.FixedField
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.FixedFieldRamification
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.RamificationNumberRestriction
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.RamificationDepth
public import Nyll.ValuedFieldTheory.Valuation.LocalRingEquiv

/-!
# Herbrand's theorem for general discrete valuation fields

This leaf contains the completion-free endpoints of
the Herbrand quotient theorem and the quotient and tower filtration theorems.  The private
lemmas below isolate
the finite-group averaging argument used in the quotient-filtration comparison.
-/



@[expose] public section

noncomputable section

namespace RamificationTheory.HilbertRamification
namespace Higher

open RamificationTheory.DiscreteValuationField
open RamificationTheory.DiscreteValuationField.HerbrandGroupTheory

universe u v w x

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [base.valuation.HasExtension target.valuation]
variable [FiniteDimensional K L] [IsGalois K L]

private theorem mem_lowerRamificationGroup_iff_ramificationNumber_dvf
    [Algebra.IsSeparable base.residueField target.residueField]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (s : ℝ) (sigma : Gal(L/K)) :
    sigma ∈ lowerRamificationGroup
        (base := base) (target := target) huniq s ↔
      (realRamificationExponent s : ℕ∞) ≤
        intrinsicRamificationNumberOfUniqueExtension
          (base := base) (target := target) huniq sigma := by
  unfold intrinsicRamificationNumberOfUniqueExtension
  rw [mem_lowerRamificationGroup_iff,
    natCast_le_ramificationNumberOfUniqueExtension_iff]
  simp only [realRamificationIdeal]
  constructor
  · intro hsigma
    exact hsigma _
  · intro hgenerator a
    exact valuationSubringAutOfUniqueExtension_sub_mem_of_mem_adjoin
      (base := base) (target := target) huniq hgenerator (by
        rw [chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top
          (base := base) (target := target) huniq]
        trivial)

private theorem realRamificationExponent_le_iff_add_one_le_dvf
    (s : ℝ) (n : ℕ) :
    realRamificationExponent s ≤ n ↔ s + 1 ≤ n := by
  rw [realRamificationExponent, Int.toNat_le, Int.ceil_le, Int.cast_natCast]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- States the theorem `fixedFieldRamificationIdeal_antitone`. -/
theorem fixedFieldRamificationIdeal_antitone
    (H : Subgroup Gal(L/K)) {s t : ℝ} (hst : s ≤ t) :
    fixedFieldRamificationIdealDVF
        (K := K) (target := target) H t ≤
      fixedFieldRamificationIdealDVF
        (K := K) (target := target) H s := by
  exact Ideal.pow_le_pow_right (realRamificationExponent_mono hst)

/-- States the theorem `fixedFieldLowerRamificationGroup_antitone`. -/
theorem fixedFieldLowerRamificationGroup_antitone
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] :
    Antitone (fixedFieldLowerRamificationGroup
      (base := base) (target := target) huniq H) := by
  intro s t hst q hq a
  exact fixedFieldRamificationIdeal_antitone
    (K := K) (target := target) H hst (hq a)

/-- States the theorem `fixedFieldLowerRamificationGroup_normal`. -/
theorem fixedFieldLowerRamificationGroup_normal
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (s : ℝ) :
    (fixedFieldLowerRamificationGroup
      (base := base) (target := target) huniq H s).Normal := by
  refine Subgroup.Normal.mk ?_
  intro q hq r a
  let b := fixedFieldValuationSubringAutDVF
    (base := base) (target := target) huniq H r⁻¹ a
  have hb :
      fixedFieldValuationSubringAutDVF
          (base := base) (target := target) huniq H q b - b ∈
        fixedFieldRamificationIdealDVF
          (K := K) (target := target) H s :=
    hq b
  let eqv := fixedFieldValuationSubringAutDVF
    (base := base) (target := target) huniq H r
  have hmap :
      eqv
          (fixedFieldValuationSubringAutDVF
            (base := base) (target := target) huniq H q b - b) ∈
        fixedFieldRamificationIdealDVF
          (K := K) (target := target) H s := by
    exact (ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff eqv
      (realRamificationExponent s) _).2 hb
  have hrewrite :
      fixedFieldValuationSubringAutDVF
          (base := base) (target := target) huniq H (r * q * r⁻¹) a - a =
        eqv
          (fixedFieldValuationSubringAutDVF
            (base := base) (target := target) huniq H q b - b) := by
    rw [map_sub]
    exact congrArg₂ (· - ·) rfl (eqv.apply_symm_apply a).symm
  rwa [hrewrite]

/-- The integral fixed-field lower groups, packaged as a lower filtration. -/
def fixedFieldLowerRamificationFiltration
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] :
    AntitoneNormalSubgroupFiltration Gal((fixedFieldDVF (K := K) H)/K) where
  lower n := fixedFieldLowerRamificationGroup
    (base := base) (target := target) huniq H (n : ℝ)
  lower_normal n :=
    fixedFieldLowerRamificationGroup_normal
      (base := base) (target := target) huniq H (n : ℝ)
  antitone := by
    intro m n hmn
    apply fixedFieldLowerRamificationGroup_antitone
      (base := base) (target := target) huniq H
    exact_mod_cast hmn

/-- States the theorem `fixedFieldLowerRamificationFiltration_lower`. -/
@[simp] theorem fixedFieldLowerRamificationFiltration_lower
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (n : ℕ) :
    (fixedFieldLowerRamificationFiltration
      (base := base) (target := target) huniq H).lower n =
      fixedFieldLowerRamificationGroup
        (base := base) (target := target) huniq H (n : ℝ) :=
  rfl

/-- Herbrand's eta function for the actual fixed extension `(L ^ H)/K`. -/
def fixedFieldHerbrandFunction
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (s : ℝ) : ℝ :=
  (fixedFieldLowerRamificationFiltration
    (base := base) (target := target) huniq H).herbrandFunction s

/-- The inverse Herbrand function for the actual fixed extension. -/
def fixedFieldInverseHerbrandFunction
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (t : ℝ) : ℝ :=
  (fixedFieldLowerRamificationFiltration
    (base := base) (target := target) huniq H).inverseHerbrandFunction t

/-- States the theorem `fixedFieldHerbrandFunction_inverseHerbrandFunction`. -/
@[simp] theorem fixedFieldHerbrandFunction_inverseHerbrandFunction
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (t : ℝ) :
    fixedFieldHerbrandFunction
        (base := base) (target := target) huniq H
        (fixedFieldInverseHerbrandFunction
          (base := base) (target := target) huniq H t) = t :=
  (fixedFieldLowerRamificationFiltration
    (base := base) (target := target) huniq H).herbrandFunction_inverseHerbrandFunction t

/-- States the theorem `fixedFieldInverseHerbrandFunction_herbrandFunction`. -/
@[simp] theorem fixedFieldInverseHerbrandFunction_herbrandFunction
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (s : ℝ) :
    fixedFieldInverseHerbrandFunction
        (base := base) (target := target) huniq H
        (fixedFieldHerbrandFunction
          (base := base) (target := target) huniq H s) = s :=
  (fixedFieldLowerRamificationFiltration
    (base := base) (target := target) huniq H).inverseHerbrandFunction_herbrandFunction s

/-- States the theorem `fixedFieldHerbrandFunction_strictMono`. -/
theorem fixedFieldHerbrandFunction_strictMono
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] :
    StrictMono (fixedFieldHerbrandFunction
      (base := base) (target := target) huniq H) :=
  (fixedFieldLowerRamificationFiltration
    (base := base) (target := target) huniq H).herbrandFunction_strictMono

/-- States the theorem `fixedFieldInverseHerbrandFunction_strictMono`. -/
theorem fixedFieldInverseHerbrandFunction_strictMono
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] :
    StrictMono (fixedFieldInverseHerbrandFunction
      (base := base) (target := target) huniq H) :=
  (fixedFieldLowerRamificationFiltration
    (base := base) (target := target) huniq H).inverseHerbrandFunction_strictMono

/-- States the theorem `fixedFieldInverseHerbrandFunction_ge_neg_one_iff`. -/
theorem fixedFieldInverseHerbrandFunction_ge_neg_one_iff
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] {t : ℝ} :
    -1 ≤ fixedFieldInverseHerbrandFunction
        (base := base) (target := target) huniq H t ↔ -1 ≤ t :=
  (fixedFieldLowerRamificationFiltration
    (base := base) (target := target) huniq H).inverseHerbrandFunction_mem_Ici_neg_one_iff

/-- Upper ramification groups of the actual fixed extension. -/
def fixedFieldUpperRamificationGroup
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (t : ℝ) :
    Subgroup Gal((fixedFieldDVF (K := K) H)/K) :=
  fixedFieldLowerRamificationGroup
    (base := base) (target := target) huniq H
    (fixedFieldInverseHerbrandFunction
      (base := base) (target := target) huniq H t)

/-- States the theorem `fixedFieldUpperRamificationGroup_herbrandFunction`. -/
@[simp] theorem fixedFieldUpperRamificationGroup_herbrandFunction
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (s : ℝ) :
    fixedFieldUpperRamificationGroup
        (base := base) (target := target) huniq H
        (fixedFieldHerbrandFunction
          (base := base) (target := target) huniq H s) =
      fixedFieldLowerRamificationGroup
        (base := base) (target := target) huniq H s := by
  unfold fixedFieldUpperRamificationGroup
  rw [fixedFieldInverseHerbrandFunction_herbrandFunction]
attribute [local instance] lowerMembershipDecidable finiteSubgroupFintype

private theorem fixedField_herbrandFunction_formula_dvf
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] {s : ℝ} (hs : -1 ≤ s) :
    fixedFieldHerbrandFunction
        (base := base) (target := target) huniq H s =
      (1 / Nat.card ((fixedFieldLowerRamificationFiltration
        (base := base) (target := target) huniq H).lower 0) : ℝ) *
        (∑ q : Gal((fixedFieldDVF (K := K) H)/K),
          truncateENatAtDVF
            (fixedFieldRamificationNumber
              (base := base) (target := target) huniq H q) (s + 1)) - 1 := by
  apply herbrandFunction_eq_depth_sum_of_mem
    (fixedFieldLowerRamificationFiltration
      (base := base) (target := target) huniq H)
    (fixedFieldRamificationNumber
      (base := base) (target := target) huniq H)
  · intro n q
    exact mem_fixedFieldLowerRamificationGroup_nat_iff
      (base := base) (target := target) huniq H n q
  · exact hs



noncomputable local instance finiteQuotientFiberFintype
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    (q : G ⧸ H) : Fintype (NonarchimedeanDepth.QuotientFiber H q) :=
  Fintype.ofFinite _

open _root_.RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration (
  herbrandFunction
  herbrandFunction_of_nonpos
) in
/-- The Herbrand-function sum formula for an abstract nonarchimedean depth, in the form used
to compare the subgroup Herbrand parameter with a normalized depth sum. -/
private theorem depth_herbrandFunction_add_one_eq_average
    {G : Type*} [Group G] [Finite G]
    (D : NonarchimedeanDepth G) (H : Subgroup G) [H.Normal]
    {s : ℝ} (hs : -1 ≤ s) :
    (D.depthLowerFiltration H).herbrandFunction s + 1 =
      (1 / D.depthRamificationIndex H : ℝ) *
        ∑ tau : H, truncateENatAtDVF (D.depth (tau : G)) (s + 1) :=
  (congrArg (fun z : ℝ => z + 1)
    (herbrandFunction_eq_depth_sum_of_mem
      (D.depthLowerFiltration H) (fun tau : H => D.depth (tau : G))
      (fun _ _ => Iff.rfl) hs)).trans (sub_add_cancel _ _)

private theorem truncate_min_coe_eq_of_le
    {i : ℕ∞} {m : ℕ} {r : ℝ} (hr : r ≤ m) :
    truncateENatAtDVF (min i (m : ℕ∞)) r = truncateENatAtDVF i r := by
  induction i using ENat.recTopCoe with
  | top =>
      simp only [min_top_left, truncateENatAtDVF_top,
        truncateENatAtDVF_coe]
      exact min_eq_right hr
  | coe n =>
      have hmin : min (n : ℕ∞) (m : ℕ∞) = ((min n m : ℕ) : ℕ∞) := by
        norm_cast
      rw [hmin, truncateENatAtDVF_coe, truncateENatAtDVF_coe]
      push_cast
      rw [min_assoc, min_eq_right hr]

/-- Truncating a nontrivial quotient-fibre average at the subgroup Herbrand
parameter equals the normalized sum of the truncated ambient depths. -/
private theorem min_quotientFiberAverage_eq_average_truncate
    {G : Type*} [Group G] [Fintype G]
    (D : NonarchimedeanDepth G) (H : Subgroup G) [H.Normal]
    {q : G ⧸ H} (hq : q ≠ 1) {s : ℝ} (hs : -1 ≤ s) :
    min (D.quotientFiberAverage H hq)
        ((D.depthLowerFiltration H).herbrandFunction s + 1) =
      (1 / D.depthRamificationIndex H : ℝ) *
        ∑ gamma : NonarchimedeanDepth.QuotientFiber H q,
          truncateENatAtDVF (D.depth (gamma : G)) (s + 1) := by
  classical
  obtain ⟨sigma, hsigmaq, hmax⟩ := D.exists_maximal_depth_representative H hq
  let m := D.quotientFiberDepth H hq ⟨sigma, hsigmaq⟩
  have hdepth : D.depth sigma = WithTop.some m :=
    (D.coe_quotientFiberDepth H hq ⟨sigma, hsigmaq⟩).symm
  have havg : D.quotientFiberAverage H hq - 1 =
      (D.depthLowerFiltration H).herbrandFunction ((m : ℝ) - 1) := by
    simpa [m] using
      D.quotientFiberAverage_sub_one_eq_herbrandFunction_of_maximal
        H hq hsigmaq hmax
  have he : (D.depthRamificationIndex H : ℝ) ≠ 0 := by
    exact_mod_cast
      (show 0 < Nat.card ((D.depthLowerFiltration H).lower 0) from
        Finite.card_pos).ne'
  by_cases hms : (m : ℝ) - 1 ≤ s
  · have heta :
        (D.depthLowerFiltration H).herbrandFunction ((m : ℝ) - 1) ≤
          (D.depthLowerFiltration H).herbrandFunction s :=
      (D.depthLowerFiltration H).herbrandFunction_strictMono.monotone hms
    rw [min_eq_left (by linarith [havg, heta])]
    have hpoint : ∀ gamma : NonarchimedeanDepth.QuotientFiber H q,
        truncateENatAtDVF (D.depth (gamma : G)) (s + 1) =
          (D.quotientFiberDepth H hq gamma : ℝ) := by
      intro gamma
      have hle : D.depth (gamma : G) ≤ D.depth sigma :=
        hmax gamma gamma.property
      rw [hdepth] at hle
      have hnat : D.quotientFiberDepth H hq gamma ≤ m := by
        apply WithTop.coe_le_coe.mp
        calc
          WithTop.some (D.quotientFiberDepth H hq gamma) =
              D.depth (gamma : G) :=
            D.coe_quotientFiberDepth H hq gamma
          _ ≤ WithTop.some m := hle
      have hbound :
          (D.quotientFiberDepth H hq gamma : ℝ) ≤ s + 1 :=
        (show (D.quotientFiberDepth H hq gamma : ℝ) ≤ (m : ℝ) by
          exact_mod_cast hnat) |>.trans (by linarith)
      calc
        truncateENatAtDVF (D.depth (gamma : G)) (s + 1) =
            truncateENatAtDVF
              (D.quotientFiberDepth H hq gamma : ℕ∞) (s + 1) :=
          congrArg
            (fun i : ℕ∞ => truncateENatAtDVF i (s + 1))
            (D.coe_quotientFiberDepth H hq gamma).symm
        _ = min (D.quotientFiberDepth H hq gamma : ℝ) (s + 1) :=
          truncateENatAtDVF_coe _ _
        _ = (D.quotientFiberDepth H hq gamma : ℝ) :=
          min_eq_left hbound
    rw [NonarchimedeanDepth.quotientFiberAverage]
    rw [show (∑ gamma : NonarchimedeanDepth.QuotientFiber H q,
        (D.quotientFiberDepth H hq gamma : ℝ)) =
      ∑ gamma : NonarchimedeanDepth.QuotientFiber H q,
        truncateENatAtDVF (D.depth (gamma : G)) (s + 1) by
          apply Finset.sum_congr rfl
          intro gamma _
          exact (hpoint gamma).symm]
    ring
  · have hsm : s ≤ (m : ℝ) - 1 := le_of_not_ge hms
    have heta :
        (D.depthLowerFiltration H).herbrandFunction s ≤
          (D.depthLowerFiltration H).herbrandFunction ((m : ℝ) - 1) :=
      (D.depthLowerFiltration H).herbrandFunction_strictMono.monotone hsm
    rw [min_eq_right (by linarith [havg, heta])]
    let trunc : WithTop ℕ → ℝ := fun i =>
      truncateENatAtDVF i (s + 1)
    have hsum := D.sum_depth_quotientFiber_eq_sum_min_of_maximal_representative
      H trunc
        (by
          intro gamma hgamma
          exact hmax gamma (hgamma.trans hsigmaq))
    rw [hsigmaq] at hsum
    have hr : s + 1 ≤ (m : ℝ) := by linarith
    have htrunc_min (tau : H) :
        trunc (min (D.depth (tau : G)) (D.depth sigma)) =
          trunc (D.depth (tau : G)) := by
      change truncateENatAtDVF
          (min (D.depth (tau : G)) (D.depth sigma)) (s + 1) =
        truncateENatAtDVF (D.depth (tau : G)) (s + 1)
      rw [hdepth]
      exact truncate_min_coe_eq_of_le hr
    have hsum' :
        (∑ gamma : NonarchimedeanDepth.QuotientFiber H q,
            truncateENatAtDVF (D.depth (gamma : G)) (s + 1)) =
          ∑ tau : H,
            truncateENatAtDVF (D.depth (tau : G)) (s + 1) := by
      change (∑ gamma : NonarchimedeanDepth.QuotientFiber H q,
          trunc (D.depth (gamma : G))) =
        ∑ tau : H, trunc (D.depth (tau : G))
      calc
        _ = ∑ tau : H,
            trunc (min (D.depth (tau : G)) (D.depth sigma)) := hsum
        _ = _ := by
          apply Finset.sum_congr rfl
          intro tau _
          exact htrunc_min tau
    rw [hsum']
    exact depth_herbrandFunction_add_one_eq_average D H hs

private theorem subgroupFiltration_lower_eq_depthLowerFiltration_dvf
    [Algebra.IsSeparable base.residueField target.residueField]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (n : ℕ) :
    ((lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq).subgroupFiltration H).lower n =
      ((ramificationNumberDepthOfUniqueExtension
        (base := base) (target := target) huniq).depthLowerFiltration H).lower n := by
  ext tau
  change ((tau : H) : Gal(L/K)) ∈
      lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ) ↔
    (((n + 1 : ℕ) : ℕ∞) ≤
      intrinsicRamificationNumberOfUniqueExtension
        (base := base) (target := target) huniq ((tau : H) : Gal(L/K)))
  exact mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge
    (base := base) (target := target) huniq n ((tau : H) : Gal(L/K))

private theorem fixedFieldSubextension_herbrandFunction_eq_depth_dvf
    [Algebra.IsSeparable base.residueField target.residueField]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (s : ℝ) :
    (fixedFieldSubextensionFiltration
      (lowerRamificationFiltrationOfUniqueExtension
        (base := base) (target := target) huniq) H).herbrandFunction s =
      ((ramificationNumberDepthOfUniqueExtension
        (base := base) (target := target) huniq).depthLowerFiltration H).herbrandFunction s := by
  rw [fixedFieldSubextension_herbrandFunction]
  apply
    ((lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq
        ).subgroupFiltration H).herbrandFunction_eq_of_card_lower_eq
      ((ramificationNumberDepthOfUniqueExtension
        (base := base) (target := target) huniq).depthLowerFiltration H)
  intro n
  rw [subgroupFiltration_lower_eq_depthLowerFiltration_dvf
    (base := base) (target := target) huniq H n]

private theorem card_fixedFieldSubextension_lower_eq_depth_dvf
    [Algebra.IsSeparable base.residueField target.residueField]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (n : ℕ) :
    Nat.card ((fixedFieldSubextensionFiltration
      (lowerRamificationFiltrationOfUniqueExtension
        (base := base) (target := target) huniq) H).lower n) =
      Nat.card (((ramificationNumberDepthOfUniqueExtension
        (base := base) (target := target) huniq).depthLowerFiltration H).lower n) := by
  change Nat.card
      ((((lowerRamificationFiltrationOfUniqueExtension
        (base := base) (target := target) huniq).subgroupFiltration H).transportEquiv
          (IntermediateField.subgroupEquivAlgEquiv H)).lower n) = _
  rw [AntitoneNormalSubgroupFiltration.card_lower_transportEquiv
    ((lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq).subgroupFiltration H)
    (IntermediateField.subgroupEquivAlgEquiv H) n]
  rw [subgroupFiltration_lower_eq_depthLowerFiltration_dvf
    (base := base) (target := target) huniq H n]
private theorem fixedFieldRamificationNumber_untop_eq_quotientFiberAverage
    [Algebra.IsSeparable base.residueField target.residueField]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal]
    (sigma : Gal(L/K)) (hq : QuotientGroup.mk' H sigma ≠ 1) :
    ∃ hfinite :
        fixedFieldRamificationNumber
          (base := base) (target := target) huniq H
          (IsGalois.normalAutEquivQuotient H sigma) ≠ ⊤,
      ((fixedFieldRamificationNumber
          (base := base) (target := target) huniq H
          (IsGalois.normalAutEquivQuotient H sigma)).untop hfinite : ℝ) =
        (ramificationNumberDepthOfUniqueExtension
          (base := base) (target := target) huniq).quotientFiberAverage H hq := by
  classical
  let D := ramificationNumberDepthOfUniqueExtension
    (base := base) (target := target) huniq
  let iM := fixedFieldRamificationNumber
    (base := base) (target := target) huniq H
    (IsGalois.normalAutEquivQuotient H sigma)
  let S := ∑ gamma : NonarchimedeanDepth.QuotientFiber
      H (QuotientGroup.mk' H sigma), D.quotientFiberDepth H hq gamma
  have hcoset :
      intrinsicCosetRamificationNumberSum
          (base := base) (target := target) huniq H sigma =
        (S : ℕ∞) := by
    unfold intrinsicCosetRamificationNumberSum
    calc
      (∑ tau : H,
          intrinsicRamificationNumberOfUniqueExtension
            (base := base) (target := target) huniq (sigma * tau)) =
          ∑ gamma : NonarchimedeanDepth.QuotientFiber
              H (QuotientGroup.mk' H sigma),
            (D.quotientFiberDepth H hq gamma : ℕ∞) := by
        apply Fintype.sum_equiv
          (NonarchimedeanDepth.rightCosetEquivQuotientFiber H sigma)
        intro tau
        exact (D.coe_quotientFiberDepth H hq
          ((NonarchimedeanDepth.rightCosetEquivQuotientFiber H sigma) tau)).symm
      _ = (S : ℕ∞) := by
        dsimp [S]
        norm_cast
  have hprop := ramificationIndex_nsmul_fixedFieldRamificationNumber_eq_cosetSum
    (base := base) (target := target) huniq H sigma
  rw [fixedFieldRamificationIndex_eq_card_depthLowerFiltration_zero
    (base := base) (target := target) huniq H, hcoset] at hprop
  change D.depthRamificationIndex H • iM = (S : ℕ∞) at hprop
  have hfinite : iM ≠ ⊤ := by
    intro htop
    have hcontra := hprop
    rw [htop] at hcontra
    have hpos : D.depthRamificationIndex H ≠ 0 :=
      (show 0 < Nat.card ((D.depthLowerFiltration H).lower 0) from
        Finite.card_pos).ne'
    simp only [nsmul_eq_mul, ne_eq, Nat.cast_eq_zero, hpos, not_false_eq_true, ENat.mul_top,
      ENat.top_ne_natCast] at hcontra
  refine ⟨hfinite, ?_⟩
  let m := iM.untop hfinite
  have hiM : (m : ℕ∞) = iM := WithTop.coe_untop iM hfinite
  rw [← hiM] at hprop
  have hnat : D.depthRamificationIndex H * m = S := by
    have hcast : ((D.depthRamificationIndex H * m : ℕ) : ℕ∞) = (S : ℕ∞) := by
      simpa [nsmul_eq_mul] using hprop
    exact_mod_cast hcast
  change (m : ℝ) = D.quotientFiberAverage H hq
  rw [NonarchimedeanDepth.quotientFiberAverage]
  change (m : ℝ) =
    (∑ gamma : NonarchimedeanDepth.QuotientFiber
      H (QuotientGroup.mk' H sigma),
      (D.quotientFiberDepth H hq gamma : ℝ)) /
        D.depthRamificationIndex H
  rw [show (∑ gamma : NonarchimedeanDepth.QuotientFiber
      H (QuotientGroup.mk' H sigma),
      (D.quotientFiberDepth H hq gamma : ℝ)) = (S : ℝ) by
        exact_mod_cast rfl]
  rw [← hnat]
  have he : (D.depthRamificationIndex H : ℝ) ≠ 0 := by
    exact_mod_cast
      (show 0 < Nat.card ((D.depthLowerFiltration H).lower 0) from
        Finite.card_pos).ne'
  field_simp
  norm_num [Nat.cast_mul, mul_comm]

/-- The Herbrand quotient theorem over the stated discretely valued field hypotheses
hypotheses.  The image of the ambient lower group is the lower group of the
actual fixed extension at the subgroup Herbrand parameter. -/
theorem lowerRamificationGroup_quotient
    [Algebra.IsSeparable base.residueField target.residueField]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (s : ℝ) :
    Subgroup.map (QuotientGroup.mk' H)
        (lowerRamificationGroup
          (base := base) (target := target) huniq s) =
      Subgroup.comap (IsGalois.normalAutEquivQuotient H).toMonoidHom
        (fixedFieldLowerRamificationGroup
          (base := base) (target := target) huniq H
          ((fixedFieldSubextensionFiltration
            (lowerRamificationFiltrationOfUniqueExtension
              (base := base) (target := target) huniq) H).herbrandFunction s)) := by
  classical
  let D := ramificationNumberDepthOfUniqueExtension
    (base := base) (target := target) huniq
  let F := lowerRamificationFiltrationOfUniqueExtension
    (base := base) (target := target) huniq
  have hetaSub (r : ℝ) :
      (fixedFieldSubextensionFiltration F H).herbrandFunction r =
        (D.depthLowerFiltration H).herbrandFunction r := by
    rw [fixedFieldSubextension_herbrandFunction]
    apply (F.subgroupFiltration H).herbrandFunction_eq_of_card_lower_eq
      (D.depthLowerFiltration H)
    intro n
    have hlevel :
        (F.subgroupFiltration H).lower n =
          (D.depthLowerFiltration H).lower n := by
      ext tau
      change ((tau : H) : Gal(L/K)) ∈
          lowerRamificationGroup
            (base := base) (target := target) huniq (n : ℝ) ↔
        (((n + 1 : ℕ) : ℕ∞) ≤
          intrinsicRamificationNumberOfUniqueExtension
            (base := base) (target := target) huniq ((tau : H) : Gal(L/K)))
      exact mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge
        (base := base) (target := target) huniq n ((tau : H) : Gal(L/K))
    rw [hlevel]
  ext q
  by_cases hq : q = 1
  · subst q
    exact iff_of_true (Subgroup.one_mem _) (Subgroup.one_mem _)
  · obtain ⟨sigma, hsigmaq, hmax⟩ :=
      D.exists_maximal_depth_representative H hq
    subst q
    have hsigmaq :
        QuotientGroup.mk' H sigma = QuotientGroup.mk' H sigma := rfl
    let m := D.quotientFiberDepth H hq ⟨sigma, hsigmaq⟩
    have hdepth : (m : ℕ∞) = D.depth sigma :=
      D.coe_quotientFiberDepth H hq ⟨sigma, hsigmaq⟩
    have hleft :
        QuotientGroup.mk' H sigma ∈
            Subgroup.map (QuotientGroup.mk' H)
              (lowerRamificationGroup
                (base := base) (target := target) huniq s) ↔
          realRamificationExponent s ≤ m := by
      constructor
      · rintro ⟨gamma, hgamma, hgammaq⟩
        have hgammaDepth :
            (realRamificationExponent s : ℕ∞) ≤ D.depth gamma := by
          change (realRamificationExponent s : ℕ∞) ≤
            intrinsicRamificationNumberOfUniqueExtension
              (base := base) (target := target) huniq gamma
          exact (mem_lowerRamificationGroup_iff_ramificationNumber_dvf
            (base := base) (target := target) huniq s gamma).1 hgamma
        have hle : D.depth gamma ≤ D.depth sigma :=
          hmax gamma hgammaq
        have : (realRamificationExponent s : ℕ∞) ≤ (m : ℕ∞) := by
          rw [hdepth]
          exact hgammaDepth.trans hle
        exact_mod_cast this
      · intro hm
        refine ⟨sigma, ?_, hsigmaq⟩
        apply (mem_lowerRamificationGroup_iff_ramificationNumber_dvf
          (base := base) (target := target) huniq s sigma).2
        change (realRamificationExponent s : ℕ∞) ≤ D.depth sigma
        rw [← hdepth]
        exact_mod_cast hm
    obtain ⟨hfinite, havg⟩ :=
      fixedFieldRamificationNumber_untop_eq_quotientFiberAverage
        (base := base) (target := target) huniq H sigma hq
    have hright :
        QuotientGroup.mk' H sigma ∈
            Subgroup.comap (IsGalois.normalAutEquivQuotient H).toMonoidHom
              (fixedFieldLowerRamificationGroup
                (base := base) (target := target) huniq H
                ((fixedFieldSubextensionFiltration F H).herbrandFunction s)) ↔
          s ≤ (m : ℝ) - 1 := by
      simp only [Subgroup.mem_comap]
      change IsGalois.normalAutEquivQuotient H sigma ∈
          fixedFieldLowerRamificationGroup
            (base := base) (target := target) huniq H
            ((fixedFieldSubextensionFiltration F H).herbrandFunction s) ↔ _
      rw [mem_fixedFieldLowerRamificationGroup_iff_ramificationNumber]
      let iM := fixedFieldRamificationNumber
        (base := base) (target := target) huniq H
        (IsGalois.normalAutEquivQuotient H sigma)
      let k := iM.untop hfinite
      have hcoe : (k : ℕ∞) = iM := WithTop.coe_untop iM hfinite
      change (realRamificationExponent
          ((fixedFieldSubextensionFiltration F H).herbrandFunction s) : ℕ∞) ≤
        iM ↔ _
      rw [← hcoe, ENat.natCast_le_natCast]
      rw [realRamificationExponent_le_iff_add_one_le_dvf]
      rw [havg, hetaSub]
      have havgMax :=
        D.quotientFiberAverage_sub_one_eq_herbrandFunction_of_maximal
          H hq hsigmaq hmax
      change (D.depthLowerFiltration H).herbrandFunction s + 1 ≤
          D.quotientFiberAverage H hq ↔ s ≤ (m : ℝ) - 1
      rw [show
        (D.depthLowerFiltration H).herbrandFunction s + 1 ≤
              D.quotientFiberAverage H hq ↔
            (D.depthLowerFiltration H).herbrandFunction s ≤
              D.quotientFiberAverage H hq - 1 by
        constructor <;> intro h <;> linarith]
      rw [havgMax]
      exact (D.depthLowerFiltration H).herbrandFunction_strictMono.le_iff_le
    rw [hleft, hright]
    rw [realRamificationExponent_le_iff_add_one_le_dvf]
    constructor <;> intro h <;> linarith



/-- The quotient-filtration comparison over the stated discretely valued field hypotheses
hypotheses: Herbrand eta is transitive in the actual fixed-field tower. -/
private theorem herbrandFunction_trans_of_neg_one_le
    [Algebra.IsSeparable base.residueField target.residueField]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal]
    {s : ℝ} (hs : -1 ≤ s) :
    herbrandFunctionOfUniqueExtension
        (base := base) (target := target) huniq s =
      fixedFieldHerbrandFunction
        (base := base) (target := target) huniq H
        ((fixedFieldSubextensionFiltration
          (lowerRamificationFiltrationOfUniqueExtension
            (base := base) (target := target) huniq) H).herbrandFunction s) := by
  classical
  let : Fintype Gal(L/K) := Fintype.ofFinite _
  let : Fintype (Gal(L/K) ⧸ H) := Fintype.ofFinite _
  let F := lowerRamificationFiltrationOfUniqueExtension
    (base := base) (target := target) huniq
  let D := ramificationNumberDepthOfUniqueExtension
    (base := base) (target := target) huniq
  let t := (fixedFieldSubextensionFiltration F H).herbrandFunction s
  let e0 := Nat.card (F.lower 0)
  let e1 := Nat.card ((fixedFieldLowerRamificationFiltration
    (base := base) (target := target) huniq H).lower 0)
  let e2 := D.depthRamificationIndex H
  have ht : -1 ≤ t :=
    ((fixedFieldSubextensionFiltration F H).herbrandFunction_mem_Ici_neg_one_iff).2 hs
  have heta2 : (D.depthLowerFiltration H).herbrandFunction s = t := by
    simpa [F, D, t] using
      (fixedFieldSubextension_herbrandFunction_eq_depth_dvf
        (base := base) (target := target) huniq H s).symm
  have hcard2 :
      Nat.card ((fixedFieldSubextensionFiltration F H).lower 0) = e2 := by
    simpa [F, D, e2, NonarchimedeanDepth.depthRamificationIndex] using
      card_fixedFieldSubextension_lower_eq_depth_dvf
        (base := base) (target := target) huniq H 0
  have hquot0 :
      (fixedFieldQuotientImageFiltration F H).lower 0 =
        (fixedFieldLowerRamificationFiltration
          (base := base) (target := target) huniq H).lower 0 := by
    change
      (F.quotientImageTransport H
        (IsGalois.normalAutEquivQuotient H)).lower 0 = _
    apply (F.quotientImageTransport_lower_eq_iff H
      (IsGalois.normalAutEquivQuotient H) 0 _).2
    simpa [F] using
      lowerRamificationGroup_quotient
        (base := base) (target := target) huniq H 0
  have hfactor :=
    card_fixedFieldSubextension_mul_card_fixedFieldQuotientImage F H 0
  rw [hcard2, hquot0] at hfactor
  have hetower : e0 = e1 * e2 := by
    simpa [e0, e1, Nat.mul_comm] using hfactor.symm
  have he0 : (e0 : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < e0 by
      dsimp [e0]
      exact Finite.card_pos).ne'
  have he1 : (e1 : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < e1 by
      dsimp [e1]
      exact Finite.card_pos).ne'
  have he2 : (e2 : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < e2 by
      dsimp [e2]
      exact Finite.card_pos).ne'
  have hpoint : ∀ q : Gal(L/K) ⧸ H,
      truncateENatAtDVF
          (fixedFieldRamificationNumber
            (base := base) (target := target) huniq H
            (IsGalois.normalAutEquivQuotient H q)) (t + 1) =
        (1 / e2 : ℝ) *
          ∑ gamma : NonarchimedeanDepth.QuotientFiber H q,
            truncateENatAtDVF (D.depth (gamma : Gal(L/K))) (s + 1) := by
    intro q
    by_cases hq : q = 1
    · subst q
      rw [map_one]
      have hone :
          fixedFieldRamificationNumber
              (base := base) (target := target) huniq H 1 = ⊤ := by
        rw [ENat.eq_top_iff_forall_ge]
        intro m
        cases m with
        | zero => exact bot_le
        | succ n =>
            rw [← mem_fixedFieldLowerRamificationGroup_nat_iff
              (base := base) (target := target) huniq H n 1]
            exact Subgroup.one_mem _
      rw [hone, truncateENatAtDVF_top, ← heta2]
      change (D.depthLowerFiltration H).herbrandFunction s + 1 =
        (1 / D.depthRamificationIndex H : ℝ) *
          ∑ gamma : NonarchimedeanDepth.QuotientFiber H 1,
            truncateENatAtDVF (D.depth (gamma : Gal(L/K))) (s + 1)
      rw [depth_herbrandFunction_add_one_eq_average D H hs]
      congr 1
      have hsumOne :
          (∑ tau : H,
              truncateENatAtDVF
                (D.depth ((1 : Gal(L/K)) * (tau : Gal(L/K)))) (s + 1)) =
            ∑ gamma : NonarchimedeanDepth.QuotientFiber H
                (QuotientGroup.mk' H (1 : Gal(L/K))),
              truncateENatAtDVF
                (D.depth (gamma : Gal(L/K))) (s + 1) :=
        (NonarchimedeanDepth.sum_quotientFiber_eq_sum_subgroup H
          (fun sigma => truncateENatAtDVF (D.depth sigma) (s + 1))
          (1 : Gal(L/K))).symm
      convert hsumOne using 1
      · simp only [one_mul]
      · rfl
    · obtain ⟨sigma, rfl⟩ := QuotientGroup.mk'_surjective H q
      obtain ⟨hfinite, havg⟩ :=
        fixedFieldRamificationNumber_untop_eq_quotientFiberAverage
          (base := base) (target := target) huniq H sigma hq
      rw [← WithTop.coe_untop
        (fixedFieldRamificationNumber
          (base := base) (target := target) huniq H
          (IsGalois.normalAutEquivQuotient H (QuotientGroup.mk' H sigma)))
        hfinite]
      change min
          ((fixedFieldRamificationNumber
            (base := base) (target := target) huniq H
            (IsGalois.normalAutEquivQuotient H
              (sigma : Gal(L/K) ⧸ H))).untop hfinite : ℝ) (t + 1) = _
      rw [havg, ← heta2]
      change min (D.quotientFiberAverage H hq)
          ((D.depthLowerFiltration H).herbrandFunction s + 1) =
        (1 / D.depthRamificationIndex H : ℝ) *
          ∑ gamma : NonarchimedeanDepth.QuotientFiber
              H (QuotientGroup.mk' H sigma),
            truncateENatAtDVF (D.depth (gamma : Gal(L/K))) (s + 1)
      exact min_quotientFiberAverage_eq_average_truncate D H hq hs
  have hsum :
      (∑ alpha : Gal((fixedFieldDVF (K := K) H)/K),
          truncateENatAtDVF
            (fixedFieldRamificationNumber
              (base := base) (target := target) huniq H alpha) (t + 1)) =
        (1 / e2 : ℝ) *
          ∑ sigma : Gal(L/K),
            truncateENatAtDVF (D.depth sigma) (s + 1) := by
    calc
      _ = ∑ q : Gal(L/K) ⧸ H,
          truncateENatAtDVF
            (fixedFieldRamificationNumber
              (base := base) (target := target) huniq H
              (IsGalois.normalAutEquivQuotient H q)) (t + 1) :=
        (Equiv.sum_comp (IsGalois.normalAutEquivQuotient H).toEquiv _).symm
      _ = ∑ q : Gal(L/K) ⧸ H,
          (1 / e2 : ℝ) *
            ∑ gamma : NonarchimedeanDepth.QuotientFiber H q,
              truncateENatAtDVF (D.depth (gamma : Gal(L/K))) (s + 1) := by
        apply Finset.sum_congr rfl
        intro q _
        exact hpoint q
      _ = (1 / e2 : ℝ) *
          ∑ q : Gal(L/K) ⧸ H,
            ∑ gamma : NonarchimedeanDepth.QuotientFiber H q,
              truncateENatAtDVF (D.depth (gamma : Gal(L/K))) (s + 1) := by
        rw [Finset.mul_sum]
      _ = _ := by
        congr 1
        exact NonarchimedeanDepth.sum_quotientFiber H
          (fun sigma => truncateENatAtDVF (D.depth sigma) (s + 1))
  have h0 := herbrandFunctionOfUniqueExtension_eq_intrinsicRamificationNumber_sum
    (base := base) (target := target) huniq hs
  have h1 := fixedField_herbrandFunction_formula_dvf
    (base := base) (target := target) huniq H ht
  change herbrandFunctionOfUniqueExtension
      (base := base) (target := target) huniq s =
    fixedFieldHerbrandFunction
      (base := base) (target := target) huniq H t
  rw [h0, h1, hsum]
  change (1 / (e0 : ℝ)) *
      (∑ sigma : Gal(L/K),
        truncateENatAtDVF (D.depth sigma) (s + 1)) - 1 =
    (1 / (e1 : ℝ)) *
      ((1 / (e2 : ℝ)) *
        ∑ sigma : Gal(L/K),
          truncateENatAtDVF (D.depth sigma) (s + 1)) - 1
  rw [hetower]
  push_cast
  field_simp


open _root_.RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration (
  herbrandFunction
  herbrandFunction_of_nonpos
) in
/-- States the theorem `herbrandFunction_trans`. -/
theorem herbrandFunction_trans
    [Algebra.IsSeparable base.residueField target.residueField]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (s : ℝ) :
    herbrandFunctionOfUniqueExtension
        (base := base) (target := target) huniq s =
      fixedFieldHerbrandFunction
        (base := base) (target := target) huniq H
        ((fixedFieldSubextensionFiltration
          (lowerRamificationFiltrationOfUniqueExtension
            (base := base) (target := target) huniq) H).herbrandFunction s) := by
  by_cases hs : -1 ≤ s
  · exact herbrandFunction_trans_of_neg_one_le
      (base := base) (target := target) huniq H hs
  · have hs0 : s ≤ 0 := by linarith
    let F := lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq
    let Q := fixedFieldLowerRamificationFiltration
      (base := base) (target := target) huniq H
    let S := fixedFieldSubextensionFiltration F H
    change (herbrandFunction F) s = Q.herbrandFunction (S.herbrandFunction s)
    rw [(herbrandFunction_of_nonpos F) hs0,
      S.herbrandFunction_of_nonpos hs0,
      Q.herbrandFunction_of_nonpos hs0]

open _root_.RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration (
  herbrandFunction
  herbrandFunction_inverseHerbrandFunction
  herbrandFunction_strictMono
  inverseHerbrandFunction
) in
/-- The quotient-filtration comparison over the stated discretely valued field hypotheses
hypotheses: inverse Herbrand functions compose in reverse tower order. -/
theorem inverseHerbrandFunction_trans
    [Algebra.IsSeparable base.residueField target.residueField]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (t : ℝ) :
    inverseHerbrandFunctionOfUniqueExtension
        (base := base) (target := target) huniq t =
      (fixedFieldSubextensionFiltration
        (lowerRamificationFiltrationOfUniqueExtension
          (base := base) (target := target) huniq) H).inverseHerbrandFunction
        (fixedFieldInverseHerbrandFunction
          (base := base) (target := target) huniq H t) := by
  let F := lowerRamificationFiltrationOfUniqueExtension
    (base := base) (target := target) huniq
  let Q := fixedFieldLowerRamificationFiltration
    (base := base) (target := target) huniq H
  let S := fixedFieldSubextensionFiltration F H
  have heta : ∀ s : ℝ,
      (herbrandFunction F) s = Q.herbrandFunction (S.herbrandFunction s) := by
    intro s
    simpa [F, Q, S, fixedFieldHerbrandFunction] using
      herbrandFunction_trans
        (base := base) (target := target) huniq H s
  change (inverseHerbrandFunction F) t = S.inverseHerbrandFunction (Q.inverseHerbrandFunction t)
  apply (herbrandFunction_strictMono F).injective
  rw [(herbrandFunction_inverseHerbrandFunction F)]
  rw [heta]
  rw [S.herbrandFunction_inverseHerbrandFunction,
    Q.herbrandFunction_inverseHerbrandFunction]

/-- The tower-filtration comparison over the stated discretely valued field hypotheses
hypotheses: upper numbering is invariant under a Galois quotient. -/
theorem upperRamificationGroup_quotient
    [Algebra.IsSeparable base.residueField target.residueField]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] (t : ℝ) :
    Subgroup.map (QuotientGroup.mk' H)
        (upperRamificationGroupOfUniqueExtension
          (base := base) (target := target) huniq t) =
      Subgroup.comap (IsGalois.normalAutEquivQuotient H).toMonoidHom
        (fixedFieldUpperRamificationGroup
          (base := base) (target := target) huniq H t) := by
  unfold upperRamificationGroupOfUniqueExtension
  unfold fixedFieldUpperRamificationGroup
  have h107 := lowerRamificationGroup_quotient
    (base := base) (target := target) huniq H
    (inverseHerbrandFunctionOfUniqueExtension
      (base := base) (target := target) huniq t)
  have hparam :
      (fixedFieldSubextensionFiltration
        (lowerRamificationFiltrationOfUniqueExtension
          (base := base) (target := target) huniq) H).herbrandFunction
        (inverseHerbrandFunctionOfUniqueExtension
          (base := base) (target := target) huniq t) =
        fixedFieldInverseHerbrandFunction
          (base := base) (target := target) huniq H t := by
    rw [inverseHerbrandFunction_trans
      (base := base) (target := target) huniq H t]
    exact
      (fixedFieldSubextensionFiltration
        (lowerRamificationFiltrationOfUniqueExtension
          (base := base) (target := target) huniq) H).herbrandFunction_inverseHerbrandFunction _
  rw [hparam] at h107
  exact h107
end Higher
end RamificationTheory.HilbertRamification
