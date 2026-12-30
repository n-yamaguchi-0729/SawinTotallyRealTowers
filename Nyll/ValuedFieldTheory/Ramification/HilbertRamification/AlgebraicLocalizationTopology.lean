/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionField
public import Mathlib.FieldTheory.Galois.Profinite
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion

/-!
# Topological decomposition--localization comparison

The algebraic localization comparison is algebraically a `MulEquiv`.  This file establishes its
finite-support continuity input: fixing one element of the algebraic localization only requires
fixing finitely many elements of the original algebraic extension.
-/

@[expose] public section

noncomputable section

namespace ClassFieldTower.Martinet.Shafarevich

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open scoped Topology

universe u v

section GeneralLocalization

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
variable [IsGalois K L]
variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
variable (w : AbsoluteValueExtension vK L)

local instance generalLocalizationBaseAlgebra : Algebra K w.val.Completion :=
  AbsoluteValue.extensionCompletionAlgebra (K := K) w.val

local instance generalLocalizationBaseSMul : SMul K w.val.Completion :=
  (AbsoluteValue.extensionCompletionAlgebra (K := K) w.val).toSMul

local instance generalLocalizationCompletionAlgebra :
    Algebra vK.Completion w.val.Completion :=
  AbsoluteValue.completionAlgebra vK w.val w.property

/-- The algebraic localization used by the decomposition-group comparison. -/
abbrev localization :=
  AbsoluteValue.algebraicLocalization vK w.val w.property

omit [IsGalois K L] in
/-- The action on any one algebraic-localization element is controlled by finitely many elements
of the original algebraic extension.  This is the pointwise source for continuity of the
decomposition--localization comparison in the Krull topologies. -/
theorem algebraicLocalization_fixing_finite_support
    (z : localization vK w) :
    ∃ S : Finset L, ∀ σ : absoluteValueDecompositionGroup K w.val,
      (∀ x ∈ S, (σ.val : L ≃ₐ[K] L) x = x) →
        decompositionGroupToLocalization vK hvK w σ z = z := by
  let E : IntermediateField vK.Completion w.val.Completion :=
    IntermediateField.adjoin vK.Completion
      (Set.range (AbsoluteValue.toCompletion w.val))
  change E at z
  classical
  refine IntermediateField.adjoin_induction
      (F := vK.Completion)
      (motive := fun y (hy : y ∈ E) ↦
        ∃ S : Finset L, ∀ σ : absoluteValueDecompositionGroup K w.val,
          (∀ x ∈ S, (σ.val : L ≃ₐ[K] L) x = x) →
            decompositionGroupToLocalization vK hvK w σ ⟨y, hy⟩ = ⟨y, hy⟩)
      (s := Set.range (AbsoluteValue.toCompletion w.val))
      (x := (z : w.val.Completion)) ?_ ?_ ?_ ?_ ?_ z.property
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    refine ⟨{x}, fun σ hσ ↦ ?_⟩
    change decompositionGroupToLocalization vK hvK w σ
      (AbsoluteValue.toAlgebraicLocalization vK w.val w.property x) = _
    rw [decompositionGroupToLocalization_toLocalization]
    exact congrArg (AbsoluteValue.toAlgebraicLocalization vK w.val w.property)
      (hσ x (Finset.mem_singleton_self x))
  · intro y
    refine ⟨∅, fun σ _ ↦ ?_⟩
    exact (decompositionGroupToLocalization vK hvK w σ).commutes y
  · intro x y hx hy
    rintro ⟨Sx, hSx⟩ ⟨Sy, hSy⟩
    refine ⟨Sx ∪ Sy, fun σ hσ ↦ ?_⟩
    change decompositionGroupToLocalization vK hvK w σ
      (⟨x, hx⟩ + ⟨y, hy⟩) = ⟨x, hx⟩ + ⟨y, hy⟩
    rw [map_add, hSx σ (fun a ha ↦ hσ a (Finset.mem_union_left Sy ha)),
      hSy σ (fun a ha ↦ hσ a (Finset.mem_union_right Sx ha))]
  · intro x hx
    rintro ⟨S, hS⟩
    refine ⟨S, fun σ hσ ↦ ?_⟩
    change decompositionGroupToLocalization vK hvK w σ
      (⟨x, hx⟩⁻¹) = ⟨x, hx⟩⁻¹
    rw [map_inv₀, hS σ hσ]
  · intro x y hx hy
    rintro ⟨Sx, hSx⟩ ⟨Sy, hSy⟩
    refine ⟨Sx ∪ Sy, fun σ hσ ↦ ?_⟩
    change decompositionGroupToLocalization vK hvK w σ
      (⟨x, hx⟩ * ⟨y, hy⟩) = ⟨x, hx⟩ * ⟨y, hy⟩
    rw [map_mul, hSx σ (fun a ha ↦ hσ a (Finset.mem_union_left Sy ha)),
      hSy σ (fun a ha ↦ hσ a (Finset.mem_union_right Sx ha))]

/-- The algebraic decomposition--localization comparison as a monoid homomorphism. -/
noncomputable def decompositionGroupToAlgebraicLocalizationMonoidHom :
    absoluteValueDecompositionGroup K w.val →*
      (localization vK w ≃ₐ[vK.Completion] localization vK w) :=
  (decompositionGroupEquivAlgebraicLocalizationAut vK hvK w).toMonoidHom

private theorem algEquiv_fix_of_fin_generates
    {F A : Type*} [Field F] [Field A] [Algebra F A]
    (E : IntermediateField F A) {n : ℕ} (b : Fin n → E)
    (hb : Submodule.span F (Set.range b) = ⊤)
    (sigma : A ≃ₐ[F] A)
    (hsigma : ∀ i, sigma (b i : A) = b i) (z : E) :
    sigma (z : A) = z := by
  have hlinear :
      sigma.toLinearEquiv.toLinearMap.comp E.val.toLinearMap =
        E.val.toLinearMap :=
    LinearMap.ext_on_range hb fun i ↦ hsigma i
  exact DFunLike.congr_fun hlinear z

private theorem absoluteValueDecompositionGroup_fixing_finset_mem_nhds
    (S : Finset L) :
    {sigma : absoluteValueDecompositionGroup K w.val |
      ∀ x ∈ S, (sigma.val : L ≃ₐ[K] L) x = x} ∈ 𝓝 1 := by
  classical
  apply mem_nhds_iff.mpr
  refine ⟨⋂ x : S,
      (Subtype.val : absoluteValueDecompositionGroup K w.val → Gal(L / K)) ⁻¹'
        (MulAction.stabilizer Gal(L / K) x.val : Set Gal(L / K)), ?_, ?_⟩
  · intro sigma hsigma x hx
    exact Set.mem_iInter.mp hsigma ⟨x, hx⟩
  · refine ⟨isOpen_iInter_of_finite fun x ↦ ?_, ?_⟩
    · exact (stabilizer_isOpen_of_isIntegral (K := K) x.val).preimage
        continuous_subtypeVal
    · exact Set.mem_iInter.mpr fun _ ↦ rfl

/-- The subgroup of the decomposition group fixing one algebraic-localization element. -/
noncomputable def algebraicLocalizationStabilizerSubgroup
    (z : localization vK w) :
    Subgroup (absoluteValueDecompositionGroup K w.val) :=
  (MulAction.stabilizer
    (localization vK w ≃ₐ[vK.Completion] localization vK w) z).comap
      (decompositionGroupToAlgebraicLocalizationMonoidHom vK hvK w)

@[simp] theorem mem_algebraicLocalizationStabilizerSubgroup_iff
    (z : localization vK w) (sigma : absoluteValueDecompositionGroup K w.val) :
    sigma ∈ algebraicLocalizationStabilizerSubgroup vK hvK w z ↔
      decompositionGroupToAlgebraicLocalizationMonoidHom vK hvK w sigma z = z :=
  Iff.rfl

/-- The stabilizer of one algebraic-localization element has open preimage in the decomposition
group. -/
theorem decompositionGroupToAlgebraicLocalization_stabilizer_isOpen
    (z : localization vK w) :
    IsOpen (algebraicLocalizationStabilizerSubgroup vK hvK w z :
      Set (absoluteValueDecompositionGroup K w.val)) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  rcases algebraicLocalization_fixing_finite_support vK hvK w z with ⟨S, hS⟩
  exact Filter.mem_of_superset
    (absoluteValueDecompositionGroup_fixing_finset_mem_nhds vK w S) fun sigma hsigma ↦
      (mem_algebraicLocalizationStabilizerSubgroup_iff vK hvK w z sigma).2
        (hS sigma hsigma)

/-- The preimage of a finite-stage fixing subgroup is a neighborhood of the identity in the
decomposition group. -/
theorem decompositionGroupToAlgebraicLocalization_fixingSubgroup_mem_nhds
    (E : IntermediateField vK.Completion (localization vK w))
    [FiniteDimensional vK.Completion E] :
    {sigma : absoluteValueDecompositionGroup K w.val |
        decompositionGroupToAlgebraicLocalizationMonoidHom vK hvK w sigma ∈
          E.fixingSubgroup} ∈ 𝓝 1 := by
  let phi := decompositionGroupToAlgebraicLocalizationMonoidHom vK hvK w
  rcases Module.Finite.exists_fin (R := vK.Completion) (M := E) with
    ⟨n, b, hb⟩
  apply mem_nhds_iff.mpr
  refine ⟨⋂ i, (algebraicLocalizationStabilizerSubgroup
      vK hvK w (b i : localization vK w) :
        Set (absoluteValueDecompositionGroup K w.val)), ?_, ?_⟩
  · intro sigma hsigma
    change phi sigma ∈ E.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact algEquiv_fix_of_fin_generates E b hb (phi sigma)
      (fun i ↦ (mem_algebraicLocalizationStabilizerSubgroup_iff
        vK hvK w (b i : localization vK w) sigma).1
          (Set.mem_iInter.mp hsigma i)) ⟨z, hz⟩
  · refine ⟨isOpen_iInter_of_finite fun i ↦ ?_, ?_⟩
    · exact decompositionGroupToAlgebraicLocalization_stabilizer_isOpen
        vK hvK w (b i : localization vK w)
    · exact Set.mem_iInter.mpr fun i ↦
        (algebraicLocalizationStabilizerSubgroup vK hvK w
          (b i : localization vK w)).one_mem

/-- The decomposition--localization comparison is continuous for the two Krull topologies. -/
theorem decompositionGroupToAlgebraicLocalization_continuous :
    Continuous (decompositionGroupEquivAlgebraicLocalizationAut vK hvK w) := by
  let _ : Algebra.IsAlgebraic vK.Completion (localization vK w) :=
    AbsoluteValue.algebraicLocalization_isAlgebraic vK w.val w.property
  let phi := decompositionGroupToAlgebraicLocalizationMonoidHom vK hvK w
  change Continuous phi
  apply continuous_of_continuousAt_one phi
  rw [ContinuousAt, MonoidHom.map_one, Filter.Tendsto]
  intro U hU
  rw [Filter.mem_map]
  rcases (krullTopology_mem_nhds_one_iff
      vK.Completion (localization vK w) U).1 hU with ⟨E, hE, hEU⟩
  let : FiniteDimensional vK.Completion E := hE
  exact Filter.mem_of_superset
    (decompositionGroupToAlgebraicLocalization_fixingSubgroup_mem_nhds
      vK hvK w E) fun sigma hsigma ↦ hEU hsigma

/-- The decomposition group and the algebraic-localization Galois group are canonically
isomorphic as topological groups. -/
noncomputable def decompositionGroupContinuousMulEquivAlgebraicLocalizationAut :
    absoluteValueDecompositionGroup K w.val ≃ₜ*
      (localization vK w ≃ₐ[vK.Completion] localization vK w) := by
  letI : Algebra.IsAlgebraic vK.Completion (localization vK w) :=
    AbsoluteValue.algebraicLocalization_isAlgebraic vK w.val w.property
  letI : T2Space (localization vK w ≃ₐ[vK.Completion] localization vK w) :=
    krullTopology_t2
  letI : CompactSpace (absoluteValueDecompositionGroup K w.val) :=
    isCompact_iff_compactSpace.mp
      (absoluteValueDecompositionGroup_isClosed K w.val).isCompact
  let h := Continuous.homeoOfEquivCompactToT2
    (f := (decompositionGroupEquivAlgebraicLocalizationAut vK hvK w).toEquiv)
    (decompositionGroupToAlgebraicLocalization_continuous vK hvK w)
  exact
    { toMulEquiv := decompositionGroupEquivAlgebraicLocalizationAut vK hvK w
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }

end GeneralLocalization

end ClassFieldTower.Martinet.Shafarevich
