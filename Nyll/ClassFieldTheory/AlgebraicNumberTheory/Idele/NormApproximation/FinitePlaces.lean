/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.FinitePlaceModel

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Approximation
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.CompMulEquiv
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Algebra
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Generator
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.HerbrandEquiv
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Finite
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Cardinality.H0
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Cardinality.HMinusOne
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Cardinality.Trivial
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Cardinality.Quotient
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.TopologicalReciprocity
public import Nyll.ValuedFieldTheory.Valuation.Completion.ExtensionFactorClassification
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Basic
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldLocalization
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Completion

/-!
# Weak approximation for actual local norm quotients

For a finite Galois extension `L / K` and a finite set `S` of finite
places of `K`, this file chooses an actual extension of every `v ∈ S`,
forms the corresponding algebraic localization `L_w / K_v`, and
transports its local norm subgroup to mathlib's concrete adic
completion.  These transported norm subgroups are open.  Multiplicative
weak approximation therefore gives a surjection

`Kˣ → ∏ v ∈ S, K_vˣ / N(L_wˣ)`.

All choices are made from the extension theorem for absolute values;
none of the local conclusions is included as input data.
-/



@[expose] public section

open scoped NumberField NNReal
open NumberField IsDedekindDomain

noncomputable section

open LocalClassFieldTheory


open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory
open LocalFieldTheory

universe u v

variable {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The chosen extension of the `v`-adic absolute value to `L`.
The embedding is supplied by algebraic closedness of the completion's
algebraic closure. -/
noncomputable def chosenFinitePlaceExtension
    (v : HeightOneSpectrum (𝓞 K)) :
    AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L :=
  pullbackAbsoluteValueExtension
    (NumberField.HeightOneSpectrum.adicAbv K v)
    (RayClass.adicAbv_isNontrivial v)
    IsAlgClosed.lift

/-- The chosen actual localization `L_w` above the finite place `v`. -/
abbrev ChosenFinitePlaceLocalizedCompletion
    (v : HeightOneSpectrum (𝓞 K)) :=
  LocalizedCompletion
    (NumberField.HeightOneSpectrum.adicAbv K v)
    (chosenFinitePlaceExtension (L := L) v)

/-- The concrete local norm subgroup at `v`.  It is first formed in the
absolute-value completion model and then transported to the adic
completion used by the idele library. -/
noncomputable def chosenFinitePlaceLocalNormSubgroup
    (v : HeightOneSpectrum (𝓞 K)) :
    Subgroup (v.adicCompletion K)ˣ := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  letI hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.val
  letI : SMul K w.val.Completion := hK.toSMul
  letI : Algebra vK.Completion w.val.Completion :=
    AbsoluteValue.completionAlgebra vK w.val w.property
  let E := LocalizedCompletion vK w
  let e :
      vK.Completionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  exact
    (localNormSubgroup vK.Completion E).map
      e.toMonoidHom

/-- The local norm subgroup transported to the actual finite idele
coordinate is open. -/
theorem chosenFinitePlaceLocalNormSubgroup_isOpen
    (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen
      (chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v :
        Set (v.adicCompletion K)ˣ) := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.val
  let : SMul K w.val.Completion := hK.toSMul
  let : Algebra vK.Completion w.val.Completion :=
    AbsoluteValue.completionAlgebra vK w.val w.property
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let E := LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    localizedCompletionModuleFinite vK hvK w
  let : IsGalois vK.Completion E :=
    HilbertRamification.algebraicLocalization_isGalois vK w
  let : NontriviallyNormedField vK.Completion :=
    absoluteValueExtension_completionNontriviallyNormedField
      vK hvK
  let : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (finitePlaceCompletionBaseMap_isometry v)
  let : IsUltrametricDist vK.Completion :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (AbsoluteValue.completionAbsoluteValue_isNonarchimedean
        vK
        (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv
          K v))
  let : Valued vK.Completion ℝ≥0 :=
    NormedField.toValued
  let vC : Valuation vK.Completion ℝ≥0 := Valued.v
  let : vC.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation
        (K := vK.Completion)).IsNontrivial)
  let : ValuativeRel vK.Completion :=
    ValuativeRel.ofValuation vC
  let : vC.Compatible :=
    Valuation.Compatible.ofValuation vC
  let : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vC).2
      inferInstance
  let : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  let : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let e :
      vK.Completionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  have hN :
      IsOpen
        (localNormSubgroup vK.Completion E :
          Set vK.Completionˣ) :=
    LocalClassFieldTheory.localNormSubgroup_isOpen
      vK.Completion E
  change IsOpen
    (e '' (localNormSubgroup vK.Completion E :
      Set vK.Completionˣ))
  exact e.isOpenMap _ hN

/-- The actual local norm quotient in the concrete finite-place
completion used by ideles. -/
abbrev ChosenFinitePlaceNormQuotient
    (v : HeightOneSpectrum (𝓞 K)) :=
  (v.adicCompletion K)ˣ ⧸
    chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v

/-- The same local quotient in the absolute-value completion and
`LocalizedCompletion` model used by local class field theory. -/
noncomputable def ChosenFinitePlaceIntrinsicNormQuotient
    (v : HeightOneSpectrum (𝓞 K)) : Type u := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.val
  let : SMul K w.val.Completion := hK.toSMul
  let : Algebra vK.Completion w.val.Completion :=
    AbsoluteValue.completionAlgebra vK w.val w.property
  exact
    NormQuotient vK.Completion
      (LocalizedCompletion vK w)

noncomputable instance
    chosenFinitePlaceIntrinsicNormQuotientCommGroup
    (v : HeightOneSpectrum (𝓞 K)) :
    CommGroup
      (ChosenFinitePlaceIntrinsicNormQuotient
        (K := K) (L := L) v) := by
  unfold ChosenFinitePlaceIntrinsicNormQuotient
  infer_instance

/-- Comparison between the intrinsic local-class-field norm quotient
and the concrete quotient occurring in the finite idele coordinate. -/
noncomputable def chosenFinitePlaceNormQuotientEquiv
    (v : HeightOneSpectrum (𝓞 K)) :
    ChosenFinitePlaceIntrinsicNormQuotient
        (K := K) (L := L) v ≃*
      ChosenFinitePlaceNormQuotient
        (K := K) (L := L) v := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.val
  let : SMul K w.val.Completion := hK.toSMul
  let : Algebra vK.Completion w.val.Completion :=
    AbsoluteValue.completionAlgebra vK w.val w.property
  let E := LocalizedCompletion vK w
  let e :
      vK.Completionˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  let N := localNormSubgroup vK.Completion E
  have heq :
      N.map e.toMonoidHom =
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v :=
    rfl
  exact
    (normQuotientConcreteEquiv vK.Completion E).trans
      (QuotientGroup.congr N
        (chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v)
        e heq)

omit [FiniteDimensional K L] in
@[simp]
theorem chosenFinitePlaceNormQuotientEquiv_normClass
    (v : HeightOneSpectrum (𝓞 K))
    (x :
      (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ) :
    let vK :=
      NumberField.HeightOneSpectrum.adicAbv K v
    let w := chosenFinitePlaceExtension (L := L) v
    let hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.val
    let : SMul K w.val.Completion := hK.toSMul
    let : Algebra vK.Completion w.val.Completion :=
      AbsoluteValue.completionAlgebra vK w.val w.property
    chosenFinitePlaceNormQuotientEquiv
        (K := K) (L := L) v
        (normClass vK.Completion
          (LocalizedCompletion vK w) x) =
      QuotientGroup.mk'
        (chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v)
        (finitePlaceCompletionUnitsContinuousMulEquiv v x) := by
  intro vK w hK sharedOwner4 sharedOwner5
  rfl

/-- Product comparison over a finite set of places. -/
noncomputable def chosenFinitePlaceNormQuotientFamilyEquiv
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (∀ v : ↥S,
        ChosenFinitePlaceIntrinsicNormQuotient
          (K := K) (L := L) v.val) ≃*
      (∀ v : ↥S,
        ChosenFinitePlaceNormQuotient
          (K := K) (L := L) v.val) :=
  MulEquiv.piCongrRight fun v ↦
    chosenFinitePlaceNormQuotientEquiv
      (K := K) (L := L) v.val

/-- The diagonal map from global units to the chosen finite family of
actual local norm quotients. -/
noncomputable def principalLocalNormQuotientMap
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Kˣ →*
      (∀ v : ↥S,
        ChosenFinitePlaceNormQuotient
          (K := K) (L := L) v.val) :=
  IdeleGroup.principalLocalQuotientMap S
    (fun v ↦ chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v.val)

omit [FiniteDimensional K L] in
@[simp]
theorem principalLocalNormQuotientMap_apply
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Kˣ) (v : ↥S) :
    principalLocalNormQuotientMap
        (K := K) (L := L) S x v =
      QuotientGroup.mk'
        (chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v.val)
        ((IdeleGroup.finiteCoordinates (IdeleGroup.principalIdele K x)) v.val) :=
  rfl

/-- Actual multiplicative local norm approximation: every prescribed
finite family of classes modulo `N(L_wˣ)` is represented by one global
element of `Kˣ`. -/
theorem principalLocalNormQuotientMap_surjective
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective
      (principalLocalNormQuotientMap
        (K := K) (L := L) S) :=
  IdeleGroup.principalLocalQuotientMap_surjective
    S
    (fun v ↦ chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v.val)
    (fun v ↦
      chosenFinitePlaceLocalNormSubgroup_isOpen
        (K := K) (L := L) v.val)

/-- The same diagonal approximation map with target written directly as
a product of `LocalFieldTheory.NormQuotient`s. -/
noncomputable def principalIntrinsicLocalNormQuotientMap
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Kˣ →*
      (∀ v : ↥S,
        ChosenFinitePlaceIntrinsicNormQuotient
          (K := K) (L := L) v.val) :=
  (chosenFinitePlaceNormQuotientFamilyEquiv
    (K := K) (L := L) S).symm.toMonoidHom.comp
      (principalLocalNormQuotientMap
        (K := K) (L := L) S)

/-- Surjectivity in the intrinsic `NormQuotient` model. -/
theorem principalIntrinsicLocalNormQuotientMap_surjective
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective
      (principalIntrinsicLocalNormQuotientMap
        (K := K) (L := L) S) := by
  intro q
  let E :=
    chosenFinitePlaceNormQuotientFamilyEquiv
      (K := K) (L := L) S
  obtain ⟨x, hx⟩ :=
    principalLocalNormQuotientMap_surjective
      (K := K) (L := L) S (E q)
  refine ⟨x, ?_⟩
  change E.symm
      (principalLocalNormQuotientMap
        (K := K) (L := L) S x) = q
  rw [hx, E.symm_apply_apply]

omit [FiniteDimensional K L] in
/-- Kernel membership has the expected simultaneous local-norm
description. -/
theorem mem_ker_principalLocalNormQuotientMap_iff
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Kˣ) :
    x ∈
        (principalLocalNormQuotientMap
          (K := K) (L := L) S).ker ↔
      ∀ v : ↥S,
        (IdeleGroup.finiteCoordinates (IdeleGroup.principalIdele K x)) v.val ∈
          chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v.val := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx v
    exact
      (QuotientGroup.eq_one_iff _).mp
        (congrFun hx v)
  · intro hx
    funext v
    exact
      (QuotientGroup.eq_one_iff _).mpr
        (hx v)

omit [FiniteDimensional K L] in
/-- The kernel is the intersection of the pullbacks of the actual local
norm subgroups. -/
theorem principalLocalNormQuotientMap_ker
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (principalLocalNormQuotientMap
      (K := K) (L := L) S).ker =
      ⨅ v : ↥S,
        (chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v.val).comap
          ((IdeleGroup.finiteComponent v.val).comp
            (IdeleGroup.principalIdele K)) := by
  ext x
  rw [mem_ker_principalLocalNormQuotientMap_iff]
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  rfl
