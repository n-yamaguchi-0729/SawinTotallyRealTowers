/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldLocalData
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.IntrinsicAbsoluteData

/-!
# Intrinsic-to-ambient base equivalences

This module compares the intrinsic absolute Galois base of a finite extension with its
realization as a fixing subgroup in an ambient separable closure.
-/



@[expose] public section

universe u v

noncomputable section

namespace LocalClassFieldTheory

universe u₁ u₂

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

/-- The fixing subgroup of the image of a finite extension embedded in
`SeparableClosure K` has finite index in the ambient base-field subgroup. -/
theorem ambientEmbeddedAbsoluteQuotientFinite
    (K : Type u) (F : Type v) [Field K] [Field F]
    [Algebra K F] [FiniteDimensional K F]
    (i : F →ₐ[K] SeparableClosure K) :
    let H₀ :=
      closedFixingSubgroup K (SeparableClosure K)
        (AlgHom.fieldRange i)
    Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
  intro H₀
  let : FiniteDimensional K (AlgHom.fieldRange i) :=
    (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional
  let G := Gal(SeparableClosure K / K)
  let Bases := { B : ClosedSubgroup G //
    H₀.toSubgroup ≤ B.toSubgroup }
  let Bfix : Bases :=
    ⟨closedFixingSubgroup K (SeparableClosure K)
        (⊥ : IntermediateField K (SeparableClosure K)),
      fixingSubgroupLeBase K (SeparableClosure K)
        (AlgHom.fieldRange i)⟩
  let Bbase : Bases :=
    ⟨baseField G, le_baseField H₀⟩
  let Q : Bases → Type u := fun B =>
    B.val.toSubgroup ⧸ extensionSubgroup B.val H₀ B.property
  have hBase : Bfix = Bbase := by
    apply Subtype.ext
    exact closedFixingSubgroup_bot_eq_baseField
      K (SeparableClosure K)
  let : Finite (Q Bfix) := by
    change Finite
      ((closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup ⧸
        extensionSubgroup
          (closedFixingSubgroup K (SeparableClosure K)
            (⊥ : IntermediateField K (SeparableClosure K)))
          H₀
          (fixingSubgroupLeBase K (SeparableClosure K)
            (AlgHom.fieldRange i)))
    infer_instance
  change Finite (Q Bbase)
  exact Finite.of_equiv (Q Bfix)
    (Equiv.cast (congrArg Q hBase))

/-- On the intrinsic base, the normalized degree from the local residue datum
agrees with the local residue degree of the underlying automorphism. -/
theorem intrinsicBase_normalizedDegree_eq_localResidueDegree
    (F : Type u₁) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (τ : (intrinsicAbstractBase F).toSubgroup) :
    (localResidueDatum F).normalizedDegree
        ((intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) τ =
      localResidueDegree F τ.val := by
  apply Multiplicative.ext
  have h :=
    (localResidueDatum F).residueDegree_nsmul_normalizedDegree
      ((intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
        (localResidueDatum F)) τ
  rw [show
      (((intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
        (localResidueDatum F)).residueDegree : ℕ) = 1 by
    exact intrinsicFiniteAbstractBase_residueDegree_eq_one F] at h
  simpa [localResidueDatum] using h

/-- Transport along a separable-closure equivalence identifies the intrinsic
normalized degree over a finite fixed field with the ambient normalized degree. -/
theorem intrinsicBase_normalizedDegree_eq_ambientFixedField
    (K : Type u₁) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K/K)) :
    let F := abstractFixedField K (SeparableClosure K) H.field
    let : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (τ : (intrinsicAbstractBase F).toSubgroup),
    letI : FiniteDimensional K F :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : NontriviallyNormedField F :=
      finiteExtensionSpectralNormedField K F
    letI : ValuativeRel F :=
      finiteExtensionSpectralValuativeRel K F
    letI : IsNonarchimedeanLocalField F :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K F
    (localResidueDatum F).normalizedDegree
        ((intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
          (localResidueDatum F)) τ =
      (localResidueDatum K).normalizedDegree
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        ((abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H.field).symm
            (AlgEquiv.autCongr e τ.val)) := by
  intro F reusedStructure2 e τ
  let : FiniteDimensional K F :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  let : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField K F
  let : ValuativeRel F :=
    finiteExtensionSpectralValuativeRel K F
  let : IsNonarchimedeanLocalField F :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K F
  rw [intrinsicBase_normalizedDegree_eq_localResidueDegree F τ]
  exact
    localResidueDegree_eq_normalizedDegree_abstractFixedFieldEquiv
      K H e τ.val

/-- A separable-closure equivalence identifies the intrinsic base subgroup of a
finite fixed field with its defining subgroup in the ambient Galois group. -/
noncomputable def intrinsicBaseEquivAmbientFixedField
    (K : Type u) [Field K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K/K)) :
    let F := abstractFixedField K (SeparableClosure K) H.field
    let : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    (e : SeparableClosure F ≃ₐ[F] SeparableClosure K) →
      (intrinsicAbstractBase F).toSubgroup ≃*
        H.field.toSubgroup := by
  intro F reusedStructure2 e
  let φ :
      Gal(SeparableClosure F / F) ≃*
        H.field.toSubgroup :=
    (AlgEquiv.autCongr e).trans
      (abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H.field).symm
  exact (intrinsicAbstractBaseEquivAbsolute F).trans φ

/-- On underlying automorphisms, the intrinsic-to-ambient fixed-field
equivalence is conjugation followed by the standard fixed-field subgroup equivalence. -/
@[simp]
theorem intrinsicBaseEquivAmbientFixedField_apply_val
    (K : Type u) [Field K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K/K)) :
    let F := abstractFixedField K (SeparableClosure K) H.field
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (τ : (intrinsicAbstractBase F).toSubgroup),
      (intrinsicBaseEquivAmbientFixedField K H e τ).val =
        ((AlgEquiv.autCongr e).trans
          (abstractSubgroupEquivGaloisGroup
            K (SeparableClosure K) H.field).symm) τ.val := by
  dsimp only
  rintro e τ
  rfl

/-- Conjugation by a semilinear field equivalence identifies the two automorphism groups. -/
def semilinearAutEquiv
    {F : Type v} {F₀ : Type u} {Ω : Type u₁} {Ω₀ : Type u₂}
    [Field F] [Field F₀] [Field Ω] [Field Ω₀] [Algebra F Ω] [Algebra F₀ Ω₀]
    (phi : F ≃+* F₀) (c : Ω ≃+* Ω₀)
    (hc : ∀ x, c (algebraMap F Ω x) = algebraMap F₀ Ω₀ (phi x)) :
    Gal(Ω / F) ≃* Gal(Ω₀ / F₀) where
    toFun := fun sigma =>
      AlgEquiv.ofCommutes (e := c.symm.trans (sigma.toRingEquiv.trans c))
        (semilinearConjugate_commutes phi c hc sigma)
    invFun := fun tau =>
      AlgEquiv.ofCommutes (e := c.trans (tau.toRingEquiv.trans c.symm)) fun x => by
        change c.symm (tau (c
          (algebraMap F Ω x))) =
            algebraMap F Ω x
        rw [hc, tau.commutes]
        apply c.injective
        rw [c.apply_symm_apply, hc]
    left_inv := fun sigma => by
      apply AlgEquiv.ext
      intro x
      change c.symm
          (c (sigma (c.symm (c x)))) = sigma x
      rw [c.symm_apply_apply, c.symm_apply_apply]
    right_inv := fun tau => by
      apply AlgEquiv.ext
      intro x
      change c
          (c.symm (tau (c (c.symm x)))) = tau x
      rw [c.apply_symm_apply, c.apply_symm_apply]
    map_mul' := fun sigma tau => by
      apply AlgEquiv.ext
      intro x
      change c (sigma (tau (c.symm x))) =
        c (sigma (c.symm (c (tau (c.symm x)))))
      rw [c.symm_apply_apply]

/-- For an embedded finite separable extension, transport through a
separable-closure equivalence identifies its intrinsic base subgroup with the
ambient subgroup fixing the embedding's field range. -/
noncomputable def
    intrinsicBaseEquivAmbientEmbeddedField
    (K : Type u) (F : Type v) [Field K] [Field F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (i : F →ₐ[K] SeparableClosure K) :
    let : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    let : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    (e : SeparableClosure F ≃ₐ[F] SeparableClosure K) →
      (intrinsicAbstractBase F).toSubgroup ≃*
        (closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)).toSubgroup := by
  intro intrinsicClosureAlgebra embeddedClosureAlgebra e
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let F₀ :=
    abstractFixedField K (SeparableClosure K) H₀
  have hfixed :
      F₀ = AlgHom.fieldRange i :=
    InfiniteGalois.fixedField_fixingSubgroup
      (AlgHom.fieldRange i)
  let phiAlg : F ≃ₐ[K] F₀ :=
    (i.equivFieldRange).trans
      (IntermediateField.equivOfEq hfixed.symm)
  let phi : F ≃+* F₀ := phiAlg.toRingEquiv
  exact (intrinsicAbstractBaseEquivAbsolute F).trans
    ((semilinearAutEquiv phi e.toRingEquiv (fun x => e.commutes x)).trans
      (abstractSubgroupEquivGaloisGroup K (SeparableClosure K) H₀).symm)

/-- The intrinsic-to-ambient equivalence is the fixed-field subgroup element
obtained by conjugating the intrinsic automorphism through the chosen
separable-closure equivalence. -/
theorem
    intrinsicBaseEquivAmbientEmbeddedField_apply
    (K : Type u) (F : Type v) [Field K] [Field F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (i : F →ₐ[K] SeparableClosure K) :
    let : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    let : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (tau : (intrinsicAbstractBase F).toSubgroup),
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      let hHabsolute : Finite
          ((baseField
            Gal(SeparableClosure K / K)).toSubgroup ⧸
            extensionSubgroup
              (baseField Gal(SeparableClosure K / K))
              H₀ (le_baseField H₀)) := by
        exact ambientEmbeddedAbsoluteQuotientFinite K F i
      let _H : FiniteAbstractField
          Gal(SeparableClosure K / K) :=
        ⟨H₀, hHabsolute⟩
      let F₀ :=
        abstractFixedField K (SeparableClosure K) H₀
      let hfixed :
          F₀ = AlgHom.fieldRange i :=
        InfiniteGalois.fixedField_fixingSubgroup
          (AlgHom.fieldRange i)
      let phi : F ≃+* F₀ :=
        ((i.equivFieldRange).trans
          (IntermediateField.equivOfEq hfixed.symm)).toRingEquiv
      let rho : Gal(SeparableClosure K / F₀) :=
        AlgEquiv.ofCommutes
          (e := e.toRingEquiv.symm.trans (tau.val.toRingEquiv.trans e.toRingEquiv))
          (semilinearConjugate_commutes phi e.toRingEquiv (fun x => e.commutes x) tau.val)
      intrinsicBaseEquivAmbientEmbeddedField K F i e tau =
        (abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H₀).symm rho := by
  intro _ _ e tau
  rfl

/-- The embedded-field base equivalence acts on the ambient separable closure
by conjugating the intrinsic automorphism through the chosen equivalence. -/
theorem
    intrinsicBaseEquivAmbientEmbeddedField_apply_val
    (K : Type u) (F : Type v) [Field K] [Field F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (i : F →ₐ[K] SeparableClosure K) :
    let : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    let : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (tau : (intrinsicAbstractBase F).toSubgroup)
      (x : SeparableClosure K),
      (intrinsicBaseEquivAmbientEmbeddedField
        K F i e tau).val.toEquiv x =
        e (tau.val (e.symm x)) := by
  intro intrinsicClosureAlgebra embeddedClosureAlgebra e tau x
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
    exact ambientEmbeddedAbsoluteQuotientFinite K F i
  let H : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨H₀, hHabsolute⟩
  let F₀ :=
    abstractFixedField K (SeparableClosure K) H₀
  have hfixed :
      F₀ = AlgHom.fieldRange i :=
    InfiniteGalois.fixedField_fixingSubgroup
      (AlgHom.fieldRange i)
  let phi : F ≃+* F₀ :=
    ((i.equivFieldRange).trans
      (IntermediateField.equivOfEq hfixed.symm)).toRingEquiv
  let rho : Gal(SeparableClosure K / F₀) :=
    AlgEquiv.ofCommutes
      (e := e.toRingEquiv.symm.trans (tau.val.toRingEquiv.trans e.toRingEquiv))
      (semilinearConjugate_commutes phi e.toRingEquiv (fun x => e.commutes x) tau.val)
  have happly :=
    intrinsicBaseEquivAmbientEmbeddedField_apply
      K F i e tau
  dsimp only at happly
  rw [happly]
  calc
    ((abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H₀).symm rho).val.toEquiv x =
        abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H₀
          ((abstractSubgroupEquivGaloisGroup
            K (SeparableClosure K) H₀).symm rho) x := rfl
    _ = rho x := by
      rw [(abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H₀).apply_symm_apply]
    _ = e (tau.val (e.symm x)) := rfl

/-- The embedded-field base equivalence preserves normalized degree between
the intrinsic local residue datum and the ambient finite abstract field. -/
theorem
    intrinsicBase_normalizedDegree_eq_ambientEmbeddedField
    (K : Type u₁) (F : Type u₂)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    (i : F →ₐ[K] SeparableClosure K) :
    let : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    let : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (tau : (intrinsicAbstractBase F).toSubgroup),
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      let hHabsolute : Finite
          ((baseField
            Gal(SeparableClosure K / K)).toSubgroup ⧸
            extensionSubgroup
              (baseField Gal(SeparableClosure K / K))
              H₀ (le_baseField H₀)) := by
        exact ambientEmbeddedAbsoluteQuotientFinite K F i
      let H : FiniteAbstractField
          Gal(SeparableClosure K / K) :=
        ⟨H₀, hHabsolute⟩
      (localResidueDatum F).normalizedDegree
          ((intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
            (localResidueDatum F)) tau =
        (localResidueDatum K).normalizedDegree
          (H.toFiniteResidueAbstractField (localResidueDatum K))
          (intrinsicBaseEquivAmbientEmbeddedField K F i e tau) := by
  intro intrinsicClosureAlgebra embeddedClosureAlgebra e tau H₀ hHabsolute H
  rw [intrinsicBase_normalizedDegree_eq_localResidueDegree F tau]
  have hdegree :=
    localResidueDegree_eq_normalizedDegree_finiteExtensionEquiv
      K F i e tau.val
  have hpsi :=
    intrinsicBaseEquivAmbientEmbeddedField_apply
      K F i e tau
  dsimp only at hdegree hpsi
  rw [hpsi]
  exact hdegree

end LocalClassFieldTheory
