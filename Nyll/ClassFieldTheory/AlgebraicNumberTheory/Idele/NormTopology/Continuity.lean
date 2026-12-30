/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.NormUnitsBaseChange
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.FinitePlaceModel

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Topology
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleNormComponents
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.NormLocalOrder
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralTensorSupport.IdeleSupport
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralTensorSupport.Localization
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.CompletionIntegers
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralTensorSupport.Lattice
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralTensorSupport.FinitePlaceCompletion
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralTensorSupport.LocalTensorDecomposition
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormContinuity
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.IdealMap
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Topology
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.ArchimedeanNormQuotient
public import Nyll.ValuedFieldTheory.LocalField.NormUnits

/-!
# Continuity of the global idele norm

The norm on ideles in a finite number-field extension is continuous. The
proof works first on the open chart with integral finite components and then
uses the topological-group structure to obtain continuity everywhere.
-/



@[expose] public section

open scoped BigOperators NumberField

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

open AlgebraicNumberTheory.Valuations

universe u v w

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

/-- A concrete finite-place local norm carries concrete integer units to
concrete integer units. -/
theorem finitePlace_normUnits_mem_integerUnits
    (v₀ : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v₀})
    (z : (W.val.adicCompletionIntegers L).units) :
    let _ : Algebra (v₀.adicCompletion K) (W.val.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
    LocalFieldTheory.normUnits
        (v₀.adicCompletion K) (W.val.adicCompletion L)
        ((W.val.adicCompletionIntegers L).units.subtype z) ∈
      (v₀.adicCompletionIntegers K).units := by
  intro completionAlgebra
  apply
    (FiniteIdeleGroup.localOrder_eq_zero_iff v₀
      (LocalFieldTheory.normUnits
        (v₀.adicCompletion K) (W.val.adicCompletion L)
        ((W.val.adicCompletionIntegers L).units.subtype z))).mp
  rw [FiniteIdeleGroup.localOrder_normUnits]
  rw [(FiniteIdeleGroup.localOrder_eq_zero_iff W.val
    ((W.val.adicCompletionIntegers L).units.subtype z)).mpr z.property]
  exact mul_zero _

omit [FiniteDimensional K L] in
private theorem finitePlace_normUnits_continuous
    (v₀ : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v₀}) :
    let _ : Algebra (v₀.adicCompletion K) (W.val.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
    Continuous
      (LocalFieldTheory.normUnits
        (v₀.adicCompletion K) (W.val.adicCompletion L)) := by
  intro completionAlgebra
  let : IsScalarTower
      K (v₀.adicCompletion K) (W.val.adicCompletion L) :=
    finitePlaceAdicCompletionMap_isScalarTower K L v₀ W
  let : ContinuousSMul
      (v₀.adicCompletion K) (W.val.adicCompletion L) :=
    continuousSMul_of_algebraMap _ _ (by
      change Continuous (finitePlaceAdicCompletionMap K L v₀ W)
      exact finitePlaceAdicCompletionMap_continuous K L v₀ W)
  let : NontriviallyNormedField (v₀.adicCompletion K) :=
    NontriviallyNormedField.ofNormNeOne (by
      obtain ⟨ϖ, hϖ⟩ :=
        IsDiscreteValuationRing.exists_irreducible
          (v₀.adicCompletionIntegers K)
      refine ⟨(ϖ : v₀.adicCompletion K), ?_, ?_⟩
      · intro h
        exact hϖ.ne_zero (Subtype.ext h)
      · exact ne_of_lt (RayClass.local_irreducible_norm_lt_one v₀ hϖ))
  exact
    LocalFieldTheory.normUnits_continuous_of_finiteDimensional
      (v₀.adicCompletion K) (W.val.adicCompletion L)

/-- The product of all finite local norms on the integral finite components. -/
private noncomputable def integralFiniteNormComponents
    (a :
      InfiniteIdeleGroup L ×
        (∀ W : HeightOneSpectrum (𝓞 L),
          (W.adicCompletionIntegers L).units)) :
    ∀ v₀ : HeightOneSpectrum (𝓞 K),
      (v₀.adicCompletionIntegers K).units :=
  fun v₀ => by
    classical
    let vK := HeightOneSpectrum.adicAbv K v₀
    let hvK0 : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v₀
    let eAbove :=
      finitePlaceExtensionEquivAbove
        (K := K) (L := L) v₀
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK0
    letI : Fintype {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v₀} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
    letI : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v₀},
        Algebra (v₀.adicCompletion K) (W.val.adicCompletion L) :=
      fun W =>
        (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
    refine
      ⟨∏ W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v₀},
        LocalFieldTheory.normUnits
          (v₀.adicCompletion K) (W.val.adicCompletion L)
          ((W.val.adicCompletionIntegers L).units.subtype (a.2 W.val)), ?_⟩
    exact
      Subgroup.prod_mem
        (v₀.adicCompletionIntegers K).units
        (t := Finset.univ)
        (f := fun W : {W : HeightOneSpectrum (𝓞 L) //
            _root_.finitePlaceBelow (K := K) W = v₀} =>
          LocalFieldTheory.normUnits
            (v₀.adicCompletion K) (W.val.adicCompletion L)
            ((W.val.adicCompletionIntegers L).units.subtype (a.2 W.val)))
        (fun W _ =>
          finitePlace_normUnits_mem_integerUnits
            (K := K) (L := L) v₀ W (a.2 W.val))

/-- The finite local norm product is continuous on the integral-idele chart. -/
private theorem integralFiniteNormComponents_continuous :
    Continuous (integralFiniteNormComponents K L) := by
  rw [continuous_pi_iff]
  intro v₀
  apply continuous_induced_rng.mpr
  classical
  let vK := HeightOneSpectrum.adicAbv K v₀
  let hvK0 : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v₀
  let eAbove :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v₀
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK0
  let : Fintype {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v₀} :=
    Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
  let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v₀},
      Algebra (v₀.adicCompletion K) (W.val.adicCompletion L) :=
    fun W =>
      (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
  apply continuous_finsetProd Finset.univ
  intro W _
  exact
    (finitePlace_normUnits_continuous
      (K := K) (L := L) v₀ W).comp
      (continuous_subtypeVal.comp
        ((continuous_apply W.val).comp continuous_snd))

/-- The product of the archimedean local norms on the integral-idele chart. -/
private noncomputable def integralInfiniteNormComponents
    (a :
      InfiniteIdeleGroup L ×
        (∀ W : HeightOneSpectrum (𝓞 L),
          (W.adicCompletionIntegers L).units)) :
    ∀ v₀ : InfinitePlace K, v₀.Completionˣ :=
  fun v₀ => by
    classical
    letI : ∀ W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v₀},
        W.val.val.LiesOver v₀.val :=
      fun W =>
        ⟨congrArg (fun q : InfinitePlace K => q.val) W.property⟩
    letI : ∀ W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v₀},
        Algebra v₀.Completion W.val.Completion :=
      fun W =>
        AbsoluteValue.Completion.algebraOfLiesOver v₀.val W.val.val
    exact
      ∏ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v₀},
        LocalFieldTheory.normUnits
          v₀.Completion W.val.Completion
          (ContinuousMulEquiv.piUnits a.1 W.val)

omit [NumberField L] in
private theorem infinitePlace_normUnits_continuous_of_complex
    (v₀ : InfinitePlace K)
    (W : {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v₀}) (hvComplex : v₀.IsComplex) :
    let : W.val.val.LiesOver v₀.val :=
      ⟨congrArg (fun q : InfinitePlace K => q.val) W.property⟩
    let : Algebra v₀.Completion W.val.Completion :=
      AbsoluteValue.Completion.algebraOfLiesOver v₀.val W.val.val
    Continuous
      (LocalFieldTheory.normUnits v₀.Completion W.val.Completion) := by
  intro sharedOwner1 sharedOwner2
  have hWComplex : W.val.IsComplex :=
    InfinitePlace.LiesOver.isComplex_of_isComplex_under W.val hvComplex
  let eBase :=
    InfinitePlace.Completion.ringEquivComplexOfIsComplex hvComplex
  let eBaseUnits : v₀.Completionˣ ≃* ℂˣ :=
    Units.mapEquiv eBase.toMulEquiv
  have hBaseUnitsContinuous : Continuous eBaseUnits.symm := by
    change Continuous (Units.map eBase.symm.toMonoidHom)
    simpa only [eBase] using
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        hvComplex).symm.continuous.units_map _
  rcases
      InfinitePlace.LiesOver.embedding_comp_eq_or_conjugate_embedding_comp_eq
        W.val v₀ with hEmbedding | hConjugate
  · let eExtension :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex
    let eExtensionUnits : W.val.Completionˣ ≃* ℂˣ :=
      Units.mapEquiv eExtension.toMulEquiv
    let :
        NumberField.ComplexEmbedding.LiesOver W.val.embedding v₀.embedding :=
      ⟨hEmbedding⟩
    let :
        NumberField.ComplexEmbedding.LiesOver
          (InfinitePlace.Completion.extensionEmbedding W.val)
          (InfinitePlace.Completion.extensionEmbedding v₀) :=
      InfinitePlace.Completion.liesOver_extensionEmbedding W.val v₀
    have hCompatible :
        RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
          RingHom.comp eExtension.toRingHom
            (algebraMap v₀.Completion W.val.Completion) := by
      ext z
      change
        InfinitePlace.Completion.extensionEmbedding v₀ z =
          InfinitePlace.Completion.extensionEmbedding W.val
            ((algebraMap v₀.Completion W.val.Completion) z)
      exact
        (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
          W.val (v := v₀)).symm
    have hExtensionUnitsContinuous : Continuous eExtensionUnits := by
      change Continuous (Units.map eExtension.toMonoidHom)
      refine
        ((InfinitePlace.Completion.isometryEquivComplexOfIsComplex hWComplex).continuous.units_map
          _).congr ?_
      intro x
      apply Units.ext
      rfl
    have hNormEq :
        (fun x : W.val.Completionˣ =>
          LocalFieldTheory.normUnits v₀.Completion W.val.Completion x) =
          fun x =>
            eBaseUnits.symm
              (LocalFieldTheory.normUnits ℂ ℂ (eExtensionUnits x)) := by
      funext x
      apply eBaseUnits.injective
      calc
        eBaseUnits (LocalFieldTheory.normUnits v₀.Completion W.val.Completion x) =
            LocalFieldTheory.normUnits ℂ ℂ (eExtensionUnits x) := by
          simpa only [eBaseUnits, eExtensionUnits] using
            (LocalFieldTheory.normUnits_map_ringEquiv
              eBase eExtension hCompatible x)
        _ = eBaseUnits
            (eBaseUnits.symm
              (LocalFieldTheory.normUnits ℂ ℂ (eExtensionUnits x))) := by
          exact (eBaseUnits.apply_symm_apply _).symm
    change Continuous (fun x : W.val.Completionˣ =>
      LocalFieldTheory.normUnits v₀.Completion W.val.Completion x)
    rw [hNormEq]
    exact hBaseUnitsContinuous.comp
      ((LocalFieldTheory.normUnits_continuous_of_finiteDimensional ℂ ℂ).comp
        hExtensionUnitsContinuous)
  · let eExtension :=
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex).trans
        (starRingAut (R := ℂ))
    let eExtensionUnits : W.val.Completionˣ ≃* ℂˣ :=
      Units.mapEquiv eExtension.toMulEquiv
    let :
        NumberField.ComplexEmbedding.LiesOver
          (ComplexEmbedding.conjugate W.val.embedding) v₀.embedding :=
      ⟨hConjugate⟩
    let :
        NumberField.ComplexEmbedding.LiesOver
          (ComplexEmbedding.conjugate
            (InfinitePlace.Completion.extensionEmbedding W.val))
          (InfinitePlace.Completion.extensionEmbedding v₀) :=
      InfinitePlace.Completion.liesOver_conjugate_extensionEmbedding W.val v₀
    have hCompatible :
        RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
          RingHom.comp eExtension.toRingHom
            (algebraMap v₀.Completion W.val.Completion) := by
      ext z
      exact (InfinitePlace.Completion.liesOver_extensionEmbedding_apply W.val (v := v₀)
        (φ := ComplexEmbedding.conjugate (InfinitePlace.Completion.extensionEmbedding W.val))
        (x := z)).symm
    have hExtensionContinuous : Continuous eExtension := by
      refine
        (InfinitePlace.Completion.isometry_extensionEmbedding W.val).continuous.star.congr ?_
      intro x
      change
        star (InfinitePlace.Completion.extensionEmbedding W.val x) =
          star (InfinitePlace.Completion.extensionEmbedding W.val x)
      rfl
    have hExtensionUnitsContinuous : Continuous eExtensionUnits := by
      change Continuous (Units.map eExtension.toMonoidHom)
      exact hExtensionContinuous.units_map _
    have hNormEq :
        (fun x : W.val.Completionˣ =>
          LocalFieldTheory.normUnits v₀.Completion W.val.Completion x) =
          fun x =>
            eBaseUnits.symm
              (LocalFieldTheory.normUnits ℂ ℂ (eExtensionUnits x)) := by
      funext x
      apply eBaseUnits.injective
      calc
        eBaseUnits (LocalFieldTheory.normUnits v₀.Completion W.val.Completion x) =
            LocalFieldTheory.normUnits ℂ ℂ (eExtensionUnits x) := by
          simpa only [eBaseUnits, eExtensionUnits] using
            (LocalFieldTheory.normUnits_map_ringEquiv
              eBase eExtension hCompatible x)
        _ = eBaseUnits
            (eBaseUnits.symm
              (LocalFieldTheory.normUnits ℂ ℂ (eExtensionUnits x))) := by
          exact (eBaseUnits.apply_symm_apply _).symm
    change Continuous (fun x : W.val.Completionˣ =>
      LocalFieldTheory.normUnits v₀.Completion W.val.Completion x)
    rw [hNormEq]
    exact hBaseUnitsContinuous.comp
      ((LocalFieldTheory.normUnits_continuous_of_finiteDimensional ℂ ℂ).comp
        hExtensionUnitsContinuous)

omit [NumberField L] in
/-- A norm between completions at infinite places is continuous. -/
private theorem infinitePlace_normUnits_continuous
    (v₀ : InfinitePlace K)
    (W : {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v₀}) :
    let : W.val.val.LiesOver v₀.val :=
      ⟨congrArg (fun q : InfinitePlace K => q.val) W.property⟩
    let : Algebra v₀.Completion W.val.Completion :=
      AbsoluteValue.Completion.algebraOfLiesOver v₀.val W.val.val
    Continuous
      (LocalFieldTheory.normUnits v₀.Completion W.val.Completion) := by
  intro sharedOwner1 sharedOwner2
  rcases v₀.isReal_or_isComplex with hvReal | hvComplex
  · rcases W.val.isReal_or_isComplex with hWReal | hWComplex
    · let eBase :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hvReal
      let eExtension :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hWReal
      let eBaseUnits : v₀.Completionˣ ≃* ℝˣ :=
        Units.mapEquiv eBase.toMulEquiv
      let eExtensionUnits : W.val.Completionˣ ≃* ℝˣ :=
        Units.mapEquiv eExtension.toMulEquiv
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W.val)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
          W.val hvReal
      have hCompatible :
          RingHom.comp (algebraMap ℝ ℝ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.val.Completion) := by
        ext z
        change
          InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hvReal z =
            InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hWReal ((algebraMap v₀.Completion W.val.Completion) z)
        apply Complex.ofReal_injective
        simpa only [
          InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply] using
          (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
            W.val (v := v₀)).symm
      have hBaseUnitsContinuous : Continuous eBaseUnits.symm := by
        change Continuous (Units.map eBase.symm.toMonoidHom)
        simpa only [eBase] using
          (InfinitePlace.Completion.isometryEquivRealOfIsReal hvReal).symm.continuous.units_map _
      have hExtensionUnitsContinuous : Continuous eExtensionUnits := by
        change Continuous (Units.map eExtension.toMonoidHom)
        refine
          ((InfinitePlace.Completion.isometryEquivRealOfIsReal hWReal).continuous.units_map
            _).congr ?_
        intro x
        apply Units.ext
        rfl
      have hNormEq :
          (fun x : W.val.Completionˣ =>
            LocalFieldTheory.normUnits v₀.Completion W.val.Completion x) =
            fun x =>
              eBaseUnits.symm
                (LocalFieldTheory.normUnits ℝ ℝ (eExtensionUnits x)) := by
        funext x
        apply eBaseUnits.injective
        calc
          eBaseUnits (LocalFieldTheory.normUnits v₀.Completion W.val.Completion x) =
              LocalFieldTheory.normUnits ℝ ℝ (eExtensionUnits x) := by
            simpa only [eBaseUnits, eExtensionUnits] using
              (LocalFieldTheory.normUnits_map_ringEquiv
                eBase eExtension hCompatible x)
          _ = eBaseUnits
              (eBaseUnits.symm
                (LocalFieldTheory.normUnits ℝ ℝ (eExtensionUnits x))) := by
            exact (eBaseUnits.apply_symm_apply _).symm
      change Continuous (fun x : W.val.Completionˣ =>
        LocalFieldTheory.normUnits v₀.Completion W.val.Completion x)
      rw [hNormEq]
      exact hBaseUnitsContinuous.comp
        ((LocalFieldTheory.normUnits_continuous_of_finiteDimensional ℝ ℝ).comp
          hExtensionUnitsContinuous)
    · let eBase :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hvReal
      let eExtension :=
        InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex
      let eBaseUnits : v₀.Completionˣ ≃* ℝˣ :=
        Units.mapEquiv eBase.toMulEquiv
      let eExtensionUnits : W.val.Completionˣ ≃* ℂˣ :=
        Units.mapEquiv eExtension.toMulEquiv
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W.val)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
          W.val hvReal
      have hCompatible :
          RingHom.comp (algebraMap ℝ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.val.Completion) := by
        ext z
        exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hvReal z).trans
          (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
            W.val (v := v₀) (φ := InfinitePlace.Completion.extensionEmbedding W.val) (x := z)).symm
      have hBaseUnitsContinuous : Continuous eBaseUnits.symm := by
        change Continuous (Units.map eBase.symm.toMonoidHom)
        simpa only [eBase] using
          (InfinitePlace.Completion.isometryEquivRealOfIsReal hvReal).symm.continuous.units_map _
      have hExtensionUnitsContinuous : Continuous eExtensionUnits := by
        change Continuous (Units.map eExtension.toMonoidHom)
        refine
          ((InfinitePlace.Completion.isometryEquivComplexOfIsComplex hWComplex).continuous.units_map
            _).congr ?_
        intro x
        apply Units.ext
        rfl
      have hNormEq :
          (fun x : W.val.Completionˣ =>
            LocalFieldTheory.normUnits v₀.Completion W.val.Completion x) =
            fun x =>
              eBaseUnits.symm
                (LocalFieldTheory.normUnits ℝ ℂ (eExtensionUnits x)) := by
        funext x
        apply eBaseUnits.injective
        calc
          eBaseUnits (LocalFieldTheory.normUnits v₀.Completion W.val.Completion x) =
              LocalFieldTheory.normUnits ℝ ℂ (eExtensionUnits x) := by
            simpa only [eBaseUnits, eExtensionUnits] using
              (LocalFieldTheory.normUnits_map_ringEquiv
                eBase eExtension hCompatible x)
          _ = eBaseUnits
              (eBaseUnits.symm
                (LocalFieldTheory.normUnits ℝ ℂ (eExtensionUnits x))) := by
            exact (eBaseUnits.apply_symm_apply _).symm
      change Continuous (fun x : W.val.Completionˣ =>
        LocalFieldTheory.normUnits v₀.Completion W.val.Completion x)
      rw [hNormEq]
      exact hBaseUnitsContinuous.comp
        ((LocalFieldTheory.normUnits_continuous_of_finiteDimensional ℝ ℂ).comp
          hExtensionUnitsContinuous)
  · exact infinitePlace_normUnits_continuous_of_complex (K := K) (L := L) v₀ W hvComplex

/-- The archimedean local norm product is continuous on the
integral-idele chart. -/
private theorem integralInfiniteNormComponents_continuous :
    Continuous (integralInfiniteNormComponents K L) := by
  rw [continuous_pi_iff]
  intro v₀
  classical
  let : ∀ W : {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v₀},
      W.val.val.LiesOver v₀.val :=
    fun W =>
      ⟨congrArg (fun q : InfinitePlace K => q.val) W.property⟩
  let : ∀ W : {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v₀},
      Algebra v₀.Completion W.val.Completion :=
    fun W =>
      AbsoluteValue.Completion.algebraOfLiesOver v₀.val W.val.val
  apply continuous_finsetProd Finset.univ
  intro W _
  exact
    (infinitePlace_normUnits_continuous
      (K := K) (L := L) v₀ W).comp
      ((continuous_apply W.val).comp
        (ContinuousMulEquiv.piUnits.continuous.comp continuous_fst))

/-- The open chart consisting of arbitrary infinite components and integral
finite components. -/
private def integralIdeleEmbedding
    (F : Type w) [Field F] [NumberField F] :
    (InfiniteIdeleGroup F ×
        (∀ v₀ : HeightOneSpectrum (𝓞 F),
          (v₀.adicCompletionIntegers F).units)) →
      IdeleGroup F :=
  fun a => ofComponents a.1
    (RestrictedProduct.structureMap
      (fun v₀ : HeightOneSpectrum (𝓞 F) =>
        (v₀.adicCompletion F)ˣ)
      (fun v₀ : HeightOneSpectrum (𝓞 F) =>
        ((v₀.adicCompletionIntegers F).units :
          Set (v₀.adicCompletion F)ˣ))
      Filter.cofinite a.2)

/-- The integral-idele chart is an open subspace of the idele group. -/
private theorem integralIdeleEmbedding_isOpenEmbedding
    (F : Type w) [Field F] [NumberField F] :
    Topology.IsOpenEmbedding (integralIdeleEmbedding F) := by
  exact
    isOpenEmbedding_ofComponents.comp
      (Topology.IsOpenEmbedding.id.prodMap
        (RestrictedProduct.isOpenEmbedding_structureMap (isOpen_finiteLocalUnits F)))

/-- The finite part of the norm on the integral chart is the restricted
product structure map of the finite local norm products. -/
private theorem norm_integralIdeleEmbedding_finite
    (a :
      InfiniteIdeleGroup L ×
        (∀ W : HeightOneSpectrum (𝓞 L),
          (W.adicCompletionIntegers L).units)) :
    finiteCoordinates (norm K L (integralIdeleEmbedding L a)) =
      RestrictedProduct.structureMap
        (fun v₀ : HeightOneSpectrum (𝓞 K) =>
          (v₀.adicCompletion K)ˣ)
        (fun v₀ : HeightOneSpectrum (𝓞 K) =>
          ((v₀.adicCompletionIntegers K).units :
            Set (v₀.adicCompletion K)ˣ))
        Filter.cofinite
        (integralFiniteNormComponents K L a) := by
  classical
  apply RestrictedProduct.ext
  intro v₀
  let vK := HeightOneSpectrum.adicAbv K v₀
  let hvK0 : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v₀
  let eAbove :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v₀
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK0
  let : Fintype {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v₀} :=
    Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
  let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v₀},
      Algebra (v₀.adicCompletion K) (W.val.adicCompletion L) :=
    fun W =>
      (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
  change
    finiteComponent v₀
        (norm K L (integralIdeleEmbedding L a)) =
      ∏ W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v₀},
        LocalFieldTheory.normUnits
          (v₀.adicCompletion K) (W.val.adicCompletion L)
          ((W.val.adicCompletionIntegers L).units.subtype (a.2 W.val))
  rw [finiteComponent_norm_eq_prod]
  simp only [integralIdeleEmbedding, finiteComponent_apply, finiteCoordinates_ofComponents]
  rfl

/-- The infinite part of the norm on the integral chart is the product of
the archimedean local norms. -/
private theorem norm_integralIdeleEmbedding_infinite
    (a :
      InfiniteIdeleGroup L ×
        (∀ W : HeightOneSpectrum (𝓞 L),
          (W.adicCompletionIntegers L).units)) :
    infinitePart (norm K L (integralIdeleEmbedding L a)) =
      ContinuousMulEquiv.piUnits.symm
        (integralInfiniteNormComponents K L a) := by
  classical
  apply ContinuousMulEquiv.piUnits.injective
  funext v₀
  rw [ContinuousMulEquiv.apply_symm_apply]
  let : ∀ W : {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v₀},
      W.val.val.LiesOver v₀.val :=
    fun W =>
      ⟨congrArg (fun q : InfinitePlace K => q.val) W.property⟩
  let vK := v₀.val
  let hvK : vK.IsNontrivial := v₀.isNontrivial
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  change
    infiniteComponent v₀
        (norm K L (integralIdeleEmbedding L a)) =
      ∏ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v₀},
        LocalFieldTheory.normUnits
          v₀.Completion W.val.Completion
          (ContinuousMulEquiv.piUnits a.1 W.val)
  rw [infiniteComponent_norm_eq_prod]
  let eAbove :=
    infinitePlaceAboveEquivExtension (K := K) (L := L) v₀
  have hUniv :
      @Finset.univ
          {W : InfinitePlace L //
            _root_.infinitePlaceBelow (K := K) W = v₀}
          (Fintype.ofEquiv (AbsoluteValueExtension v₀.val L) eAbove.symm) =
        @Finset.univ
          {W : InfinitePlace L //
            _root_.infinitePlaceBelow (K := K) W = v₀}
          (Subtype.fintype fun W =>
            _root_.infinitePlaceBelow (K := K) W = v₀) := by
    exact congrArg (fun h : Fintype _ => h.elems)
      (Subsingleton.elim _ _)
  rw [hUniv]
  simp only [integralIdeleEmbedding, infiniteComponent_apply, infinitePart_ofComponents]

/-- The actual idele norm is continuous on the open integral-idele chart. -/
private theorem norm_comp_integralIdeleEmbedding_continuous :
    Continuous
      ((norm K L : IdeleGroup L → IdeleGroup K) ∘
        integralIdeleEmbedding L) := by
  let target :
      (InfiniteIdeleGroup L ×
          (∀ W : HeightOneSpectrum (𝓞 L),
            (W.adicCompletionIntegers L).units)) →
        IdeleGroup K :=
    fun a =>
      ofComponents (ContinuousMulEquiv.piUnits.symm
          (integralInfiniteNormComponents K L a))
        (RestrictedProduct.structureMap
          (fun v₀ : HeightOneSpectrum (𝓞 K) =>
            (v₀.adicCompletion K)ˣ)
          (fun v₀ : HeightOneSpectrum (𝓞 K) =>
            ((v₀.adicCompletionIntegers K).units :
              Set (v₀.adicCompletion K)ˣ))
          Filter.cofinite
          (integralFiniteNormComponents K L a))
  have hInfinite :
      Continuous (fun a =>
        ContinuousMulEquiv.piUnits.symm
          (integralInfiniteNormComponents K L a)) :=
    ContinuousMulEquiv.piUnits.symm.continuous.comp
      (integralInfiniteNormComponents_continuous K L)
  have hFinite :
      Continuous (fun a =>
        RestrictedProduct.structureMap
          (fun v₀ : HeightOneSpectrum (𝓞 K) =>
            (v₀.adicCompletion K)ˣ)
          (fun v₀ : HeightOneSpectrum (𝓞 K) =>
            ((v₀.adicCompletionIntegers K).units :
              Set (v₀.adicCompletion K)ˣ))
          Filter.cofinite
          (integralFiniteNormComponents K L a)) :=
    (RestrictedProduct.isOpenEmbedding_structureMap
      (isOpen_finiteLocalUnits K)).continuous.comp
        (integralFiniteNormComponents_continuous K L)
  have hTarget : Continuous target :=
    continuous_ofComponents.comp (hInfinite.prodMk hFinite)
  rw [show
      ((norm K L : IdeleGroup L → IdeleGroup K) ∘
          integralIdeleEmbedding L) = target by
    funext a
    apply ext_parts
    · simpa only [Function.comp_apply, target, infinitePart_ofComponents] using
        norm_integralIdeleEmbedding_infinite K L a
    · simpa only [Function.comp_apply, target, finiteCoordinates_ofComponents] using
        norm_integralIdeleEmbedding_finite K L a]
  exact hTarget

/-- The norm on the idele group of a finite extension is continuous. -/
theorem norm_continuous :
    Continuous (norm K L) := by
  have hChartAt :
      ContinuousAt
        ((norm K L : IdeleGroup L → IdeleGroup K) ∘
          integralIdeleEmbedding L)
        (1 :
          InfiniteIdeleGroup L ×
            (∀ W : HeightOneSpectrum (𝓞 L),
              (W.adicCompletionIntegers L).units)) :=
    (norm_comp_integralIdeleEmbedding_continuous K L).continuousAt
  have hAt :
      ContinuousAt (norm K L) (1 : IdeleGroup L) := by
    have hAtChart :
        ContinuousAt (norm K L)
          (integralIdeleEmbedding L
            (1 :
              InfiniteIdeleGroup L ×
                (∀ W : HeightOneSpectrum (𝓞 L),
                  (W.adicCompletionIntegers L).units))) :=
      ((integralIdeleEmbedding_isOpenEmbedding L).continuousAt_iff
        (g := (norm K L : IdeleGroup L → IdeleGroup K))).mp hChartAt
    have hOne :
        integralIdeleEmbedding L
          (1 :
            InfiniteIdeleGroup L ×
              (∀ W : HeightOneSpectrum (𝓞 L),
                (W.adicCompletionIntegers L).units)) =
          (1 : IdeleGroup L) := by
      change ofComponents (1 : InfiniteIdeleGroup L)
        (RestrictedProduct.structureMap _ _ Filter.cofinite 1) = 1
      rw [show RestrictedProduct.structureMap _ _ Filter.cofinite 1 =
        (1 : FiniteIdeleGroup L) by
          apply RestrictedProduct.ext
          intro v
          rfl]
      exact ofComponents_one
    rw [hOne] at hAtChart
    exact hAtChart
  exact continuous_of_continuousAt_one (norm K L) hAt

/-- The idele norm bundled as a continuous monoid homomorphism. -/
noncomputable def ideleNormContinuousMonoidHom :
    IdeleGroup L →ₜ* IdeleGroup K where
  __ := norm K L
  continuous_toFun := norm_continuous K L

@[simp]
theorem ideleNormContinuousMonoidHom_apply
    (a : IdeleGroup L) :
    ideleNormContinuousMonoidHom K L a = norm K L a :=
  rfl

end IdeleGroup

end
