/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.NormUnitsBaseChange
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.AbsoluteNormCore
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleNorm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.FieldNorm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.FiniteNormArithmetic
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormCore
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.ArchimedeanNormQuotient
public import Nyll.ValuedFieldTheory.LocalField.NormUnits
public import Nyll.ValuedFieldTheory.Valuation.Completion.AbsoluteValueExtensions
public import Nyll.ValuedFieldTheory.Valuation.Completion.TensorProductDecomposition

/-!
# Archimedean behavior of idele norms

The positive archimedean norm, and consequently the absolute idele norm, is
preserved by the ordinary norm in a finite number-field extension.
-/



@[expose] public section

open scoped BigOperators NumberField

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

universe u v

section

variable
    (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L]

private theorem nnnormUnitHom_map_ringEquiv_of_isometry
    {F E : Type*}
    [NormedField F] [NormedField E]
    (e : F ≃+* E) (he : Isometry e) (x : Fˣ) :
    nnnormUnitHom E
        (Units.mapEquiv e.toMulEquiv x) =
      nnnormUnitHom F x := by
  apply Units.ext
  apply NNReal.eq
  exact
    he.norm_map_of_map_zero (map_zero e) (x : F)

/-- The ordinary norm from `ℂ` to `ℝ` squares the positive norm. -/
private theorem nnnormUnitHom_real_normUnits_complex
    (x : ℂˣ) :
    nnnormUnitHom ℝ
        (LocalFieldTheory.normUnits ℝ ℂ x) =
      nnnormUnitHom ℂ x ^ 2 := by
  apply Units.ext
  apply NNReal.eq
  change ‖Algebra.norm ℝ (x : ℂ)‖ =
    ‖(x : ℂ)‖ ^ 2
  rw [Algebra.norm_complex_apply, Real.norm_eq_abs,
    abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq]

private theorem nnnormUnitHom_normUnits_infinitePlace_of_complex
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    (hW : W ∈ v₀.placesOver L)
    (x : W.Completionˣ) (hvComplex : v₀.IsComplex) :
    let : W.val.LiesOver v₀.val := hW
    nnnormUnitHom v₀.Completion
        (LocalFieldTheory.normUnits
          v₀.Completion W.Completion x) ^ v₀.mult =
      nnnormUnitHom W.Completion x ^ W.mult := by
  intro sharedOwner1
  have hWComplex :
      W.IsComplex :=
    InfinitePlace.LiesOver.isComplex_of_isComplex_under
      W hvComplex
  let eBase :=
    InfinitePlace.Completion.ringEquivComplexOfIsComplex hvComplex
  have hCore
      (eExtension : W.Completion ≃+* ℂ)
      (hCompatible :
        RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
          RingHom.comp eExtension.toRingHom
            (algebraMap v₀.Completion W.Completion))
      (hExtensionIsometry : Isometry eExtension) :
      nnnormUnitHom v₀.Completion
          (LocalFieldTheory.normUnits
            v₀.Completion W.Completion x) =
        nnnormUnitHom W.Completion x := by
    have hNorm :=
      LocalFieldTheory.normUnits_map_ringEquiv
        eBase eExtension
        hCompatible x
    calc
      nnnormUnitHom v₀.Completion
          (LocalFieldTheory.normUnits
            v₀.Completion W.Completion x) =
          nnnormUnitHom ℂ
            (Units.mapEquiv eBase.toMulEquiv
              (LocalFieldTheory.normUnits
                v₀.Completion W.Completion x)) := by
        symm
        exact
          nnnormUnitHom_map_ringEquiv_of_isometry
            eBase
            (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
              hvComplex).isometry _
      _ =
          nnnormUnitHom ℂ
            (LocalFieldTheory.normUnits ℂ ℂ
              (Units.mapEquiv eExtension.toMulEquiv x)) := by
        rw [hNorm]
      _ =
          nnnormUnitHom ℂ
            (Units.mapEquiv eExtension.toMulEquiv x) := by
        simp only [LocalFieldTheory.normUnits, Algebra.norm_self, Units.map_id,
          RingEquiv.toMulEquiv_eq_coe, MonoidHom.id_apply]
      _ = nnnormUnitHom W.Completion x :=
        nnnormUnitHom_map_ringEquiv_of_isometry
          eExtension hExtensionIsometry x
  rw [InfinitePlace.mult_isComplex ⟨v₀, hvComplex⟩,
    InfinitePlace.mult_isComplex ⟨W, hWComplex⟩]
  congr 1
  rcases
      InfinitePlace.LiesOver.embedding_comp_eq_or_conjugate_embedding_comp_eq
        W v₀ with hEmbedding | hConjugate
  · let eExtension :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex
    let :
        NumberField.ComplexEmbedding.LiesOver W.embedding v₀.embedding :=
      ⟨hEmbedding⟩
    let :
        NumberField.ComplexEmbedding.LiesOver
          (InfinitePlace.Completion.extensionEmbedding W)
          (InfinitePlace.Completion.extensionEmbedding v₀) :=
      InfinitePlace.Completion.liesOver_extensionEmbedding W v₀
    have hCompatible :
        RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
          RingHom.comp eExtension.toRingHom
            (algebraMap v₀.Completion W.Completion) := by
      ext z
      change
        InfinitePlace.Completion.extensionEmbedding v₀ z =
          InfinitePlace.Completion.extensionEmbedding W
            ((algebraMap v₀.Completion W.Completion) z)
      exact
        (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
          W (v := v₀)).symm
    exact
      hCore eExtension hCompatible
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          hWComplex).isometry
  · let eExtension :=
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex).trans
        (starRingAut (R := ℂ))
    let :
        NumberField.ComplexEmbedding.LiesOver
          (ComplexEmbedding.conjugate W.embedding) v₀.embedding :=
      ⟨hConjugate⟩
    let :
        NumberField.ComplexEmbedding.LiesOver
          (ComplexEmbedding.conjugate
            (InfinitePlace.Completion.extensionEmbedding W))
          (InfinitePlace.Completion.extensionEmbedding v₀) :=
      InfinitePlace.Completion.liesOver_conjugate_extensionEmbedding W v₀
    have hCompatible :
        RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
          RingHom.comp eExtension.toRingHom
            (algebraMap v₀.Completion W.Completion) := by
      ext z
      exact (InfinitePlace.Completion.liesOver_extensionEmbedding_apply W (v := v₀)
        (φ := ComplexEmbedding.conjugate (InfinitePlace.Completion.extensionEmbedding W))
        (x := z)).symm
    have hExtensionIsometry : Isometry eExtension := by
      intro y z
      change
        edist (star (InfinitePlace.Completion.extensionEmbedding W y))
            (star (InfinitePlace.Completion.extensionEmbedding W z)) =
          edist y z
      calc
        edist (star (InfinitePlace.Completion.extensionEmbedding W y))
            (star (InfinitePlace.Completion.extensionEmbedding W z)) =
            edist (InfinitePlace.Completion.extensionEmbedding W y)
              (InfinitePlace.Completion.extensionEmbedding W z) :=
          star_isometry.edist_eq _ _
        _ = edist y z :=
          (InfinitePlace.Completion.isometry_extensionEmbedding W).edist_eq _ _
    exact hCore eExtension hCompatible hExtensionIsometry
/-- At an infinite place, the positive norm of a local field norm, with
the base multiplicity, is the positive norm upstairs with the upstairs
multiplicity. -/
private theorem nnnormUnitHom_normUnits_infinitePlace
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    (hW : W ∈ v₀.placesOver L)
    (x : W.Completionˣ) :
    let : W.val.LiesOver v₀.val := hW
    nnnormUnitHom v₀.Completion
        (LocalFieldTheory.normUnits
          v₀.Completion W.Completion x) ^ v₀.mult =
      nnnormUnitHom W.Completion x ^ W.mult := by
  intro sharedOwner1
  rcases v₀.isReal_or_isComplex with hvReal | hvComplex
  · rcases W.isReal_or_isComplex with hWReal | hWComplex
    · let eBase :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hvReal
      let eExtension :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hWReal
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
          W hvReal
      have hCompatible :
          RingHom.comp (algebraMap ℝ ℝ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.Completion) := by
        ext z
        change
          InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hvReal z =
            InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hWReal ((algebraMap v₀.Completion W.Completion) z)
        apply Complex.ofReal_injective
        simpa only [
          InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply] using
          (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
            W (v := v₀)).symm
      have hNorm :=
        LocalFieldTheory.normUnits_map_ringEquiv
          eBase eExtension
          hCompatible x
      rw [InfinitePlace.mult_isReal ⟨v₀, hvReal⟩,
        InfinitePlace.mult_isReal ⟨W, hWReal⟩,
        pow_one, pow_one]
      calc
        nnnormUnitHom v₀.Completion
            (LocalFieldTheory.normUnits
              v₀.Completion W.Completion x) =
            nnnormUnitHom ℝ
              (Units.mapEquiv eBase.toMulEquiv
                (LocalFieldTheory.normUnits
                  v₀.Completion W.Completion x)) := by
          symm
          exact
            nnnormUnitHom_map_ringEquiv_of_isometry
              eBase
              (InfinitePlace.Completion.isometryEquivRealOfIsReal
                hvReal).isometry _
        _ =
            nnnormUnitHom ℝ
              (LocalFieldTheory.normUnits ℝ ℝ
                (Units.mapEquiv eExtension.toMulEquiv x)) := by
          rw [hNorm]
        _ =
            nnnormUnitHom ℝ
              (Units.mapEquiv eExtension.toMulEquiv x) := by
          simp only [LocalFieldTheory.normUnits, Algebra.norm_self, Units.map_id,
            RingEquiv.toMulEquiv_eq_coe, MonoidHom.id_apply]
        _ = nnnormUnitHom W.Completion x :=
          nnnormUnitHom_map_ringEquiv_of_isometry
            eExtension
            (InfinitePlace.Completion.isometryEquivRealOfIsReal
              hWReal).isometry x
    · let eBase :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hvReal
      let eExtension :=
        InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
          W hvReal
      have hCompatible :
          RingHom.comp (algebraMap ℝ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.Completion) := by
        ext z
        exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hvReal z).trans
          (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
            W (v := v₀) (φ := InfinitePlace.Completion.extensionEmbedding W) (x := z)).symm
      have hNorm :=
        LocalFieldTheory.normUnits_map_ringEquiv
          eBase eExtension
          hCompatible x
      rw [InfinitePlace.mult_isReal ⟨v₀, hvReal⟩,
        InfinitePlace.mult_isComplex ⟨W, hWComplex⟩,
        pow_one]
      calc
        nnnormUnitHom v₀.Completion
            (LocalFieldTheory.normUnits
              v₀.Completion W.Completion x) =
            nnnormUnitHom ℝ
              (Units.mapEquiv eBase.toMulEquiv
                (LocalFieldTheory.normUnits
                  v₀.Completion W.Completion x)) := by
          symm
          exact
            nnnormUnitHom_map_ringEquiv_of_isometry
              eBase
              (InfinitePlace.Completion.isometryEquivRealOfIsReal
                hvReal).isometry _
        _ =
            nnnormUnitHom ℝ
              (LocalFieldTheory.normUnits ℝ ℂ
                (Units.mapEquiv eExtension.toMulEquiv x)) := by
          rw [hNorm]
        _ =
            nnnormUnitHom ℂ
                (Units.mapEquiv eExtension.toMulEquiv x) ^ 2 :=
          nnnormUnitHom_real_normUnits_complex
            (Units.mapEquiv eExtension.toMulEquiv x)
        _ = nnnormUnitHom W.Completion x ^ 2 := by
          rw [nnnormUnitHom_map_ringEquiv_of_isometry
            eExtension
            (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
              hWComplex).isometry]
  · exact nnnormUnitHom_normUnits_infinitePlace_of_complex K L v₀ W hW x hvComplex

end

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

/-- The archimedean positive norm is preserved by the ordinary idele norm. -/
theorem archimedeanNorm_norm
    (a : IdeleGroup L) :
    NumberField.InfiniteAdeleRing.absoluteNorm
        (IdeleGroup.infinitePart (norm K L a)) =
      NumberField.InfiniteAdeleRing.absoluteNorm (IdeleGroup.infinitePart a) := by
  classical
  let : ∀ (v₀ : InfinitePlace K)
      (W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v₀}),
      W.val.val.LiesOver v₀.val :=
    fun v₀ W =>
      ⟨congrArg (fun q : InfinitePlace K => q.val) W.property⟩
  let : ∀ (v₀ : InfinitePlace K)
      (W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v₀}),
      Algebra v₀.Completion W.val.Completion :=
    fun v₀ W =>
      AbsoluteValue.Completion.algebraOfLiesOver v₀.val W.val.val
  rw [NumberField.InfiniteAdeleRing.absoluteNorm_apply,
    NumberField.InfiniteAdeleRing.absoluteNorm_apply]
  change
    (∏ v₀ : InfinitePlace K,
        nnnormUnitHom v₀.Completion
          (infiniteComponent v₀ (norm K L a)) ^ v₀.mult) =
      ∏ W : InfinitePlace L,
        nnnormUnitHom W.Completion
          (infiniteComponent W a) ^ W.mult
  calc
    (∏ v₀ : InfinitePlace K,
        nnnormUnitHom v₀.Completion
          (infiniteComponent v₀ (norm K L a)) ^ v₀.mult) =
        ∏ v₀ : InfinitePlace K,
          ∏ W : {W : InfinitePlace L //
              _root_.infinitePlaceBelow (K := K) W = v₀},
            nnnormUnitHom v₀.Completion
                (LocalFieldTheory.normUnits
                  v₀.Completion W.val.Completion
                  (infiniteComponent W.val a)) ^ v₀.mult := by
      apply Finset.prod_congr rfl
      intro v₀ _
      rw [infiniteComponent_norm_eq_prod]
      let vK := v₀.val
      let hvK : vK.IsNontrivial := v₀.isNontrivial
      let :=
        AlgebraicNumberTheory.Valuations.completionTensorDecomposition_extensionFintype
          (K := K) (L := L) vK hvK
      let eAbove :=
        infinitePlaceAboveEquivExtension (K := K) (L := L) v₀
      have hUniv :
          @Finset.univ
              {W : InfinitePlace L //
                _root_.infinitePlaceBelow (K := K) W = v₀}
              (Fintype.ofEquiv
                (AlgebraicNumberTheory.Valuations.AbsoluteValueExtension vK L)
                eAbove.symm) =
            @Finset.univ
              {W : InfinitePlace L //
                _root_.infinitePlaceBelow (K := K) W = v₀}
              (Subtype.fintype fun W =>
                _root_.infinitePlaceBelow (K := K) W = v₀) := by
        exact congrArg (fun h : Fintype _ => h.elems)
          (Subsingleton.elim _ _)
      rw [hUniv]
      rw [map_prod, Finset.prod_pow]
    _ =
        ∏ v₀ : InfinitePlace K,
          ∏ W : {W : InfinitePlace L //
              _root_.infinitePlaceBelow (K := K) W = v₀},
            nnnormUnitHom W.val.Completion
                (infiniteComponent W.val a) ^ W.val.mult := by
      apply Finset.prod_congr rfl
      intro v₀ _
      apply Finset.prod_congr rfl
      intro W _
      exact
        nnnormUnitHom_normUnits_infinitePlace
          (K := K) (L := L) v₀ W.val
          ⟨congrArg (fun q : InfinitePlace K => q.val) W.property⟩
          (infiniteComponent W.val a)
    _ =
        ∏ W : InfinitePlace L,
          nnnormUnitHom W.Completion
            (infiniteComponent W a) ^ W.mult := by
      exact
        Fintype.prod_fiberwise
          (_root_.infinitePlaceBelow (K := K))
          (fun W : InfinitePlace L =>
            nnnormUnitHom W.Completion
              (infiniteComponent W a) ^ W.mult)

/-- The absolute idele norm is preserved by the ordinary idele norm. -/
theorem absoluteNorm_norm
    (a : IdeleGroup L) :
    absoluteNorm (norm K L a) =
      absoluteNorm a := by
  rw [absoluteNorm_apply, absoluteNorm_apply,
    finiteAbsoluteNorm_norm, archimedeanNorm_norm]


end IdeleGroup

namespace NumberField.IdeleGroup

universe u v

variable (K : Type u) (L : Type v)
  [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- The standard field norm preserves the absolute norm of adele units. -/
theorem absoluteNorm_norm (a : IdeleGroup (𝓞 L) L) :
    absoluteNorm (norm K L a) = absoluteNorm a :=
  _root_.IdeleGroup.absoluteNorm_norm K L a

end NumberField.IdeleGroup

end
