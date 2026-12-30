/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.FinitePlaceModel

public import Nyll.ClassFieldTheory.Algebra.FinprodFibers
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Norm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleNormComponents
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdealClass
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.NormLocalOrder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.NumberField.Completion.Ramification
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.IdealMap
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormCore
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalNorm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.DivisorAbsoluteNorm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal
public import Nyll.ValuedFieldTheory.LocalField.NormUnits

/-!
# Finite-place arithmetic of idele norms

This file relates the finite components of the ordinary idele norm to local
orders and positive prime norms. It also proves the degree formula for the
finite positive norm under scalar extension.
-/



@[expose] public section

open scoped BigOperators NNReal NumberField
open ClassFieldTheory
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

open AlgebraicNumberTheory.Valuations
open Function

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

private theorem finprod_over_fibers
    {α β G : Type*} [CommMonoid G]
    (g : α → β) (f : α → G)
    (hf : HasFiniteMulSupport f) :
    (∏ᶠ b : β,
        ∏ᶠ x : {x : α // g x = b}, f x.val) =
      ∏ᶠ x : α, f x :=
  GlobalClassFieldTheory.Reciprocity.finprod_fibers_eq_sigma g f hf

/-- A finite idele norm is its finitely supported product of local prime
norms raised to the corresponding local orders. -/
private theorem finiteAbsoluteNorm_eq_finprod
    (a : FiniteIdeleGroup K) :
    FiniteIdeleGroup.absoluteNorm a =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        NumberField.finitePrimeNorm v ^
          (FiniteIdeleGroup.localOrder v (a v)).toAdd := by
  classical
  let e := (FiniteIdeleGroup.valuationVector a).toAdd
  have heval (v : HeightOneSpectrum (𝓞 K)) :
      e v =
        (FiniteIdeleGroup.localOrder v (a v)).toAdd := by
    simpa only [e] using
      FiniteIdeleGroup.valuationVector_apply a v
  have hsupport :
      mulSupport
          (fun v : HeightOneSpectrum (𝓞 K) =>
            NumberField.finitePrimeNorm v ^ e v) ⊆
        e.support := by
    intro v hv
    by_contra hmem
    have hev : e v = 0 :=
      Finsupp.notMem_support_iff.mp hmem
    exact hv (by simp only [hev, zpow_ofNat, pow_zero])
  rw [FiniteIdeleGroup.absoluteNorm_apply]
  change
    e.prod
        (fun v n => NumberField.finitePrimeNorm v ^ n) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        NumberField.finitePrimeNorm v ^
          (FiniteIdeleGroup.localOrder v (a v)).toAdd
  calc
    e.prod
          (fun v n => NumberField.finitePrimeNorm v ^ n) =
        ∏ v ∈ e.support,
          NumberField.finitePrimeNorm v ^ e v := rfl
    _ =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          NumberField.finitePrimeNorm v ^ e v :=
      (finprod_eq_prod_of_mulSupport_subset _ hsupport).symm
    _ =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          NumberField.finitePrimeNorm v ^
            (FiniteIdeleGroup.localOrder v (a v)).toAdd :=
      finprod_congr fun v => by rw [heval]

omit [FiniteDimensional K L] in
/-- The positive prime norm upstairs is the inertia-degree power of the
positive prime norm below. -/
theorem primeNorm_above
    (v₀ : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v₀}) :
    NumberField.finitePrimeNorm W.val =
      NumberField.finitePrimeNorm v₀ ^
        W.val.asIdeal.inertiaDeg (𝓞 K) := by
  let : W.val.asIdeal.LiesOver v₀.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.property.symm
  apply Units.ext
  apply NNReal.eq
  change
    (Ideal.absNorm W.val.asIdeal : ℝ) =
      (Ideal.absNorm v₀.asIdeal : ℝ) ^
        W.val.asIdeal.inertiaDeg (𝓞 K)
  exact_mod_cast
    (Ideal.absNorm_pow_inertiaDeg
      v₀.asIdeal W.val.asIdeal).symm

/-- An integer power of a commutative-group element carries a finite sum
of exponents to the corresponding finite product. -/
private theorem zpow_finset_sum
    {G : Type*} [CommGroup G]
    {ι : Type*} (g : G) (s : Finset ι) (e : ι → ℤ) :
    g ^ (∑ i ∈ s, e i) =
      ∏ i ∈ s, g ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, zpow_zero, Finset.prod_empty]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

/-- The order of a finite component of the ordinary idele norm is the sum
of the upstairs orders weighted by their inertia degrees. -/
theorem finiteComponentOrder_norm
    (v₀ : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup L) :
    let vK := HeightOneSpectrum.adicAbv K v₀
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v₀
    let :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    let eAbove :=
      finitePlaceExtensionEquivAbove
        (K := K) (L := L) v₀
    let : Fintype {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v₀} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
    let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v₀},
        Algebra (v₀.adicCompletion K) (W.val.adicCompletion L) :=
      fun W =>
        (finitePlaceAdicCompletionMap
          K L v₀ W).toAlgebra
    (FiniteIdeleGroup.localOrder v₀
      (finiteComponent v₀ (norm K L a))).toAdd =
      ∑ W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v₀},
        (W.val.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          (FiniteIdeleGroup.localOrder W.val
            (finiteComponent W.val a)).toAdd := by
  intro vK hvK reusedStructure3 eAbove reusedStructure5 reusedStructure6
  classical
  have hcomponent :
      finiteComponent v₀ (norm K L a) =
        ∏ W : {W : HeightOneSpectrum (𝓞 L) //
            _root_.finitePlaceBelow (K := K) W = v₀},
          LocalFieldTheory.normUnits
            (v₀.adicCompletion K) (W.val.adicCompletion L)
            (finiteComponent W.val a) := by
    simpa only using
      finiteComponent_norm_eq_prod (K := K) (L := L) v₀ a
  rw [hcomponent]
  rw [map_prod]
  change
    (∑ W : {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v₀},
      (FiniteIdeleGroup.localOrder v₀
        (LocalFieldTheory.normUnits
          (v₀.adicCompletion K) (W.val.adicCompletion L)
          (finiteComponent W.val a))).toAdd) =
      ∑ W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v₀},
        (W.val.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          (FiniteIdeleGroup.localOrder W.val
            (finiteComponent W.val a)).toAdd
  apply Finset.sum_congr rfl
  intro W _
  exact
    FiniteIdeleGroup.localOrder_normUnits
      K L v₀ W (finiteComponent W.val a)

/-- The finite positive idele norm is preserved by the ordinary idele
norm. -/
theorem finiteAbsoluteNorm_norm
    (a : IdeleGroup L) :
    FiniteIdeleGroup.absoluteNorm (IdeleGroup.finiteCoordinates (norm K L a)) =
      FiniteIdeleGroup.absoluteNorm (IdeleGroup.finiteCoordinates a) := by
  classical
  rw [finiteAbsoluteNorm_eq_finprod
      (K := K) ((IdeleGroup.finiteCoordinates (norm K L a))),
    finiteAbsoluteNorm_eq_finprod
      (K := L) (IdeleGroup.finiteCoordinates a)]
  have hfinite :
      HasFiniteMulSupport
        (fun W : HeightOneSpectrum (𝓞 L) =>
          NumberField.finitePrimeNorm W ^
            (FiniteIdeleGroup.localOrder W
              (finiteComponent W a)).toAdd) := by
    refine ((FiniteIdeleGroup.valuationVector
      (finiteCoordinates a)).toAdd.support.finite_toSet).subset ?_
    intro W hW
    by_contra hmem
    have hzero :
      (FiniteIdeleGroup.localOrder W
          (finiteComponent W a)).toAdd = 0 := by
      change (FiniteIdeleGroup.valuationVector (IdeleGroup.finiteCoordinates a)).toAdd W = 0
      exact Finsupp.notMem_support_iff.mp hmem
    apply hW
    change NumberField.finitePrimeNorm W ^
      (FiniteIdeleGroup.localOrder W (finiteComponent W a)).toAdd = 1
    rw [hzero, zpow_zero]
  calc
    (∏ᶠ v₀ : HeightOneSpectrum (𝓞 K),
        NumberField.finitePrimeNorm v₀ ^
          (FiniteIdeleGroup.localOrder v₀
            (finiteComponent v₀ (norm K L a))).toAdd) =
        ∏ᶠ v₀ : HeightOneSpectrum (𝓞 K),
          ∏ᶠ W : {W : HeightOneSpectrum (𝓞 L) //
              _root_.finitePlaceBelow (K := K) W = v₀},
            NumberField.finitePrimeNorm W.val ^
              (FiniteIdeleGroup.localOrder W.val
                (finiteComponent W.val a)).toAdd := by
      apply finprod_congr
      intro v₀
      let vK := HeightOneSpectrum.adicAbv K v₀
      let hvK : vK.IsNontrivial :=
        RayClass.adicAbv_isNontrivial v₀
      let :=
        completionTensorDecomposition_extensionFintype
          (K := K) (L := L) vK hvK
      let eAbove :=
        finitePlaceExtensionEquivAbove
          (K := K) (L := L) v₀
      let : Fintype {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v₀} :=
        Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
      let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v₀},
          Algebra (v₀.adicCompletion K) (W.val.adicCompletion L) :=
        fun W =>
          (finitePlaceAdicCompletionMap
            K L v₀ W).toAlgebra
      calc
        NumberField.finitePrimeNorm v₀ ^
              (FiniteIdeleGroup.localOrder v₀
                (finiteComponent v₀ (norm K L a))).toAdd =
            NumberField.finitePrimeNorm v₀ ^
              (∑ W : {W : HeightOneSpectrum (𝓞 L) //
                    _root_.finitePlaceBelow (K := K) W = v₀},
                (W.val.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
                  (FiniteIdeleGroup.localOrder W.val
                    (finiteComponent W.val a)).toAdd) := by
          rw [finiteComponentOrder_norm K L v₀ a]
        _ =
            ∏ W : {W : HeightOneSpectrum (𝓞 L) //
                _root_.finitePlaceBelow (K := K) W = v₀},
              NumberField.finitePrimeNorm v₀ ^
                ((W.val.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
                  (FiniteIdeleGroup.localOrder W.val
                    (finiteComponent W.val a)).toAdd) := by
          simpa using
            zpow_finset_sum
              (NumberField.finitePrimeNorm v₀)
              Finset.univ
              (fun W : {W : HeightOneSpectrum (𝓞 L) //
                  _root_.finitePlaceBelow (K := K) W = v₀} =>
                (W.val.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
                  (FiniteIdeleGroup.localOrder W.val
                    (finiteComponent W.val a)).toAdd)
        _ =
            ∏ W : {W : HeightOneSpectrum (𝓞 L) //
                _root_.finitePlaceBelow (K := K) W = v₀},
              NumberField.finitePrimeNorm W.val ^
                (FiniteIdeleGroup.localOrder W.val
                  (finiteComponent W.val a)).toAdd := by
          apply Finset.prod_congr rfl
          intro W _
          rw [zpow_mul, zpow_natCast,
            ← primeNorm_above (K := K) (L := L) v₀ W]
        _ =
            ∏ᶠ W : {W : HeightOneSpectrum (𝓞 L) //
                _root_.finitePlaceBelow (K := K) W = v₀},
              NumberField.finitePrimeNorm W.val ^
                (FiniteIdeleGroup.localOrder W.val
                  (finiteComponent W.val a)).toAdd :=
          (finprod_eq_prod_of_fintype _).symm
    _ =
        ∏ᶠ W : HeightOneSpectrum (𝓞 L),
          NumberField.finitePrimeNorm W ^
            (FiniteIdeleGroup.localOrder W
              (finiteComponent W a)).toAdd :=
      finprod_over_fibers
        (_root_.finitePlaceBelow (K := K))
        (fun W : HeightOneSpectrum (𝓞 L) =>
          NumberField.finitePrimeNorm W ^
            (FiniteIdeleGroup.localOrder W
              (finiteComponent W a)).toAdd)
        hfinite

omit [FiniteDimensional K L] in
/-- Extending a prime fractional ideal raises its positive absolute norm
to the degree of the number-field extension. -/
theorem fractionalIdealAbsoluteNorm_extension_prime
    (v₀ : HeightOneSpectrum (𝓞 K)) :
    NumberField.fractionalIdealAbsoluteNorm
        (FractionalIdealGroup.extension K L
          (finitePrimeFractionalIdeal v₀)) =
      NumberField.fractionalIdealAbsoluteNorm
          (finitePrimeFractionalIdeal v₀) ^
        Module.finrank K L := by
  let : Algebra
      (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) :=
    FractionRing.liftAlgebra _ _
  have hfinrank :
      Module.finrank
          (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) =
        Module.finrank K L := by
    exact
      Algebra.finrank_eq_of_equiv_equiv
        (FractionRing.algEquiv (𝓞 K) K).toRingEquiv
        (FractionRing.algEquiv (𝓞 L) L).toRingEquiv
        (by
          ext x
          exact IsFractionRing.algEquiv_commutes
            (FractionRing.algEquiv (𝓞 K) K)
            (FractionRing.algEquiv (𝓞 L) L) x)
  have hIdeal :
      Ideal.absNorm
          (v₀.asIdeal.map
            (algebraMap (𝓞 K) (𝓞 L))) =
        Ideal.absNorm v₀.asIdeal ^ Module.finrank K L := by
    simpa only [
      ← IsFractionRing.finrank_eq
        (𝓞 K) (FractionRing (𝓞 K))
        (𝓞 L) (FractionRing (𝓞 L)),
      hfinrank] using
      (Ideal.absNorm_algebraMap
        (𝓞 K) (𝓞 L) v₀.asIdeal)
  have hFractional :
      FractionalIdeal.absNorm
          ((FractionalIdealGroup.extension K L
              (finitePrimeFractionalIdeal v₀) :
                NumberFieldFractionalIdealGroup L) :
            FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
        FractionalIdeal.absNorm
            ((finitePrimeFractionalIdeal v₀ :
                NumberFieldFractionalIdealGroup K) :
              FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^
          Module.finrank K L := by
    have hprime :
        ((finitePrimeFractionalIdeal v₀ : NumberFieldFractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
          (v₀.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := rfl
    rw [FractionalIdealGroup.extension_prime_val,
      FractionalIdeal.coeIdeal_absNorm, hprime,
      FractionalIdeal.coeIdeal_absNorm]
    exact_mod_cast hIdeal
  apply Units.ext
  apply NNReal.eq
  change
    ((FractionalIdeal.absNorm
        ((FractionalIdealGroup.extension K L
            (finitePrimeFractionalIdeal v₀) :
              NumberFieldFractionalIdealGroup L) :
          FractionalIdeal (nonZeroDivisors (𝓞 L)) L) : ℚ) : ℝ) =
      ((FractionalIdeal.absNorm
          ((finitePrimeFractionalIdeal v₀ :
              NumberFieldFractionalIdealGroup K) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) ^
        Module.finrank K L
  exact_mod_cast hFractional

omit [FiniteDimensional K L] in
/-- Extension of a nonzero fractional ideal raises its positive absolute
norm to the degree of the number-field extension. -/
private theorem fractionalIdealAbsoluteNorm_extension
    (I : NumberFieldFractionalIdealGroup K) :
    NumberField.fractionalIdealAbsoluteNorm
        (FractionalIdealGroup.extension K L I) =
      NumberField.fractionalIdealAbsoluteNorm I ^
        Module.finrank K L := by
  let left :
      NumberFieldFractionalIdealGroup K →* ℝ≥0ˣ :=
    (NumberField.fractionalIdealAbsoluteNorm (K := L)).comp
      (FractionalIdealGroup.extension K L)
  let right :
      NumberFieldFractionalIdealGroup K →* ℝ≥0ˣ :=
    (powMonoidHom (Module.finrank K L) :
      ℝ≥0ˣ →* ℝ≥0ˣ).comp
        (NumberField.fractionalIdealAbsoluteNorm (K := K))
  have hprime (v₀ : HeightOneSpectrum (𝓞 K)) :
      left (finitePrimeFractionalIdeal v₀) =
        right (finitePrimeFractionalIdeal v₀) := by
    simpa only [left, right, MonoidHom.comp_apply,
      powMonoidHom_apply] using
      fractionalIdealAbsoluteNorm_extension_prime
        (K := K) (L := L) v₀
  obtain ⟨e, rfl⟩ :=
    NumberFieldFractionalIdealGroup.factorization_surjective
      (K := K) I
  change
    left (NumberFieldFractionalIdealGroup.factorization e) =
      right (NumberFieldFractionalIdealGroup.factorization e)
  rw [NumberFieldFractionalIdealGroup.factorization,
    ClassFieldTheory.FractionalIdealFactorization.factorization,
    MonoidHom.mk'_apply, map_finsuppProd,
    map_finsuppProd]
  apply Finsupp.prod_congr
  intro v₀ _
  simpa only [ClassFieldTheory.FractionalIdealFactorization.primePowerHom,
    finitePrimeFractionalIdeal,
    MonoidHom.mk'_apply, toAdd_ofAdd, map_zpow] using
    congrArg
      (fun z : ℝ≥0ˣ => z ^ e.toAdd v₀)
      (hprime v₀)

/-- Scalar extension raises the finite positive idele norm to the degree
of the number-field extension. -/
theorem finiteAbsoluteNorm_extension
    (a : IdeleGroup K) :
    FiniteIdeleGroup.absoluteNorm
        (IdeleGroup.finiteCoordinates (extension K L a)) =
      FiniteIdeleGroup.absoluteNorm (IdeleGroup.finiteCoordinates a) ^
        Module.finrank K L := by
  rw [FiniteIdeleGroup.absoluteNorm_eq_fractionalIdealAbsoluteNorm,
    show FiniteIdeleGroup.fractionalIdeal (IdeleGroup.finiteCoordinates (extension K L a)) =
      FractionalIdealGroup.extension K L
        (FiniteIdeleGroup.fractionalIdeal (IdeleGroup.finiteCoordinates a)) by
      change IdeleGroup.fractionalIdeal (extension K L a) =
        FractionalIdealGroup.extension K L
          (IdeleGroup.fractionalIdeal a)
      exact IdeleGroup.fractionalIdeal_extension K L a,
    fractionalIdealAbsoluteNorm_extension,
    ← FiniteIdeleGroup.absoluteNorm_eq_fractionalIdealAbsoluteNorm]

end IdeleGroup

end
