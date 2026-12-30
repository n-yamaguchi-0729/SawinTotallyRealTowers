/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Degree.NormConjugation
public import Nyll.GaloisCohomology.Cyclic.IntegralUniverseCohomology
public import Nyll.GaloisCohomology.Cyclic.IntegralNormKernelVanishing
public import Nyll.GaloisCohomology.GroupTheory.RepresentationPowers
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.CoreFrobeniusNorm
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Nyll.GaloisCohomology.Cyclic.NormKernelVanishing

/-!
# Universal norm descent

This module contains the representation-theoretic lifting and correction
calculation used by the abstract reciprocity construction, together with
the norm, action, and iterate identities it requires.
-/

@[expose] public section

universe u v uG uA

namespace ClassFormation

open KummerTheory
open CyclicCohomology



noncomputable section

open CategoryTheory
open scoped BigOperators

/-- The norm over a finite normal subgroup commutes with every ambient
group action.  This is the equivariance used when the construction applies the norm
to equation `(*)`. -/
private theorem restricted_norm_action
    {R : Type uG} [Group R] (H : Subgroup R) [H.Normal] [Fintype H]
    (B : Rep.{uA} ℤ R) (r : R) (x : B.V) :
    (∑ h : H, B.ρ h.val (B.ρ r x)) =
      B.ρ r (∑ h : H, B.ρ h.val x) := by
  rw [map_sum]
  let e : H ≃ H := (MulAut.conjNormal r).symm.toEquiv
  calc
    (∑ h : H, B.ρ h.val (B.ρ r x)) =
        ∑ h : H, B.ρ r (B.ρ (e h).val x) := by
      apply Finset.sum_congr rfl
      intro h _
      have he : (e h).val = r⁻¹ * h.val * r := by
        exact MulAut.conjNormal_symm_apply r h
      calc
        B.ρ h.val (B.ρ r x) = B.ρ (h.val * r) x := by
          rw [map_mul]
          rfl
        _ = B.ρ (r * (e h).val) x := by
          rw [he]
          rw [mul_assoc, mul_inv_cancel_left]
        _ = B.ρ r (B.ρ (e h).val x) := by
          rw [map_mul]
          rfl
    _ = ∑ h : H, B.ρ r (B.ρ h.val x) := by
      exact e.sum_comp (fun h : H => B.ρ r (B.ρ h.val x))

private theorem restricted_rep_norm_action
    {R : Type uG} [Group R] (H : Subgroup R) [H.Normal] [Fintype H]
    (B : Rep.{uA} ℤ R) (r : R) (x : B.V) :
    let U : Rep.{uA} ℤ H := Rep.res H.subtype B
    U.norm.asHom.hom (B.ρ r x) = B.ρ r (U.norm.asHom.hom x) := by
  intro U
  have hnorm (y : B.V) : U.norm.asHom.hom y = ∑ h : H, B.ρ h.val y :=
    LinearMap.sum_apply Finset.univ (fun h : H => B.ρ h.val) y
  calc
    U.norm.asHom.hom (B.ρ r x) = ∑ h : H, B.ρ h.val (B.ρ r x) := hnorm _
    _ = B.ρ r (∑ h : H, B.ρ h.val x) := restricted_norm_action H B r x
    _ = B.ρ r (U.norm.asHom.hom x) := congrArg (B.ρ r) (hnorm x).symm

/-- Transport the ordinary conjugation action back to a field stabilized
by that conjugation. -/
noncomputable def conjugateStableAction
    {R : Type uG} [Group R] [TopologicalSpace R] [ContinuousMul R]
    (B : Rep.{uA} ℤ R) (F : ClosedSubgroup R) (s : R)
    (hF : conjugateClosedSubgroup F s = F)
    (a : ambientFixedAddSubgroup B F) : ambientFixedAddSubgroup B F :=
  hF ▸ conjugateFixedElement B F s a

private theorem transport_fixed_coe
    {R : Type uG} [Group R] [TopologicalSpace R]
    (B : Rep.{uA} ℤ R) (F' F : ClosedSubgroup R) (h : F' = F)
    (a : ambientFixedAddSubgroup B F') :
    (((h ▸ a : ambientFixedAddSubgroup B F) : B.V)) = a.val := by
  cases h
  rfl

private theorem relativeNorm_transport_coe
    {R : Type uG} [Group R] [TopologicalSpace R]
    (B : Rep.{uA} ℤ R)
    (F' E' F E : ClosedSubgroup R)
    (hF : F' = F) (hE : E' = E)
    (hE'F' : E'.toSubgroup ≤ F'.toSubgroup)
    (hEF : E.toSubgroup ≤ F.toSubgroup)
    [Finite (F'.toSubgroup ⧸ extensionSubgroup F' E' hE'F')]
    [Finite (F.toSubgroup ⧸ extensionSubgroup F E hEF)]
    (a : ambientFixedAddSubgroup B E') :
    ((relativeNorm B F E hEF (hE ▸ a) : ambientFixedAddSubgroup B F) : B.V) =
      ((relativeNorm B F' E' hE'F' a : ambientFixedAddSubgroup B F') : B.V) := by
  cases hF
  cases hE
  rfl

/-- The conjugation-stable action agrees with its ambient action after coercion. -/
@[simp]
theorem conjugateStableAction_coe
    {R : Type uG} [Group R] [TopologicalSpace R] [ContinuousMul R]
    (B : Rep.{uA} ℤ R) (F : ClosedSubgroup R) (s : R)
    (hF : conjugateClosedSubgroup F s = F)
    (a : ambientFixedAddSubgroup B F) :
    ((conjugateStableAction B F s hF a : ambientFixedAddSubgroup B F) : B.V) =
      B.ρ s⁻¹ a.val := by
  exact transport_fixed_coe B _ F hF _

/-- Relative norm is equivariant for a conjugation stabilizing both
fields in the tower. -/
theorem relativeNorm_conjugateStableAction
    {R : Type uG} [Group R] [TopologicalSpace R] [ContinuousMul R]
    (B : Rep.{uA} ℤ R) (F E : ClosedSubgroup R)
    (hEF : E.toSubgroup ≤ F.toSubgroup) (s : R)
    [Finite (F.toSubgroup ⧸ extensionSubgroup F E hEF)]
    (hF : conjugateClosedSubgroup F s = F)
    (hE : conjugateClosedSubgroup E s = E)
    (a : ambientFixedAddSubgroup B E) :
    relativeNorm B F E hEF (conjugateStableAction B E s hE a) =
      conjugateStableAction B F s hF (relativeNorm B F E hEF a) := by
  let hConj := conjugateClosedSubgroup_mono hEF s
  let : Finite ((conjugateClosedSubgroup F s).toSubgroup ⧸
      extensionSubgroup (conjugateClosedSubgroup F s)
        (conjugateClosedSubgroup E s) hConj) :=
    finite_conjugateExtension F E hEF s
  have hs := congrArg Subtype.val
    (relativeNorm_conjugate_apply B F E hEF s a)
  apply Subtype.ext
  calc
    ((relativeNorm B F E hEF (conjugateStableAction B E s hE a) :
        ambientFixedAddSubgroup B F) : B.V) =
        ((relativeNorm B (conjugateClosedSubgroup F s)
          (conjugateClosedSubgroup E s) hConj
          (conjugateFixedElement B E s a) :
            ambientFixedAddSubgroup B (conjugateClosedSubgroup F s)) : B.V) := by
      exact relativeNorm_transport_coe B
        (conjugateClosedSubgroup F s) (conjugateClosedSubgroup E s) F E
        hF hE hConj hEF (conjugateFixedElement B E s a)
    _ = ((conjugateFixedElement B F s (relativeNorm B F E hEF a) :
          ambientFixedAddSubgroup B (conjugateClosedSubgroup F s)) : B.V) := hs
    _ = ((conjugateStableAction B F s hF (relativeNorm B F E hEF a) :
          ambientFixedAddSubgroup B F) : B.V) :=
      (transport_fixed_coe B _ F hF _).symm

/-- The cohomological calculation in the first half of the universal norm-descent lemma.

The hypothesis `hstar` is precisely equation `(*)`: it says that
the class of `u` in coinvariants is fixed by `φ`.  The conclusion is not
assumed: `H⁰=0` first produces the barred lifts, and `H⁻¹=0` then produces
the correction term `y` appearing. -/
theorem universalNormDescent_cyclic_lift_and_correction
    {R : Type uG} [Group R] (H : Subgroup R) [H.Normal] [Fintype H]
    (B : Rep.{uA} ℤ R) (g : H) (hg : ∀ q, q ∈ Subgroup.zpowers g)
    (hzero0 :
      let U : Rep.{uA} ℤ H := Rep.res H.subtype B
      Limits.IsZero (IntegralGroupCohomology.Universe.tate U 0))
    (hzeroMinusOne :
      let U : Rep.{uA} ℤ H := Rep.res H.subtype B
      Limits.IsZero (IntegralGroupCohomology.Universe.tate U (-1)))
    {ι : Type v} (s : Finset ι) (φ : R) (τ : ι → R)
    (u : B.V) (uᵢ : ι → B.V)
    (huFixed : ∀ q : H, B.ρ q.val u = u)
    (huᵢFixed : ∀ (i : ι) (q : H), B.ρ q.val (uᵢ i) = uᵢ i)
    (hstar : B.ρ φ u - u =
      ∑ i ∈ s, (B.ρ (τ i) (uᵢ i) - uᵢ i)) :
    ∃ (uBar : B.V) (uBarᵢ : ι → B.V) (y : B.V),
      (∑ q : H, B.ρ q.val uBar) = u ∧
      (∀ i, (∑ q : H, B.ρ q.val (uBarᵢ i)) = uᵢ i) ∧
      B.ρ g.val y - y =
        B.ρ φ uBar - uBar -
          ∑ i ∈ s, (B.ρ (τ i) (uBarᵢ i) - uBarᵢ i) := by
  let U : Rep.{uA} ℤ H := Rep.res H.subtype B
  have huGenerator : U.ρ g u = u := huFixed g
  have huLift : ∃ z : B.V, U.norm.asHom.hom z = u :=
    IntegralGroupCohomology.Universe.exists_norm_eq_of_tate_isZero U g hg hzero0 u huGenerator
  obtain ⟨uBar, huBar⟩ := huLift
  have huᵢGenerator (i : ι) : U.ρ g (uᵢ i) = uᵢ i := huᵢFixed i g
  have huᵢLift (i : ι) : ∃ z : B.V, U.norm.asHom.hom z = uᵢ i :=
    IntegralGroupCohomology.Universe.exists_norm_eq_of_tate_isZero U g hg hzero0
      (uᵢ i) (huᵢGenerator i)
  choose uBarᵢ huBarᵢ using huᵢLift
  let delta : B.V :=
    B.ρ φ uBar - uBar -
      ∑ i ∈ s, (B.ρ (τ i) (uBarᵢ i) - uBarᵢ i)
  have hdeltaNorm : U.norm.asHom.hom delta = 0 := by
    calc
      U.norm.asHom.hom delta =
          U.norm.asHom.hom (B.ρ φ uBar) - U.norm.asHom.hom uBar -
            ∑ i ∈ s,
              (U.norm.asHom.hom (B.ρ (τ i) (uBarᵢ i)) -
                U.norm.asHom.hom (uBarᵢ i)) := by
        dsimp [delta]
        rw [map_sub, map_sub, map_sum]
        simp_rw [map_sub]
      _ = B.ρ φ u - u -
          ∑ i ∈ s, (B.ρ (τ i) (uᵢ i) - uᵢ i) := by
        rw [restricted_rep_norm_action H B φ uBar, huBar]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [restricted_rep_norm_action H B (τ i) (uBarᵢ i), huBarᵢ i]
      _ = 0 := by rw [hstar, sub_self]
  obtain ⟨y, hy⟩ :=
    IntegralGroupCohomology.Universe.normKernel_of_tate_isZero
      U g hg hzeroMinusOne delta hdeltaNorm
  refine ⟨uBar, uBarᵢ, y, ?_, ?_, ?_⟩
  · simpa [U, Rep.norm, Representation.norm] using huBar
  · intro i
    simpa [U, Rep.norm, Representation.norm] using huBarᵢ i
  · simpa [U, delta] using hy

/-- Enumerate the norm of a finite cyclic representation by the first
n powers of a specified generator. -/
theorem rep_norm_eq_generatorPowerSum
    {Q : Type uG} [Group Q] [Fintype Q]
    (B : Rep.{uA} ℤ Q) (g : Q) (hg : ∀ q, q ∈ Subgroup.zpowers g)
    (n : ℕ) (hcard : Fintype.card Q = n) (x : B.V) :
    B.norm.asHom.hom x = ∑ i : Fin n, B.ρ (g ^ i.val) x := by
  classical
  have horder : orderOf g = n := by
    calc
      orderOf g = Nat.card Q :=
        orderOf_eq_card_of_forall_mem_zpowers hg
      _ = Fintype.card Q := Nat.card_eq_fintype_card
      _ = n := hcard
  let e : Fin n ≃ Q := Equiv.ofBijective (fun i => g ^ i.val) (by
    constructor
    · intro i j hij
      apply Fin.ext
      have hmod : i.val ≡ j.val [MOD orderOf g] :=
        (pow_eq_pow_iff_modEq).mp hij
      rw [horder] at hmod
      exact hmod.eq_of_lt_of_lt i.isLt j.isLt
    · intro q
      have himage :
          Finset.image (fun i => g ^ i) (Finset.range n) = Finset.univ := by
        rw [← horder]
        exact IsCyclic.image_range_orderOf hg
      have hq : q ∈ Finset.image (fun i => g ^ i) (Finset.range n) := by
        rw [himage]
        exact Finset.mem_univ q
      obtain ⟨i, hi, hiq⟩ := Finset.mem_image.mp hq
      exact ⟨⟨i, Finset.mem_range.mp hi⟩, hiq⟩)
  have hsum : (∑ q : Q, B.ρ q x) =
      ∑ i : Fin n, B.ρ (g ^ i.val) x :=
    (e.sum_comp (fun q : Q => B.ρ q x)).symm
  simpa [Rep.norm, Representation.norm] using hsum

/-- Replace the generator action in the preceding norm formula by a
pointwise equal endomorphism and enumerate its iterates. -/
theorem rep_norm_eq_generatorIterateSum
    {Q : Type uG} [Group Q] [Fintype Q]
    (B : Rep.{uA} ℤ Q) (g : Q) (hg : ∀ q, q ∈ Subgroup.zpowers g)
    (n : ℕ) (hcard : Fintype.card Q = n)
    (f : B.V → B.V) (hf : ∀ z, B.ρ g z = f z) (x : B.V) :
    B.norm.asHom.hom x = ∑ i : Fin n, (f^[i.val]) x := by
  rw [rep_norm_eq_generatorPowerSum B g hg n hcard x]
  apply Finset.sum_congr rfl
  intro i _
  rw [rep_action_pow_eq_iterate]
  exact congrFun (congrArg (fun h : B.V → B.V => h^[i.val]) (funext hf)) x

end

end ClassFormation
