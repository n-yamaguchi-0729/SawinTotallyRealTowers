/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Extending the coefficient field of Laurent series

The same coefficient homomorphism applies to residue rings and fields.
For a field extension, induction on field generators gives stability under
automorphisms of the larger coefficient field over the smaller one.
-/

@[expose] public noncomputable section

namespace ModularCurve

section

variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]

/-- Apply a ring homomorphism to the coefficients of a Laurent series. -/
def coeffMap (φ : A →+* B) : LaurentSeries A →+* LaurentSeries B :=
  { toFun := fun x ↦ HahnSeries.map x φ
    map_mul' := fun _ _ ↦ HahnSeries.map_mul φ.toNonUnitalRingHom
    map_add' := fun _ _ ↦ HahnSeries.map_add φ.toAddMonoidHom
    map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
    map_zero' := HahnSeries.map_zero φ.toZeroHom }

@[simp]
theorem coeffMap_coeff (φ : A →+* B) (x : LaurentSeries A) (i : ℤ) :
    (coeffMap φ x).coeff i = φ (x.coeff i) := rfl

@[simp]
theorem coeffMap_single (φ : A →+* B) (i : ℤ) (a : A) :
    coeffMap φ (HahnSeries.single i a) = HahnSeries.single i (φ a) :=
  HahnSeries.map_single (a := i) (r := a) φ.toZeroHom

theorem coeffMap_comp (ψ : B →+* D) (φ : A →+* B) :
    (coeffMap ψ).comp (coeffMap φ) = coeffMap (ψ.comp φ) :=
  RingHom.ext fun _ ↦ HahnSeries.ext rfl

@[simp]
theorem coeffMap_id : coeffMap (RingHom.id A) = RingHom.id (LaurentSeries A) :=
  RingHom.ext fun _ ↦ HahnSeries.ext rfl

end

variable {K L : Type*} [Field K] [Field L]

theorem algebraMap_laurentSeries_eq_single (L : Type*) [Field L] (c : L) :
    algebraMap L (LaurentSeries L) c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

theorem coeffMap_algebraMap (φ : K →+* L) (a : K) :
    coeffMap φ (algebraMap K (LaurentSeries K) a) =
      algebraMap L (LaurentSeries L) (φ a) := by
  simp only [algebraMap_laurentSeries_eq_single, coeffMap_single]

variable [Algebra K L]

/-- Extend the constants of an intermediate field of Laurent series. -/
def laurentBaseChange (L : Type*) [Field L] [Algebra K L]
    (F : IntermediateField K (LaurentSeries K)) : IntermediateField L (LaurentSeries L) :=
  IntermediateField.adjoin L (Set.range fun z : F ↦ coeffMap (algebraMap K L) z.val)

theorem coeffEmb_mem_laurentBaseChange (F : IntermediateField K (LaurentSeries K))
    (z : F) : coeffMap (algebraMap K L) z.val ∈ laurentBaseChange L F :=
  IntermediateField.subset_adjoin _ _ ⟨z, rfl⟩

theorem coeffMap_mem_laurentBaseChange (σ : L ≃ₐ[K] L)
    {F : IntermediateField K (LaurentSeries K)} {x : LaurentSeries L}
    (hx : x ∈ laurentBaseChange L F) :
    coeffMap σ.toRingEquiv.toRingHom x ∈ laurentBaseChange L F := by
  induction hx using IntermediateField.adjoin_induction with
  | mem _ h =>
      obtain ⟨z, rfl⟩ := h
      have hfix : coeffMap σ.toRingEquiv.toRingHom (coeffMap (algebraMap K L) z.val) =
          coeffMap (algebraMap K L) z.val := by
        ext i
        exact σ.commutes (z.val.coeff i)
      rw [hfix]
      exact coeffEmb_mem_laurentBaseChange F z
  | algebraMap a =>
      rw [coeffMap_algebraMap]
      exact (laurentBaseChange L F).algebraMap_mem _
  | add _ _ _ _ h₁ h₂ =>
      rw [map_add]
      exact add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ =>
      rw [map_mul]
      exact mul_mem h₁ h₂
  | inv _ _ ih =>
      rw [map_inv₀]
      exact inv_mem ih

end ModularCurve

end
