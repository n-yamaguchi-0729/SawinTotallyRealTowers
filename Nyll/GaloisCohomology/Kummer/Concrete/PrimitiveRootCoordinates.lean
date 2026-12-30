/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Coordinates on roots of unity

Primitive roots identify additive residue classes with roots of unity. These
coordinates respect reduction and the actual cyclotomic Galois action.
-/

@[expose] public section

namespace KummerTheory
universe u
variable {Ω : Type u} [Field Ω]

/-- The root of unity represented by a residue class through the chosen primitive root. -/
noncomputable def primitiveRootCoordinate {n : ℕ} {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ n) (a : ZMod n) : Ωˣ :=
  (hζ.zmodEquivZPowers a).toMul.val

/-- The supplied primitive-root coordinate as an additive coefficient map. -/
noncomputable def primitiveRootCoordinateAddHom {n : ℕ} {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ n) : ZMod n →+ Additive Ωˣ :=
  (Subgroup.subtype (Subgroup.zpowers ζ)).toAdditive.comp
    hζ.zmodEquivZPowers.toAddMonoidHom

theorem primitiveRootCoordinate_injective {n : ℕ} {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ n) :
    Function.Injective (primitiveRootCoordinate hζ) := by
  intro a b h
  apply hζ.zmodEquivZPowers.injective
  change (hζ.zmodEquivZPowers a).toMul = (hζ.zmodEquivZPowers b).toMul
  exact Subtype.ext h

theorem primitiveRootCoordinate_natCast {n : ℕ} {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ n) (a : ℕ) :
    primitiveRootCoordinate hζ (a : ZMod n) = ζ ^ a :=
  congrArg (fun z : Additive (Subgroup.zpowers ζ) => z.toMul.val)
    (hζ.zmodEquivZPowers_apply_natCast a)

/-- The supplied coordinate retains the signed exponent of an
integer divisor degree, including negative degrees. -/
theorem primitiveRootCoordinate_intCast {n : ℕ} {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ n) (a : ℤ) :
    primitiveRootCoordinate hζ (a : ZMod n) = ζ ^ a :=
  congrArg (fun z : Additive (Subgroup.zpowers ζ) => z.toMul.val)
    (hζ.zmodEquivZPowers_apply_intCast a)

theorem primitiveRootCoordinate_eq_pow_val {n : ℕ} [NeZero n] {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ n) (a : ZMod n) :
    primitiveRootCoordinate hζ a = ζ ^ a.val := by
  calc
    primitiveRootCoordinate hζ a = primitiveRootCoordinate hζ (a.val : ZMod n) :=
      congrArg _ (ZMod.natCast_zmod_val a).symm
    _ = ζ ^ a.val := primitiveRootCoordinate_natCast hζ a.val

/-- Primitive-root coordinates commute with a field embedding and its
actual map on units. In particular a supplied coherent root is preserved. -/
theorem primitiveRootCoordinate_map
    {Ω' : Type*} [Field Ω'] {n : ℕ} [NeZero n] {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ n) (f : Ω →+* Ω') (a : ZMod n) :
    Units.map f.toMonoidHom (primitiveRootCoordinate hζ a) =
      primitiveRootCoordinate
        (hζ.map_of_injective (Units.map_injective (f := f.toMonoidHom) f.injective)) a := by
  rw [primitiveRootCoordinate_eq_pow_val, map_pow, primitiveRootCoordinate_eq_pow_val]

theorem primitiveRootCoordinate_add {n : ℕ} {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ n) (a b : ZMod n) :
    primitiveRootCoordinate hζ (a + b) =
      primitiveRootCoordinate hζ a * primitiveRootCoordinate hζ b :=
  congrArg (fun z : Additive (Subgroup.zpowers ζ) => z.toMul.val)
    (hζ.zmodEquivZPowers.map_add a b)

theorem primitiveRootCoordinate_pow_eq_one {n : ℕ} {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ n) (a : ZMod n) :
    primitiveRootCoordinate hζ a ^ n = 1 := by
  have hle : Subgroup.zpowers ζ ≤ rootsOfUnity n Ω :=
    Subgroup.zpowers_le_of_mem hζ.pow_eq_one
  exact hle (hζ.zmodEquivZPowers a).toMul.property

theorem primitiveRootCoordinate_surjective_roots {n : ℕ} [NeZero n] {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ n) (z : Ωˣ) (hz : z ^ n = 1) :
    ∃ a : ZMod n, primitiveRootCoordinate hζ a = z := by
  obtain ⟨a, _, ha⟩ := hζ.eq_pow_of_mem_rootsOfUnity (mem_rootsOfUnity n z |>.mpr hz)
  exact ⟨a, (primitiveRootCoordinate_natCast hζ a).trans ha⟩

theorem primitiveRootCoordinate_reduction
    (N n m : ℕ) [NeZero N] [NeZero n] (hN : N = n * m) {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ N) (a : ZMod N) :
    primitiveRootCoordinate hζ a ^ m =
      primitiveRootCoordinate (hζ.pow (Nat.pos_of_neZero N) (hN.trans (Nat.mul_comm n m)))
        (ZMod.castHom (by rw [hN]; exact dvd_mul_right n m) (ZMod n) a) := by
  have hcast : ZMod.castHom (by rw [hN]; exact dvd_mul_right n m) (ZMod n) a =
      (a.val : ZMod n) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [map_natCast]
  rw [hcast, primitiveRootCoordinate_eq_pow_val, primitiveRootCoordinate_natCast,
    pow_right_comm]

theorem primitiveRootCoordinate_cyclotomic
    (p : ℕ) [Fact p.Prime]
    [∀ i : ℕ, HasEnoughRootsOfUnity Ω (p ^ i)]
    (n : ℕ) {ζ : Ωˣ} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (g : Ω ≃+* Ω) (a : ZMod (p ^ n)) :
    Units.map g.toMonoidHom (primitiveRootCoordinate hζ a) =
      primitiveRootCoordinate hζ
        ((cyclotomicCharacter Ω p g : PadicInt p).toZModPow n * a) := by
  let b : ZMod (p ^ n) := (cyclotomicCharacter Ω p g : PadicInt p).toZModPow n
  have hζfield : (ζ : Ω) ^ (p ^ n) = 1 :=
    congrArg (fun x : Ωˣ => (x : Ω)) hζ.pow_eq_one
  have hgζ : Units.map g.toMonoidHom ζ = ζ ^ b.val := by
    apply Units.ext
    exact cyclotomicCharacter.spec p g (ζ : Ω) hζfield
  change Units.map g.toMonoidHom (primitiveRootCoordinate hζ a) =
    primitiveRootCoordinate hζ (b * a)
  rw [primitiveRootCoordinate_eq_pow_val hζ a, map_pow, hgζ, ← pow_mul]
  symm
  calc
    primitiveRootCoordinate hζ (b * a) =
        primitiveRootCoordinate hζ ((b.val * a.val : ℕ) : ZMod (p ^ n)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    _ = ζ ^ (b.val * a.val) := primitiveRootCoordinate_natCast hζ _

end KummerTheory
