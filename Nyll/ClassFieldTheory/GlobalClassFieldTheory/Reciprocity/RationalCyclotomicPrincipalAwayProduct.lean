/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicRamifiedArtin
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicUnramifiedArtin
public import Mathlib.Algebra.BigOperators.Finprod
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Basic
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Rational
public import Nyll.GaloisCohomology.Kummer.Concrete.Cyclotomic.RationalCyclotomicField

/-!
# Away-from-p factors of a rational cyclotomic principal idele

For the cyclotomic level `p ^ k`, this file reindexes the actual chosen
finite-place Artin characters over rational primes.  Away from `p`, the
unramified formula makes the multiplicative support lie in the ordinary
finite prime factorization support of the principal rational number.

The final theorem separates the genuine `p`-factor from the explicit
away-from-`p` finite product.  The construction also applies to `k = 0`.
-/



@[expose] public section

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open Function

attribute [local instance] rationalCyclotomicPrimeFact

local instance (m : ℕ+) : NeZero (m : ℕ) :=
  ⟨m.ne_zero⟩

attribute [local instance]
  KummerTheory.rationalCyclotomicPrimePowerNumberField
  KummerTheory.rationalCyclotomicPrimePowerFiniteDimensional
  KummerTheory.rationalCyclotomicPrimePowerIsGalois
  KummerTheory.rationalCyclotomicPrimePowerIsAbelianGalois

noncomputable local instance
    rationalCyclotomicPrincipalLevelFiniteDimensional
    (m : ℕ+) :
    FiniteDimensional ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
  KummerTheory.rationalCyclotomicLevelFiniteDimensional m

noncomputable local instance
    rationalCyclotomicPrincipalLevelIsAbelianGalois
    (m : ℕ+) :
    IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
  KummerTheory.rationalCyclotomicLevelIsAbelianGalois m

/-- The cyclotomic coordinate of the principal idele's chosen Artin symbol
at a rational height-one prime. -/
noncomputable def rationalCyclotomicPrincipalHeightOneCharacter
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    (ZMod (p.val ^ k))ˣ :=
  IsCyclotomicExtension.Rat.galEquivZMod
    (p.val ^ k)
    (KummerTheory.rationalCyclotomicLevel
      ⟨p.val ^ k, pow_pos p.property.pos k⟩)
    (hK :=
      KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
        ⟨p.val ^ k, pow_pos p.property.pos k⟩)
    (chosenFinitePlaceArtinMonoidHom
      (K := ℚ)
      (L :=
        KummerTheory.rationalCyclotomicLevel
          ⟨p.val ^ k, pow_pos p.property.pos k⟩)
      v
      (IdeleGroup.finiteComponent v
        (IdeleGroup.principalIdele ℚ x)))

/-- The named height-one character is the cyclotomic coordinate of the
chosen finite-place Artin symbol. -/
theorem rationalCyclotomicPrincipalHeightOneCharacter_spec
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    rationalCyclotomicPrincipalHeightOneCharacter p k x v =
      IsCyclotomicExtension.Rat.galEquivZMod
        (p.val ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.val ^ k, pow_pos p.property.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.val ^ k, pow_pos p.property.pos k⟩)
        (chosenFinitePlaceArtinMonoidHom
          (K := ℚ)
          (L :=
            KummerTheory.rationalCyclotomicLevel
              ⟨p.val ^ k, pow_pos p.property.pos k⟩)
          v
          (IdeleGroup.finiteComponent v
            (IdeleGroup.principalIdele ℚ x))) := by
  dsimp (config := { instances := true }) only
    [rationalCyclotomicPrincipalHeightOneCharacter, inferInstance]

/-- The genuine chosen finite-place Artin character of the rational
principal idele at the prime `q`, evaluated in the `p ^ k` cyclotomic
coordinate. -/
noncomputable def rationalCyclotomicPrincipalFinitePlaceCharacter
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) (q : Nat.Primes) :
    (ZMod (p.val ^ k))ˣ :=
  rationalCyclotomicPrincipalHeightOneCharacter p k x
    ((Rat.HeightOneSpectrum.primesEquiv
      (R := 𝓞 ℚ)).symm q)

private theorem rationalCyclotomicPrincipalFinitePlaceCharacter_spec
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) (q : Nat.Primes) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x q =
      rationalCyclotomicPrincipalHeightOneCharacter p k x
        ((Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ)).symm q) := by
  rfl

/-- The named rational-prime character is exactly the cyclotomic
coordinate of the chosen finite-place Artin symbol. -/
theorem
    rationalCyclotomicPrincipalFinitePlaceCharacter_chosenArtin_spec
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) (q : Nat.Primes) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x q =
      IsCyclotomicExtension.Rat.galEquivZMod
        (p.val ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.val ^ k, pow_pos p.property.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.val ^ k, pow_pos p.property.pos k⟩)
        (chosenFinitePlaceArtinMonoidHom
          (K := ℚ)
          (L :=
            KummerTheory.rationalCyclotomicLevel
              ⟨p.val ^ k, pow_pos p.property.pos k⟩)
          ((Rat.HeightOneSpectrum.primesEquiv
            (R := 𝓞 ℚ)).symm q)
          (IdeleGroup.finiteComponent
            ((Rat.HeightOneSpectrum.primesEquiv
              (R := 𝓞 ℚ)).symm q)
            (IdeleGroup.principalIdele ℚ x))) := by
  rw [rationalCyclotomicPrincipalFinitePlaceCharacter_spec]
  exact
    rationalCyclotomicPrincipalHeightOneCharacter_spec p k x
      ((Rat.HeightOneSpectrum.primesEquiv
        (R := 𝓞 ℚ)).symm q)

/-- At every positive `p`-power level, the finite-place character at `p`
is the direct reduction of the rational `p`-adic unit. -/
theorem rationalCyclotomicPrincipalFinitePlaceCharacter_at_prime_succ_formula
    (p : Nat.Primes) (n : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p (n + 1) x p =
      Units.map
        (PadicInt.toZModPow (p := p.val) (n + 1)).toMonoidHom
        (padicIntUnitOfRat p
          (rationalPrimeUnit x p : ℚ)
          (rationalPrimeUnit x p).ne_zero
          (padicValRat_rationalPrimeUnit x p)) := by
  rw [rationalCyclotomicPrincipalFinitePlaceCharacter_chosenArtin_spec]
  apply rationalCyclotomicPrincipalPrime_galEquivZMod_eq_of_action p n
  have hAction := rationalCyclotomicPrincipalPrime_chosenArtin_action p n x
  dsimp (config := { instances := true, zetaDelta := true }) only
    [inferInstance, rationalCyclotomicArtinLevel, rationalCyclotomicPrincipalPrimeModulus,
      RayClass.rationalPrime, rationalCyclotomicPrincipalPrimeLevel,
      rationalCyclotomicPrincipalPrimeResidueUnit] at hAction ⊢
  with_reducible exact hAction

/-- A rational prime distinct from `p` does not divide any power
`p ^ k`.  This includes the level-one case `k = 0`. -/
theorem rationalPrime_not_dvd_pow_of_ne
    (q p : Nat.Primes) (hqp : q ≠ p) (k : ℕ) :
    ¬ q.val ∣ p.val ^ k := by
  intro hdiv
  apply hqp
  apply Subtype.ext
  exact Nat.prime_eq_prime_of_dvd_pow q.property p.property hdiv

/-- Away from `p`, the chosen finite-place character is the inverse
Frobenius power determined by the rational `q`-adic valuation. -/
theorem rationalCyclotomicPrincipalFinitePlaceCharacter_of_ne
    (p q : Nat.Primes) (hqp : q ≠ p)
    (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x q =
      (ZMod.unitOfCoprime q.val
        (q.property.coprime_iff_not_dvd.mpr
          (rationalPrime_not_dvd_pow_of_ne q p hqp k))) ^
        (-padicValRat q.val (x : ℚ)) := by
  have hprime :
      RayClass.rationalPrime q =
        ((Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ)).symm q) := by
    change
      (Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ)).symm q =
        (Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ)).symm q
    rfl
  rw [rationalCyclotomicPrincipalFinitePlaceCharacter_spec,
    rationalCyclotomicPrincipalHeightOneCharacter_spec, ← hprime]
  exact
    galEquivZMod_chosenFinitePlaceArtinMonoidHom_principal_of_not_dvd
      ⟨p.val ^ k, pow_pos p.property.pos k⟩ q
      (rationalPrime_not_dvd_pow_of_ne q p hqp k) x

/-- Outside the finite rational prime-factorization support, the
`q`-adic valuation of the nonzero rational number is zero. -/
theorem
    padicValRat_eq_zero_of_not_mem_rationalPrimeFactorizationPrimeSupport
    (x : ℚˣ) (p q : Nat.Primes)
    (hq :
      q ∉ rationalPrimeFactorizationPrimeSupport x p) :
    padicValRat q.val (x : ℚ) = 0 := by
  have hqNat :
      q.val ∉ rationalPrimeFactorizationSupport x p := by
    intro hmem
    exact hq
      ((mem_rationalPrimeFactorizationPrimeSupport_iff
        x p q).2 hmem)
  have hqNotLt :
      ¬ q.val <
        max (max (x : ℚ).num.natAbs (x : ℚ).den) p.val + 1 := by
    intro hlt
    apply hqNat
    rw [rationalPrimeFactorizationSupport,
      Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, q.property⟩
  have hbound :
      max (max (x : ℚ).num.natAbs (x : ℚ).den) p.val + 1 ≤
        q.val :=
    Nat.le_of_not_gt hqNotLt
  have hnumLt :
      (x : ℚ).num.natAbs < q.val := by
    apply lt_of_lt_of_le _ hbound
    exact
      Nat.lt_succ_of_le
        (le_trans
          (le_max_left (x : ℚ).num.natAbs (x : ℚ).den)
          (le_max_left
            (max (x : ℚ).num.natAbs (x : ℚ).den) p.val))
  have hdenLt :
      (x : ℚ).den < q.val := by
    apply lt_of_lt_of_le _ hbound
    exact
      Nat.lt_succ_of_le
        (le_trans
          (le_max_right (x : ℚ).num.natAbs (x : ℚ).den)
          (le_max_left
            (max (x : ℚ).num.natAbs (x : ℚ).den) p.val))
  have hnumPos :
      0 < (x : ℚ).num.natAbs :=
    Nat.pos_of_ne_zero
      (Int.natAbs_ne_zero.mpr
        (Rat.num_ne_zero.mpr x.ne_zero))
  have hdenPos :
      0 < (x : ℚ).den :=
    Nat.pos_of_ne_zero (x : ℚ).den_ne_zero
  have hqNum :
      ¬ q.val ∣ (x : ℚ).num.natAbs :=
    Nat.not_dvd_of_pos_of_lt hnumPos hnumLt
  have hqDen :
      ¬ q.val ∣ (x : ℚ).den :=
    Nat.not_dvd_of_pos_of_lt hdenPos hdenLt
  rw [padicValRat_def, padicValInt,
    multiplicity_eq_zero_of_not_dvd hqNum,
    multiplicity_eq_zero_of_not_dvd hqDen]
  norm_num

/-- A chosen finite-place Artin character outside the rational
prime-factorization support is genuinely trivial. -/
@[simp]
theorem
    rationalCyclotomicPrincipalFinitePlaceCharacter_eq_one_of_not_mem_support
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) (q : Nat.Primes)
    (hq :
      q ∉ rationalPrimeFactorizationPrimeSupport x p) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x q = 1 := by
  have hqp : q ≠ p := by
    intro h
    subst q
    exact hq
      (mem_rationalPrimeFactorizationPrimeSupport x p)
  rw [rationalCyclotomicPrincipalFinitePlaceCharacter_of_ne
      p q hqp k x,
    padicValRat_eq_zero_of_not_mem_rationalPrimeFactorizationPrimeSupport
      x p q hq]
  simp only [neg_zero, zpow_zero]

/-- The actual rational principal finite-place characters have finite
multiplicative support, contained in the ordinary rational prime
factorization support. -/
theorem
    rationalCyclotomicPrincipalFinitePlaceCharacters_hasFiniteMulSupport
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    HasFiniteMulSupport
      (rationalCyclotomicPrincipalFinitePlaceCharacter p k x) := by
  rw [HasFiniteMulSupport]
  apply
    (rationalPrimeFactorizationPrimeSupport x p).finite_toSet.subset
  intro q hq
  by_contra hqSupport
  exact hq
    (rationalCyclotomicPrincipalFinitePlaceCharacter_eq_one_of_not_mem_support
      p k x q hqSupport)

/-- The off-`p` finprod of the genuine chosen Artin characters is the
explicit finite product over the erased rational prime-factorization
support. -/
theorem
    rationalCyclotomicPrincipalAwayFinitePlaceCharacter_finprod_eq_factorizationProduct
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    (∏ᶠ (q : Nat.Primes) (_ : q ≠ p),
      rationalCyclotomicPrincipalFinitePlaceCharacter p k x q) =
      ∏ q :
          ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
        (ZMod.unitOfCoprime q.val.val
          (q.val.property.coprime_iff_not_dvd.mpr
            (rationalPrime_not_dvd_pow_of_ne
              q.val p (Finset.ne_of_mem_erase q.property) k))) ^
          (-padicValRat q.val.val (x : ℚ)) := by
  let f : Nat.Primes → (ZMod (p.val ^ k))ˣ :=
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x
  have hfinprod :
      (∏ᶠ (q : Nat.Primes) (_ : q ≠ p), f q) =
        ∏ q ∈
            (rationalPrimeFactorizationPrimeSupport x p).erase p,
          f q := by
    apply finprod_cond_eq_prod_of_cond_iff
    intro q hq
    constructor
    · intro hqp
      rw [Finset.mem_erase]
      refine ⟨hqp, ?_⟩
      by_contra hqSupport
      exact hq
        (rationalCyclotomicPrincipalFinitePlaceCharacter_eq_one_of_not_mem_support
          p k x q hqSupport)
    · intro hqSupport
      exact (Finset.mem_erase.mp hqSupport).1
  calc
    (∏ᶠ (q : Nat.Primes) (_ : q ≠ p),
        rationalCyclotomicPrincipalFinitePlaceCharacter p k x q) =
        ∏ q ∈
            (rationalPrimeFactorizationPrimeSupport x p).erase p,
          f q := hfinprod
    _ =
        ∏ q :
            ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
          f q.val := by
      exact
        (Finset.prod_coe_sort
          ((rationalPrimeFactorizationPrimeSupport x p).erase p)
          f).symm
    _ =
        ∏ q :
            ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
          (ZMod.unitOfCoprime q.val.val
            (q.val.property.coprime_iff_not_dvd.mpr
              (rationalPrime_not_dvd_pow_of_ne
                q.val p (Finset.ne_of_mem_erase q.property) k))) ^
            (-padicValRat q.val.val (x : ℚ)) := by
      apply Finset.prod_congr rfl
      intro q _
      change rationalCyclotomicPrincipalFinitePlaceCharacter p k x q.val = _
      exact rationalCyclotomicPrincipalFinitePlaceCharacter_of_ne
        p q.val (Finset.ne_of_mem_erase q.property) k x

/-- The direct rational `p`-unit character times the explicit inverse
away-from-`p` factorization product is the reduced rational sign. -/
theorem
    rationalPrimeUnitCharacter_mul_principalAwayFactorizationProduct_eq_sign
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
          (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
            (rationalPrimeUnit x p).ne_zero
            (padicValRat_rationalPrimeUnit x p)) *
        ∏ q :
            ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
          (ZMod.unitOfCoprime q.val.val
            (q.val.property.coprime_iff_not_dvd.mpr
              (rationalPrime_not_dvd_pow_of_ne
                q.val p (Finset.ne_of_mem_erase q.property) k))) ^
            (-padicValRat q.val.val (x : ℚ)) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
  exact
    padicIntUnitOfRat_rationalPrimeUnit_mul_primeSupportInverseFactors_toZModPow
      x p k

private noncomputable def rationalCyclotomicPrincipalHeightOneCharacterFinprod
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    (ZMod (p.val ^ k))ˣ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
    rationalCyclotomicPrincipalHeightOneCharacter p k x v

private theorem
    rationalCyclotomicPrincipalHeightOneCharacterFinprod_eq_finprod
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalHeightOneCharacterFinprod p k x =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        rationalCyclotomicPrincipalHeightOneCharacter p k x v := by
  rfl

private theorem rationalCyclotomicPrincipalHeightOneCharacterFinprod_spec
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalHeightOneCharacterFinprod p k x =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.val ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.val ^ k, pow_pos p.property.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.val ^ k, pow_pos p.property.pos k⟩)
          (chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L :=
              KummerTheory.rationalCyclotomicLevel
                ⟨p.val ^ k, pow_pos p.property.pos k⟩)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x))) := by
  calc
    rationalCyclotomicPrincipalHeightOneCharacterFinprod p k x =
        ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          rationalCyclotomicPrincipalHeightOneCharacter p k x v :=
      rationalCyclotomicPrincipalHeightOneCharacterFinprod_eq_finprod p k x
    _ = _ := by
      apply finprod_congr
      intro v
      exact rationalCyclotomicPrincipalHeightOneCharacter_spec p k x v

private theorem
    rationalCyclotomicPrincipalFinitePlaceCharacter_prime_mul_away_eq_namedFinprod
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x p *
        (∏ᶠ (q : Nat.Primes) (_ : q ≠ p),
          rationalCyclotomicPrincipalFinitePlaceCharacter p k x q) =
      rationalCyclotomicPrincipalHeightOneCharacterFinprod p k x := by
  rw [mul_finprod_cond_ne p
    (rationalCyclotomicPrincipalFinitePlaceCharacters_hasFiniteMulSupport
      p k x)]
  calc
    (∏ᶠ q : Nat.Primes,
        rationalCyclotomicPrincipalFinitePlaceCharacter p k x q) =
        ∏ᶠ q : Nat.Primes,
          rationalCyclotomicPrincipalHeightOneCharacter p k x
            ((Rat.HeightOneSpectrum.primesEquiv
              (R := 𝓞 ℚ)).symm q) := by
      apply finprod_congr
      intro q
      exact rationalCyclotomicPrincipalFinitePlaceCharacter_spec p k x q
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          rationalCyclotomicPrincipalHeightOneCharacter p k x v :=
      finprod_comp_equiv
        (Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ)).symm
    _ = rationalCyclotomicPrincipalHeightOneCharacterFinprod p k x :=
      (rationalCyclotomicPrincipalHeightOneCharacterFinprod_eq_finprod
        p k x).symm

/-- Reindexing by `Rat.HeightOneSpectrum.primesEquiv` and separating the
distinguished prime identifies the height-one finprod with its genuine
`p`-factor times the off-`p` prime finprod. -/
theorem
    rationalCyclotomicPrincipalFinitePlaceCharacter_prime_mul_away_finprod
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x p *
        (∏ᶠ (q : Nat.Primes) (_ : q ≠ p),
          rationalCyclotomicPrincipalFinitePlaceCharacter p k x q) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.val ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.val ^ k, pow_pos p.property.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.val ^ k, pow_pos p.property.pos k⟩)
          (chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L :=
              KummerTheory.rationalCyclotomicLevel
                ⟨p.val ^ k, pow_pos p.property.pos k⟩)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x))) := by
  exact
    (rationalCyclotomicPrincipalFinitePlaceCharacter_prime_mul_away_eq_namedFinprod
      p k x).trans
      (rationalCyclotomicPrincipalHeightOneCharacterFinprod_spec p k x)

/-- Exact source for the final principal-product calculation: the
height-one chosen Artin finprod is the genuine `p`-factor times the
explicit away-from-`p` rational factorization product. -/
theorem
    rationalCyclotomicPrincipalFinitePlaceCharacter_prime_mul_factorizationProduct
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p k x p *
        (∏ q :
            ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
          (ZMod.unitOfCoprime q.val.val
            (q.val.property.coprime_iff_not_dvd.mpr
              (rationalPrime_not_dvd_pow_of_ne
                q.val p (Finset.ne_of_mem_erase q.property) k))) ^
            (-padicValRat q.val.val (x : ℚ))) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.val ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.val ^ k, pow_pos p.property.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.val ^ k, pow_pos p.property.pos k⟩)
          (chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L :=
              KummerTheory.rationalCyclotomicLevel
                ⟨p.val ^ k, pow_pos p.property.pos k⟩)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x))) := by
  rw [
    ←
      rationalCyclotomicPrincipalAwayFinitePlaceCharacter_finprod_eq_factorizationProduct
        p k x]
  exact
    rationalCyclotomicPrincipalFinitePlaceCharacter_prime_mul_away_finprod
      p k x

end Reciprocity
end GlobalClassFieldTheory
