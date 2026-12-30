/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.FreeCoordinate

/-!
# Finite-order local coordinates of profinite units
-/

@[expose] public section

open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation
open LocalFieldTheory.Padic

/-- If the free `p`-adic coordinate of a profinite unit vanishes, its
actual `p`-adic unit coordinate has finite order. -/
theorem zHatUnit_padicCoordinate_isOfFinOrder_of_freeCoordinate_eq_zero
    (u : ZHatˣ) (p : Nat.Primes)
    (hfree :
      zHatToPadicInt p
          (Multiplicative.toAdd
            (zHatUnitsDecomposition u).1) = 0) :
    IsOfFinOrder
      (zHatUnitsContinuousMulEquivPrimeProduct u p) := by
  let e := (padicUnitDecomposition p.val).symm
  have h : (e (zHatUnitsContinuousMulEquivPrimeProduct u p)).2 = 1 := by
    apply Multiplicative.ext
    exact (zHatUnitsDecomposition_freeCoordinate u p).symm.trans hfree
  apply (Function.Injective.isOfFinOrder_iff (f := e.toMonoidHom) e.injective).mp
  refine IsOfFinOrder.prod_iff.mpr ⟨isOfFinOrder_of_finite _, ?_⟩
  exact h.symm ▸ IsOfFinOrder.one

end KummerTheory
