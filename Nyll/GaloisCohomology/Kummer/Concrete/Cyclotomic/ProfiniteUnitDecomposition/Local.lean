/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.Basic

/-!
# Compiled local stage of the profinite-unit decomposition
-/



@[expose] public section

open scoped Topology

noncomputable section

namespace KummerTheory.ProfiniteUnitDecomposition.Internal

open LocalFieldTheory.Padic

/-- The product of the local finite/free decompositions, compiled separately
from the global coordinate-reassembly stages. -/
noncomputable def localDecomposition :
    ((p : Nat.Primes) →
      padicUnitFiniteFactor p.val × Multiplicative ℤ_[p.val]) ≃ₜ*
    ((p : Nat.Primes) → ℤ_[p.val]ˣ) :=
  continuousMulEquivPiCongr fun p =>
    padicUnitDecomposition p.val

end KummerTheory.ProfiniteUnitDecomposition.Internal
