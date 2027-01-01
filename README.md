# Sawin’s totally real towers

[![Lean build](https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers/actions/workflows/lean.yml)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0-235E77)](lean-toolchain)
[![Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-4B6A54)](LICENSE)

[Mathematical guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/sawin-totally-real-towers/) · [Entry points](Nyll/All.lean) · [Full NYLL collection](https://github.com/n-yamaguchi-0729/NYLL) · [Source browser](https://n-yamaguchi-0729.github.io/NYLL/browse/)

This Lean library studies how slowly the discriminant can grow as the
degree of a totally real number field increases. Sawin’s construction
keeps a single infinite set of primes completely split. A separate theorem
places fields of arbitrarily large degree in one Galois tower.

## Towers and relation ranks

### [Sawin’s totally real fields with a common infinite set of split primes](Nyll/SawinTotallyRealTowers/SawinTotallyRealTower.lean#L45)

There is a uniform bound B and an infinite set Q of rational primes congruent to 1 modulo 4 such that totally real number fields of arbitrarily large degree have root discriminant at most B and split every prime of Q completely.

The existence statement is unconditional. Both B and Q are chosen before the lower bound on the degree. The proof takes B = 255255. The conclusion supplies a field for each degree bound.

### [A uniform discriminant bound in a single Galois tower](Nyll/SawinTotallyRealTowers/MartinetCorollary.lean#L28)

One totally real Galois extension L of ℚ contains finite Galois subextensions of unbounded degree. Every finite Galois subextension E satisfies $|\mathrm{disc}(E)| \le 255255^{[E : \mathbf Q]}$.

The theorem constructs L inside an algebraic closure of ℚ. The bound applies to every finite Galois layer inside this L. The numerical constant is a witness from the construction.

### [Shafarevich’s relation-rank bound for odd primes](Nyll/SawinTotallyRealTowers/UnramifiedProPRelationRank/RelationRank/ShafarevichRelationRankBound.lean#L79)

Let G be the Galois group of the maximal everywhere-unramified pro-p extension of F. Continuous H²(G, 𝔽ₚ) is finite dimensional, with dimension at most d(G) + r₁ + r₂ − 1 + δ. Here d(G) is the minimum number of topological generators and r₁ and r₂ count real and complex places.

Let F be a number field and p an odd prime. The coefficient action is trivial. Set δ = 1 when F contains a primitive pth root of unity and δ = 0 otherwise. The odd-prime restriction excludes its direct use in a pro-2 tower.

## Use this library

The [toolchain](lean-toolchain) selects **Lean 4.37.0**. The
[manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) at `b19a33db3379` and [Stacks](https://github.com/n-yamaguchi-0729/Stacks/tree/eb0a4de82637b391b4d9847df34c25de628507db) at `eb0a4de82637`.
Use one `Nyll` dependency per project. To combine distributions, use
[NYLL](https://github.com/n-yamaguchi-0729/NYLL) instead.

Add this block to the consuming project's `lakefile.toml`.

```toml
[[require]]
name = "Nyll"
git = "https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers.git"
rev = "main"
```

Run `lake update Nyll` in the consuming project and commit its generated
`lake-manifest.json` to keep the resolved revisions. For the entire
distribution use `import Nyll`. For a narrower import, choose the line
you need from these examples.

```lean
import Nyll.SawinTotallyRealTowers.All
```

## Build

Run these commands from the root of a checkout with the committed manifest.

```sh
lake exe cache get
lake --wfail build +Nyll
```

The first command fetches Mathlib’s cache. The second builds the `Nyll`
entry point and its imports with warnings treated as failures. This edition
contains **1,894 Lean source files** and depends on **577 Stacks modules**
through direct and transitive imports. These are source counts.

The [build badge](https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers/actions/workflows/lean.yml) tracks the Lean build. CI reuses a successful
build when the Lean source tree, toolchain and dependency files are unchanged.
It reports compilation status only.

### Historical proof checks

All seven groups passed the declaration and axiom checks, NanoDa and Lean
kernel replay for [`68b7bd8340`](https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers/tree/68b7bd83409343645c1030d9ef8137618770311a).
The [original run](https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers/actions/runs/52715741998) built the library successfully
but failed during proof verification. The [final verification](https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers/actions/runs/52884877575)
reused the compiled files and confirmed the results for all seven groups.
See [all workflow runs](https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers/actions) for subsequent changes.

The Lean declarations specify the statements and assumptions.
Their mathematical interpretation requires separate review.

## Authorship and license

[Naganori Yamaguchi](https://github.com/n-yamaguchi-0729) sets the mathematical goals and scope, directs development and maintains NYLL. OpenAI Codex wrote the original NYLL code under his direction.

<!-- nyll-publication:credits:begin -->
Original NYLL code and documentation are copyright © 2026 Naganori Yamaguchi and released under the [Apache License 2.0](LICENSE), except where a file specifies otherwise. See [NOTICE](NOTICE) for third-party credits. Upstream authors retain their rights. An absent copyright notice does not transfer ownership to NYLL.

The benchmark statements retain their source credits and license notices in the Lean files and in NOTICE.
<!-- nyll-publication:credits:end -->
