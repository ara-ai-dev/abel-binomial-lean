# Abel's binomial theorem in Lean 4 (mathlib)

Public repository. Complete Lean 4 formalization of Abel's binomial theorem (Abel 1826) over an arbitrary field.

## Statement

```lean
theorem abel_binomial (K : Type*) [Field K] (x y : K) (hx : x ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : K) * x * (x + (k : K)) ^ (k - 1 : ℤ) * (y - (k : K)) ^ (n - k)
      = (x + y) ^ n
```

In words: for x ≠ 0, sum over k = 0..n of C(n,k) · x · (x+k)^(k-1) · (y-k)^(n-k) equals (x+y)^n. See `Abel/Main.lean` for the exact Lean statement (the code is the source of truth).

## Proof route

1. `S` (finite differences) over a commutative ring, with `S_main : m < n → S x n m = 0`.
2. `abelPoly x n` in `K[Y]`, with the derivative recurrence `abelPoly_deriv`.
3. Characteristic zero: evaluate at `Y = -x` using `S_main`; `eq_C_of_natDegree_eq_zero` then gives `abelPoly x n = (Y + x)^n`, hence `abel_binomial_charZero`. This last step needs `HasUniqueDiv K` (torsion-free additive monoid), which holds exactly in characteristic zero. So the derivative route stops at characteristic zero.
4. Arbitrary fields: the split form `y^n + Σ_{k<n} C(n,k+1) x (x+k+1)^k (y-k-1)^(n-k-1) = (x+y)^n` is a polynomial identity in `ℤ[x,y]` (`abelSplit_eq`). It is proved by applying the characteristic-zero theorem in the fraction field `ℚ(x,y)` and descending by injectivity of `ℤ[x,y] → ℚ(x,y)`. Evaluating `ℤ[x,y]` in any field at `(x,y)` gives `abel_binomial`. The hypothesis `x ≠ 0` is used only for the `k = 0` summand.

Small cases (`abel_binomial_zero/one/two/three`) are included as sanity checks.

## Verify

Toolchain: Lean 4.36.0, mathlib tag `v4.36.0` (pinned in `lean-toolchain` and `lakefile.toml`).

```
lake exe cache get
lake build
```

The last line of `Abel/Main.lean` is `#print axioms abel_binomial`; the build output should list only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorryAx`.

## Disclosure

This proof was developed with AI assistance (an AI assistant wrote and iterated on the Lean code). It was then checked independently by the Lean kernel via `lake build` and `#print axioms`. The owner should review the statement and route before relying on or publishing it. Passing the Lean checker is the verification of correctness; the AI involvement is disclosed here for transparency.

Note: an unfinished mathlib PR for this theorem exists (leanprover-community/mathlib4 #27479). This repository is independent of it.

## License

Apache-2.0 (same as mathlib) unless the owner chooses otherwise.

## mathlib PR readiness

- `module` is now the first line of `Abel/Main.lean`, so the imports no longer warn under the module system.
- Every public declaration carries a docstring.
- Verified: `lake build` completes (2860 jobs) and `#print axioms abel_binomial` reports
  `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`.

Still to do before a mathlib pull request:

1. Move the material into a mathlib file, most likely `Mathlib/RingTheory/Binomial.lean`, and delete
   the local `ZXY` / `KXY` abbreviations in favour of the existing `MvPolynomial (Fin 2) ℤ` spelling
   where that reads better.
2. Rename to mathlib conventions (lowerCamelCase theorem names, `abelSum`, `abelPoly`, `abelBinomial`).
3. Decide the statement shape with a reviewer: the `k = 0` summand currently needs the exponent
   `(k - 1 : ℤ)`; a version that states the `k = 0` term separately and keeps natural exponents on the
   rest may be preferred.
4. Run the mathlib linters (`lake exe lint`, `scripts/lint-style.py`) inside a mathlib checkout, not
   this standalone project.
5. Note leanprover-community/mathlib4#27479, an open and stalled attempt at the same theorem; comment
   there before opening a competing PR.
