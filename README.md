# Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# ym-nonzero-actor-ope-lean

Standalone, zero-Mathlib Lean 4.37.1 formalization mapping the exact nonzero-actor escape hatch in `yang-mills-group/YM` (`ChallengeSpec.lean` / `PublicTheory.lean`), left open in Section VII of Shigemi Ohta's preprint `arXiv:2612.40437v1` (Dec 24, 2026).

Author: **Jarett Dunn** (`@staccoverflow`)

## AI Disclosure

This formalization was drafted and audited with AI assistance. Every theorem is checked directly by the Lean `4.37.1` kernel with zero imports, zero `set_option`, zero `sorry`, zero `admit`, zero `native_decide`, zero `axiom`, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`, or zero axioms).

## What Is Proved Unconditionally (18 Theorems)

File: [`YMNonZeroActorOPE.lean`](YMNonZeroActorOPE.lean) (`lean -DautoImplicit=false YMNonZeroActorOPE.lean`, `LEAN_RC=0`, zero errors, zero warnings).

1. **Exact Hockey-Stick Parity for 4D Derivative Towers** (`binom_zero`, `binom_one`, `two_mul_binom2`, `six_mul_binom3`, `choose4_formula`, `hockey_stick_4`):
   - `24 * C(m + 4, 4) = (m + 4)(m + 3)(m + 2)(m + 1)`
   - `sum_{k=0}^{m} C(k + 3, 3) = C(m + 4, 4)`
   - A single dimension-4 primary's derivative tower `{d^alpha Theta : |alpha| <= m}` has exact cardinality parity with the 4D jet space.
2. **Bounded-Multiplicity OPE Jet-Rank Deficit** (`cubic_gt_48B`, `cubic_mono`, `bounded_dim_ope_deficit`, `zero_dim_ope_deficit`, `bounded_dim_gap_table`):
   - For ALL `B >= 1` and ALL `m >= B + 1`, `(m + 5) * B < C(m + 4, 4)`.
   - Generalizes the `B = 1` zero-field-only obstruction in [`staccDOTsol/ym-zero-slot-ope-lean`](https://github.com/staccDOTsol/ym-zero-slot-ope-lean) to any uniformly bounded field multiplicity `dim(T.Field j) <= B`.
3. **Bochner-Convention Integrability Closure** (`bu2_additive_blocked`):
   - Abstract `BochnerModel` formalization of Mathlib's `integral_undef` convention (`not Integrable f -> I f = 0`): if `I` is additive on integrable functions, `F_base` is integrable, and `I (F_base + Phi) = W != 0`, then `Phi` MUST be integrable.
4. **Nonzero Wightman Matrix-Element Witness Without Reeh-Schlieder** (`nonzero_wightman_witness`, `nonzero_actor_blocks_bu2`):
   - Abstract `WightmanSkeleton` capturing `PublicTheory.lean` W1 (`cyclicVacuum`, `denseDomain`, `faithful`) plus `Reconstructed.injective`: every nonzero label `l != 0` admits two cyclic word states `(u, w)` with `pair u (act l w) != 0`.
   - Combined with `bu2_additive_blocked`, additive `BU2` contamination is unconditionally blocked on `(u, w)` whenever the base continuation is integrable.
5. **Symmetric Character-Mixture Obstruction** (`symmetric_char_mixture_blocked`, `symmetric_char_mixture_approx_bound`, `two_sector_gap_witness`):
   - Because `ChallengeSpec.lean`'s `Hierarchy.coefficient` is independent of `s : Option T.Character`, splitting `C_true = C + d` and `C_false = C - d` (preserving `C_none = C`) against a common actor value `c * w` forces `|d| <= R` (and `d = 0` as the OPE remainder `R -> 0`).
6. **Concrete Non-Vacuous Inhabitation Witnesses** (`exampleBochnerModel`, `exampleWightmanSkeleton`, `models_inhabited_nonvacuous`):
   - Both abstract structures (`BochnerModel` and `WightmanSkeleton`) are explicitly inhabited on `Int x Int` with non-degenerate integrable/non-integrable elements and a nonzero witness pairing.

## Exact Axiom Audit (`#print axioms`)

- **Zero axioms (2/18):** `binom_zero`, `bounded_dim_gap_table`.
- **Standard 3 axioms `[propext, Classical.choice, Quot.sound]` (16/18):** `binom_one`, `two_mul_binom2`, `hockey_stick_4`, `six_mul_binom3`, `choose4_formula`, `cubic_gt_48B`, `cubic_mono`, `bounded_dim_ope_deficit`, `zero_dim_ope_deficit`, `bu2_additive_blocked`, `nonzero_wightman_witness`, `nonzero_actor_blocks_bu2`, `symmetric_char_mixture_blocked`, `symmetric_char_mixture_approx_bound`, `two_sector_gap_witness`, `models_inhabited_nonvacuous`.

## Honest Scope and Limitations

- **Does NOT resolve** whether an unbounded derivative-tower hierarchy (`dim(T.Field (4 + k)) >= C(k + 3, 3)`) satisfying all of `Properties` with `SelectedZeroSlot` failing exists.
- **`BochnerModel` and `WightmanSkeleton`** are abstract zero-Mathlib interfaces; instantiating them onto `ChallengeSpec.lean` and `PublicTheory.lean` (via Mathlib's `MeasureTheory.integral_undef` and `Submodule.span`) is not mechanized here.
- Does not address the Clay Yang-Mills mass-gap problem itself.

## Reproduce

```bash
lean --version # Lean version 4.37.1
lean -DautoImplicit=false YMNonZeroActorOPE.lean
shasum -a 256 -c SHA256SUMS.txt
```

## License

MIT. See [LICENSE](LICENSE).
