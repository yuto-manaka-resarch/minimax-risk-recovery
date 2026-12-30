# Minimax risk and recovery in sequential experiments

**Yuto Manaka** · [Preprint](https://hexagonmath.org/2612.11781v1) · [Mathematical scope](Scope.md) · [Statement](Challenge.lean) · [Proof](Solution.lean)

Can the risk of estimating a single probability constrain an entire sequential experiment? Suppose that a test operator decides whether to take one more observation after seeing the raw measurements. Under a line condition on the model, an optimal worst-case mean squared error forces the stopping length to have a particular two-point law, which collapses to a point at an integer budget. Under an additional closure condition, a small excess risk also controls the probability of failing to simulate the optimal reference record. The simulation reproduces the joint law of the record.

This is a Lean formalization of a single result from [*What a single minimax risk reveals about a sequential experiment*](https://hexagonmath.org/2612.11781v1), Theorem 2.3, p. 5. The sole declaration selected for comparison is `PaperMain.theorem_two_three`. The explicit constant gives an upper bound. The paper's claims about optimal constants are outside this comparison.

## How to audit the claim

1. Read [Scope.md](Scope.md) for the assumptions, the statement in standard statistical notation and the differences in representation. In particular, check the extra hypothesis `Bridge.Saturated` and the restrictions on estimators and residual spaces.
2. Read [Challenge.lean](Challenge.lean) in isolation. It imports only Mathlib. Its last theorem gives the claim and deliberately leaves its proof open with one `sorry` for Comparator. Its helpers and definitions are supplied in the same file.
3. Read [Solution.lean](Solution.lean) and follow its import of [PaperMain.lean](PaperMain.lean) into the proof development. The proof modules use [RiskModel.lean](RiskModel.lean) for a single shared copy of their definitions. Its mathematical declarations are reproduced in Challenge, whose imports are independent. The proof import chain excludes Challenge. The statement is repeated in Solution with its proof.
4. See [comparator.json](comparator.json) for the name and permitted axioms. See [formalization.yaml](formalization.yaml) for provenance, AI assistance and review scope.

## Reproduction

Use the pinned Lean 4.35.0 and Mathlib revision in this repository. The two modules intentionally declare the same mathematical objects. Build them as separate targets. Do not import them into a single Lean file.

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config=comparator.json
```

For a narrower Mathlib cache download and a check that also requests Nanoda and Con-Ron, run `bash verify.sh` from a trusted checkout on Linux with Lean, Lake, Git, Python 3 and working Bubblewrap user namespaces. It saves diagnostics under `.lake/verification` by default. The script does not submit anything. The registry runs its own checks on the exact public commit. A successful Lean build by itself establishes neither the match between the two modules nor the interpretation of the statement.

## Attribution and modifications

© 2026 Yuto Manaka. [Creative Commons Attribution 4.0 International](LICENSE).

Adapted from the author's [Lean supplement](https://hexagonmath.org/src/2612.11781v1) to hexagon:2612.11781v1, distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This adaptation selects the transitive imports of the target, ports the project from Lean 4.19 to 4.35, uses public modules, groups the statement definitions together, updates proofs for library changes, and supplies a separate comparison statement, solution entry point, scope notes and metadata. OpenAI tools assisted both the original work and this adaptation. The formal comparison concerns the stated declaration only. It does not certify the other results, the Python computations or priority.
