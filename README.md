# Goldbach worst-numerator quadratic mean

A Lean 4 formalization of partial results for the Goldbach worst-numerator quadratic-mean problem. The goal is to bound the sum of squared von Mangoldt exponential sums by N^(23/12 + η), with one arbitrary reduced numerator per prime denominator between √N/2 and √N.

[WorstNumeratorQuadraticMean.lean](lean/Conjectures/Goldbach/WorstNumeratorQuadraticMean.lean) proves the bound for η > 1/12, reduces the remaining estimate to prime weights, and develops fourth-moment and variance estimates for the dispersion. The bound for 0 < η ≤ 1/12 remains open here. [Original task statement](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8133991746ca61f7e11da04cc92cbcbb885fdbc4/research/problems/goldbach/routes/vaughan-bilinear/tasks/L-goldbach-worst-numerator-quadratic-mean.json)

## Build

Install Elan and run these commands from the repository root. [Elan installation](https://github.com/leanprover/elan)

    cd lean
    lake exe cache get
    lake build

Lake uses Lean 4.36.0 from [lean-toolchain](lean/lean-toolchain) and the Mathlib revision pinned in [lake-manifest.json](lean/lake-manifest.json).

## Source and licensing

The original development by NineteenReincarnation is covered by the [MIT license](LICENSE). The three supporting Lean modules are reproduced from [Goldbach Proofs at 81339917](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/8133991746ca61f7e11da04cc92cbcbb885fdbc4/lean/Conjectures/Goldbach) under the [Apache License 2.0](LICENSES/Apache-2.0.txt).

- Additive large sieve. [Upstream PR #3535](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/3535)
- Multiplicative large sieve. [Upstream PR #4752](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4752)
- Unconditional minor-arc bound. [Upstream PR #3334](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/3334)
