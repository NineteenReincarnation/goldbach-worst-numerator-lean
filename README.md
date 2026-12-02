# Goldbach worst-numerator quadratic mean

A Lean 4 formalization of partial results for the Goldbach worst-numerator quadratic-mean problem. The goal is to bound the sum of squared von Mangoldt exponential sums by N^(23/12 + η), with one arbitrary reduced numerator per prime denominator between √N/2 and √N.

[WorstNumeratorQuadraticMean.lean](lean/Conjectures/Goldbach/WorstNumeratorQuadraticMean.lean) proves the bound for η > 1/12, reduces the remaining estimate to prime weights, and develops fourth-moment and variance estimates for the dispersion. The bound for 0 < η ≤ 1/12 remains open here. [Original task statement](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8133991746ca61f7e11da04cc92cbcbb885fdbc4/research/problems/goldbach/routes/vaughan-bilinear/tasks/L-goldbach-worst-numerator-quadratic-mean.json)

## Centered gap variance

The gap-residue module decomposes centered variance into the diagonal, congruent and opposite-congruent pairs, and the subtraction for the class mean. With total gap mass zero, that last term involves only the gaps outside the unit classes. For even gaps modulo an odd prime, both collision tests reduce to congruence tests on the half gaps. The module also proves that a model can be rescaled to leave a residual of total mass zero. [Lean statements](lean/Conjectures/Goldbach/GapResidueKernel.lean)

The required bound on the signed off-diagonal contributions for actual prime gaps remains open in this development.

## Vaughan decomposition in the square-root band

With cube-root cutoffs, the short and Type I terms at every reduced fraction in the denominator band are bounded by a constant times N^(2/3) log² N. The higher prime powers in the Type II factor are confined to coefficients supported on integers divisible by a large square. [Lean statements](lean/Conjectures/Goldbach/VaughanBandReduction.lean)

For $U=\lfloor N^{1/3}\rfloor$, the Type II coefficient at $m>U$ equals $-\sum_{d\mid m,\ d\le U}\mu(d)$. Write $m=dk$ and group the resulting sum by $r=dp$, where $p>U$ is prime. At a reduced fraction $a/q$, the interval in $k$ is $U/d<k\le N/r$. The contribution from $r\le A$ has modulus $O_\varepsilon(N^\varepsilon(N/q+A+q))$ by the geometric-sum bound and the divisor bound. With $A=\lfloor N^{17/24}\rfloor$, its square sum over one numerator per prime in the band is $O_\varepsilon(N^{23/12+\varepsilon})$. The remaining triples have $p>N^{3/8}$ and $k<N^{7/24}$. The square-sum bound for those triples remains open here.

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
