# Goldbach worst-numerator quadratic mean

A Lean 4 formalization of partial results for the Goldbach worst-numerator quadratic-mean problem. The goal is to bound the sum of squared von Mangoldt exponential sums by N^(23/12 + η), with one arbitrary reduced numerator per prime denominator between √N/2 and √N.

[WorstNumeratorQuadraticMean.lean](lean/Conjectures/Goldbach/WorstNumeratorQuadraticMean.lean) proves the bound for η > 1/12, reduces the remaining estimate to prime weights, and develops fourth-moment and variance estimates for the dispersion. The bound for 0 < η ≤ 1/12 remains open here. [Original task statement](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8133991746ca61f7e11da04cc92cbcbb885fdbc4/research/problems/goldbach/routes/vaughan-bilinear/tasks/L-goldbach-worst-numerator-quadratic-mean.json)

## Centered gap variance

The gap-residue module decomposes centered variance into the diagonal, congruent and opposite-congruent pairs, and the subtraction for the class mean. With total gap mass zero, that last term involves only the gaps outside the unit classes. For even gaps modulo an odd prime, both collision tests reduce to congruence tests on the half gaps. The module also proves that a model can be rescaled to leave a residual of total mass zero. [Lean statements](lean/Conjectures/Goldbach/GapResidueKernel.lean)

The required bound on the signed off-diagonal contributions for actual prime gaps remains open in this development.

## Vaughan decomposition in the square-root band

With cube-root cutoffs, the short and Type I terms at every reduced fraction in the denominator band are bounded by a constant times N^(2/3) log² N. The higher prime powers in the Type II factor are confined to coefficients supported on integers divisible by a large square. [Lean statements](lean/Conjectures/Goldbach/VaughanBandReduction.lean)

For $U=\lfloor N^{1/3}\rfloor$, the Type II coefficient at $m>U$ equals $-\sum_{d\mid m,\ d\le U}\mu(d)$. Write $m=dk$ and group the resulting sum by $r=dp$, where $p>U$ is prime. At a reduced fraction $a/q$, the interval in $k$ is $U/d<k\le N/r$. The contribution from $r\le A$ has modulus $O_\varepsilon(N^\varepsilon(N/q+A+q))$ by the geometric-sum bound and the divisor bound. With $A=\lfloor N^{17/24}\rfloor$, its square sum over one numerator per prime in the band is $O_\varepsilon(N^{23/12+\varepsilon})$. The remaining triples have $p>N^{3/8}$ and $k<N^{7/24}$. The square-sum bound for those triples remains open here.

## Formalized tail reductions, spike dispersion, barriers, and well-spaced reductions

- [VaughanBandTailReduction.lean](lean/Conjectures/Goldbach/VaughanBandTailReduction.lean) formalizes the divisor bound, the $N^{17/9+\delta}$ higher-prime-power energy bound in the cube-root Type II factor, the $N^{23/12+\delta}$ square-sum bound for $r = dp \le \lfloor N^{17/24}\rfloor$, and lossless equivalences wired into `Conjectures.Cuts.Task62d5ff312e34770dc228a989` (restricting to moduli with fewer than $N^{11/60}$ large numerators). It also establishes a slack-free asymmetric reduction ($U=\lfloor N^{1/4}\rfloor$, $V=\lfloor N^{11/24}\rfloor$) and a divisor-free, Möbius-free pure-prime double-sum reduction at $U=1$, $V=\lfloor N^{17/24}\rfloor$.
- [DispersionSpikeReduction.lean](lean/Conjectures/Goldbach/DispersionSpikeReduction.lean) generalizes the bad-numerator reduction in `Task62d5ff312e34770dc228a989` to arbitrary amplitude thresholds $\theta$ ($\beta(\theta)=101/60-2\theta$), localizes the fourth-moment dispersion criterion to spike moduli, eliminates all odd prime gaps with dispersion $O(N^2\log^2 N)$, wires `GapResidueKernel` directly to `WorstNumeratorQuadraticMean` with exact even-ramp subtraction, proves off-diagonal collision vanishing on short windows, and formalizes an $L^2$ sharpness witness.
- [ResonanceAndBarrier.lean](lean/Conjectures/Goldbach/ResonanceAndBarrier.lean) machine-checks the archimedean pretentiousness barrier ($f_N(m) = m^{-2\pi i (3/4)\sqrt{N}}$ and its nonnegative cosine variant $1 + \cos(2\pi \cdot \frac{3}{4}\sqrt{N}\log m) \in [0, 2]$, surviving all spike filters with quadratic mean $\gg N^2/\log N$ at $a_q \equiv 1$), formalizes the bilinear sparse-multiple barrier $\ge (MK)^2/(1024\log N)$ across all Type II boxes and the flat-spectrum Gauss chirp, develops Farey cluster packing/disjointness and sparse-resonance elimination, unconditionally eliminates all large nonprincipal characters ($\|T_p(N,q,\chi)\| > N^{19/30}$) via linear Gauss-sum duality, and upgrades the centered-residue diagonal to explicit $O(N^{3/2}\log^5 N)$.
- [GallagherWellSpacedReduction.lean](lean/Conjectures/Goldbach/GallagherWellSpacedReduction.lean) proves a self-contained discrete Gallagher lemma linking narrow arcs and $a_q \equiv 1$ directly to centered short-interval prime variance at scale $H=\lfloor\sqrt{N}/6\rfloor$, formalizes the phase-destroying character-triangle barrier (even under GRH) together with phase-preserving character and prime-$L^1$ duality equivalences for `doublePrimeTail N`, proves optimal cube-root dilated-prime cancellation at $N^{11/6+\delta}$, and establishes via a self-contained arbitrary-spacing large sieve that every $N^{-11/12}$-well-spaced dyadic slice $M \in [N^{1/12}, N]$ of `doublePrimeTail N` unconditionally beats $N^{23/12+\eta}$.
- Technical summaries: [docs/vaughan-and-dispersion-progress.md](docs/vaughan-and-dispersion-progress.md) and [docs/resonance-barriers-and-gallagher-reduction.md](docs/resonance-barriers-and-gallagher-reduction.md).

## Build

Install Elan and run these commands from the repository root. [Elan installation](https://github.com/leanprover/elan)

    cd lean
    lake exe cache get
    lake build

Lake uses Lean 4.36.0 from [lean-toolchain](lean/lean-toolchain) and the Mathlib revision pinned in [lake-manifest.json](lean/lake-manifest.json).

## Source and licensing

The original development by NineteenReincarnation and collaborative additions are covered by the [MIT license](LICENSE). The supporting Lean modules below are reproduced from [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) under the [Apache License 2.0](LICENSES/Apache-2.0.txt):

- Additive large sieve (`Conjectures.Goldbach.AnalyticLargeSieve`, commit `81339917`). [Upstream PR #3535](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/3535)
- Multiplicative large sieve (`Conjectures.Goldbach.MultiplicativeLargeSieve`, commit `81339917`). [Upstream PR #4752](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4752)
- Unconditional minor-arc bound (`Conjectures.Goldbach.UnconditionalMinorFiveSixths`, commit `81339917`). [Upstream PR #3334](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/3334)
- Square-root band $N^{4/5+\varepsilon}$ bound (`Conjectures.Cuts.Task4251c7d2ab587801b0b6fa1b`, commit `8b8254f0` / PR #5009, reproduced at `5ec04b22`).
- Short-divisor $d \le N^{1/6}$ bound (`Conjectures.Cuts.Task17c98b0d6f0fe45a4673b5ae`, commit `914f8511`, reproduced at `5ec04b22`).
- Large-numerator count cut (`Conjectures.Cuts.Task62d5ff312e34770dc228a989`, commit `677d24ae`, reproduced at `5ec04b22`).
