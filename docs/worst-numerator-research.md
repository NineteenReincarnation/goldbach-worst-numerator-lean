# 最坏分子二次均值：研究路线记录

> 2026-11-29 · 工作记录，不是最终证明。此分支为公开分支；本页仅记录可公开的题意、已公开基线、失败路线及研究方向。未核验的证明文件、完整的新推导、领取令牌和私有提交不公开。

## 1. 冻结命题

任务：`L-goldbach-worst-numerator-quadratic-mean`。

令 $e(t)=\exp(2\pi it)$，$S_N(x)=\sum_{0\le n<N}\Lambda(n)e(nx)$，$\mathcal Q_N=\{q\text{ prime}:\sqrt N/2\le q\le\sqrt N\}$。要求对任意 $\eta>0$，当 $N$ 充分大时，对每个满足 $1\le a_q<q$ 的独立分子选择一致有

$$
\sum_{q\in\mathcal Q_N}|S_N(a_q/q)|^2\le N^{23/12+\eta}.
$$

不得把最坏分子改成随机分子或固定分子；不得把尖锐截断替换为单个光滑权重而不证明回到原截断的步骤。大筛基线为 $N^{2+o(1)}$，需要真正节省 $N^{1/12}$。

[原始冻结任务](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8133991746ca61f7e11da04cc92cbcbb885fdbc4/research/problems/goldbach/routes/vaughan-bilinear/tasks/L-goldbach-worst-numerator-quadratic-mean.json) · [领取与核验指南](https://www.movan.tech/goldbach/join-zh.txt)

## 2. 已公开的 Lean 基线

参见 [WorstNumeratorQuadraticMean.lean](../lean/Conjectures/Goldbach/WorstNumeratorQuadraticMean.lean) 和 [README](../README.md)。公开源码包含：

- 加法大筛及 $\eta>1/12$ 的最终界。
- 高次素数幂部分的估计，以及将主问题归约至素数权。
- 乘法特征展开、Gauss 和、偶非主特征和离散量。
- 四次矩恒等式、短间距与末端间距估计，以及长间距剩余类方差恒等式。

公开文件中的充分条件是 $\operatorname{dispersion}(N)\ll_\varepsilon N^{10/3+\varepsilon}$；这不是已证结论，也不是必要条件。不要把已有归约或 $\eta>1/12$ 的情形计为全命题完成。

社区 [PR #4953](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4953) 提出了大值计数归约，其中两个主要计数仍为待证前提（以该 PR 的描述为准）。

## 3. 已尝试的解析路线

| 路线 | 主要问题 / 结论 |
| --- | --- |
| Vaughan / Heath–Brown 恒等式 | Type I 可由等比数列估计处理；决定性困难在真实 Möbius 卷积与冯·曼戈尔特权的 Type II 相关项。不能任意放宽为一般有界双线性系数。 |
| 振幅截断与 Gram 矩阵 | 单列可能随各模数分子选择产生共同共振。剔除高振幅不能自动消除剩余的共同对数振荡。 |
| 大值计数 | 逐点界乘以分母数不足。需要估计大值频点的个数，且估计必须一致于分子选择。 |
| 对偶大筛、差频矩阵 | 直接加权 Gram 矩阵的对角项已经造成 $N^2$ 基线。仅控制非对角元素不足。 |
| 四次矩与间距离散量 | 一般 Cauchy–Schwarz 归约要求 $N^{10/3+\varepsilon}$。不能把这一目标当作已证。 |
| Ramanujan 奇异级数模型 | 截断模型的离散量与真实素数对相关函数不同；全局均方误差条件可能远强于本题。此前模型比较只为草稿，不应作为可调用的已证引理。 |
| Dirichlet 特征与显式公式 | 单独控制特征和模长会丢掉 Gauss 和相位。此前零点区间的指数代数只是路线探索，并非完整显式公式证明。 |
| 单 / 双重 Poisson 完备化 | 模逆元相位可以精确出现，但随 $q$ 任意变化的 $a_q$ 破坏了许多现成估计要求的变量分离。 |
| Kloosterman / 谱大筛 | 不能未经证明地把短独立区间中的节省推广到任意 CRT 频率及依赖模数的系数。 |

反例思路（不针对原始冯·曼戈尔特权）：对数振荡的一般双线性系数、按随机三角和正负筛选出来的非负素数子集权重，都可能产生大于目标指数的平方和。因此不能仅凭系数大小、非负性和素数支撑完成证明。此前反例及其具体推导未经过 Lean 核验。

## 4. 当前核心障碍

在特征展开中，必须保留不同特征之间的复相位；传统大筛可以控制对角能量，但不能单凭模长控制所有非对角项。另一个可继续检查的方向是跨模数的有理近似共振：不同的素分母可以选择分子，使其同时靠近同一公共模数的有理点。互素性本身不保证算术相位独立。

关于异常实零点的早期讨论应重新审查，不能作为原命题不可证的结论。OpenAI 2026 年 9 月 30 日预印本公开声称 Dirichlet L 函数在 Re(s)>7/8 零点自由；10 月 1 日另有统一实零点排斥结果。其公开 Lean 说明列出相应形式化的范围。仍需核对实际定理、依赖、许可证、社区允许导入的模块和本题所需的一致估计；即使这些结果可用，也不自动提供中间区域的复相位消去。

## 5. 参考资料与继续方向

- [Maynard–Pandey–Radziwiłł, arXiv:2608.14777v1](https://arxiv.org/html/2608.14777v1)：任务引用的逐点估计来源。
- [OpenAI, Quasi-Riemann hypothesis (2026-09-30)](https://github.com/openai/math/tree/main/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026)；[Lean 范围说明](https://github.com/openai/math/blob/main/lean/docs/003.md)。
- [OpenAI, Uniform exclusion of Landau–Siegel zeros (2026-10-01)](https://github.com/openai/math/tree/main/preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026)。
- [全站已验证模块索引](https://www.goldbach.tech/verified-imports.json)。

后续优先级：从上述公开工具和真实算术结构寻找直接适用于最坏分子平方和的幂次节省。逐项核对尖锐截断、模数范围和所有量词；仅当核心估计得到完整证明时才整理最终 Lean 证明链。

## 6. 核验状态

原命题尚未闭合。当前 ChatGPT 研究环境未确认具备 Lean 4.36.0 / Mathlib 编译能力；本页不宣称新增证明已通过 Lean。研究分支不合入 main，不创建 PR。核验前不公开上传新的证明文件；完整证明须按领取指南使用官方工具保密提交。
