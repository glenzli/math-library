# 数学光学相干性：第十五批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前十四批及共享入口不变。纯数学概率。

**3 个完整原文对象**：式17.4（连同原紧随反例），习题17.4、17.5（2 道完整题解配对）；0 新 partial、0 mathlib-only。前批定理17.2的 Stieltjes 代表测度缺口不在本批中补齐，不改既有 partial 状态。

- `MixedPoissonFactorialMoments.lean` 从实际 Poisson PMF 核递推严格获得一、二阶乘矩 HasSum；真实 Tonelli 与非负积分转化为任意真实强度概率、混合计数概率的一阶及二阶乘积分恒等（容许无穷）。证明真实双方平方可积的双向等价，真实 Bochner 期望和方差恒等，以及低离散真实计数法则排除。
- `BoundedCountVariance.lean` 构造真实 0/2 概率混合，计算全部格、实际一二阶矩、方差，真实方差通过但高一阶相邻矩失败，严格排除混合泊松。包括源式17.4紧随四分之一反例及习题17.4五分之一反例。
- `BinomialCountVariance.lean` 使用 Mathlib 中实际 Binomial 及 setBernoulli 概率产品，不使用其中仅有 proof_wanted 的均值/方差声明。证真实参与坐标独立 Bernoulli、实际 ncard 几乎处处等于其有限和，从实际推前概率计算真的一二阶统计量与负差；正参数排除混合泊松，零参数实际 Dirac 0 可由固定零强度实现。

完整来源区间、哈希、题解配对、公理报告见 `FIFTEENTH_SOURCE_INDEX.jsonl`；局部稳定锚见 `../../source-anchors/book-mathematical-optical-coherence/15-mixed-poisson-variance.md`。
