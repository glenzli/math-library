# 数学光学相干性：第二十八批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前二十七批与共享入口不动。

**2 个完整新增原文对象**：习题25.1、25.5与各自完整题解。

- `GaussianIntensityIndependence.lean`：真实有限 proper Gaussian 实际坐标强度相互独立 iff 所有非对角协方差0；对角实际标准正交特征基、实际任意非负权 Laplace 乘积、正均值实际指数概率律及零均值a.e恒零；反向真实独立两坐标 Laplace 乘积与实际主子式倒变换精确比较得到模型协方差非对角元素为零。
- `GaussianPhaseAmbiguity.lean`：原真实三阶含 π/3 闭合相位矩阵的实际正定、逐项共轭亦正定、真实全部主子式保持与实际 Gaussian 联合概率测度相同；一般有限主子式对角酉与逐项共轭不变，真实单位相位的三环乘积严格保持，原环值虚部严格正、共轭不同，因此不能由任意对角酉变换互换，完整25.5题解。

源文准确跨度、哈希、原题解配对与声明、公理见 `TWENTYEIGHTH_SOURCE_INDEX.jsonl`；锚 `../../source-anchors/book-mathematical-optical-coherence/28-gaussian-independence-phase.md`。
