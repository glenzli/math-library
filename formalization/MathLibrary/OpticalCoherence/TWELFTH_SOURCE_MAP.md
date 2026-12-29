# 数学光学相干性：第十二批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`，前十一批源文件和公共入口均保留不动。

**2 个完整新增原文对象**：命题 13.1 与定理 13.2（0 partial，0 mathlib-only）。

- `HilbertGaussianModes.lean`：以实际平方可积、中心为零、有限联合实虚 Gaussian、无共轭二阶配对为零的 Hilbert 随机场为输入。这是原源的正则复 Gaussian 条件。由实际复二阶矩积分推出全部实虚部 covariance，借 Mathlib Gaussian process 独立性得真实可数独立模态。实际二维 Gaussian 坐标测度和现有指数平方半径定理给各正谱的标准化真实率一指数律。第九章的真实协方差完整可数特征基、零模、Parseval、迹证明给同样本空间实际总量级数，有限独立 MGF 和控制收敛证真实无限 Laplace 乘积；无正谱时零量/积一，并验证乘积严格为正。
- `GeneralModeCumulants.lean`：对一般实际可加正谱与任意正上界 L，当 |t|L<1，用真实单调/控制收敛得真实 MGF 和严格可积性，绝对可和双重级数通过几何支配和实际交换求和，构造真实解析 cgf 幂级数。所有正阶 cumulant 是真实迭代导数，第一、第二阶为真均值、方差。
- `SpectralPowerRecovery.lean`：实际可加正谱阈值以上有限，非空最大值存在，m 次根极限和归一化重数极限、扣除一层谱贡献、零幂和空谱。另以实际加权多项式与 Tannery 逐点测试严格证明全部正阶幂和唯一决定所有正值重数；将真实统计同律连接至真实幂和。每一正 eigenspace 实际有限线性基由特征基子型构造，所以同律严格推出正特征值集合与每个 eigenspace 维数保持；不把抽象数列充当算子。构造具体 ℂ² 上两个真实正交 rank-one 正则 Gaussian 随机场，能量同律但正 eigenspace 不同。
- 此处的结论是分布精确已知时的数学唯一性，不声称由有限或噪声观测稳定反演。仅纯数学；不涉及设备或其他实施。

完整原文区间、SHA-256、逐声明真实公理报告见 `TWELFTH_SOURCE_INDEX.jsonl`；局部稳定锚见 `../../source-anchors/book-mathematical-optical-coherence/12-hilbert-gaussian-spectrum.md`。
