# 数学光学相干性：第十三批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`，前十二批文件、共享入口均不动。

**1 个完整新增原文对象**：例题13.3（0 partial，0 mathlib-only）。

`FiniteGaussianSpectra.lean` 构造真实有限产品 Gaussian 样本空间，用每个实际二维 Gaussian 的复振幅形成有限 EuclideanSpace 随机场；真实有限联合 Gaussian 性、独立性、中心和所有无共轭二阶配对为零全部验证，真实协方差算子在完整 Hilbert 标准基上的作用确为各谱值，而非只给两组数字。利用已证一般真实 cgf 导数和方差公式，验证谱 (3,3)、(4,1,1) 实际均值皆6、方差皆18，有效模数皆2；真实立方幂和54、66，实际三阶累积量108、132，实际总能量推前概率测度不同；真实正模数2和3。精确原文、上下文及公理报告见 `THIRTEENTH_SOURCE_INDEX.jsonl`，局部稳定锚见 `../../source-anchors/book-mathematical-optical-coherence/13-finite-gaussian-spectra.md`。
