# 数学光学相干性：第八批局部形式化

固定来源：`37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。既有七批实现、索引及公共入口保持不变。

**2 个完整新增原文数学对象**（1 个数学公式及其上下文论证，1 个习题与其配对题解；0 partial，0 mathlib-only）。

- 式 11.5：任意正定中心二维 Gaussian 的实际测度、条件 Gaussian PDF、真实归一化角频率逆 Fourier 积分和源核解析形式。构造独立 Gaussian 推前，并证明真实 Gaussian 属性及非负可测函数积分的 Fubini 等式，因而密度是实际 withDensity 概率测度；对任意中心 Gaussian 以真正实际矩、线性对偶展开与双线性协方差、Mathlib Gaussian 唯一性证实恰是该分布，不只证明某一个构造。以真实非零方差 PDF 特征函数积分得到任意 A>0、Δ>0 的数学逆 Fourier 恒等式。若 Δ≥1/4，则重建真实联合平方可积复 Gaussian 场，实际二阶核和总能量、中心协方差及前后 Fourier 变换一致。尺度衰减零值对应无限相干长度；严格正时有限尺度与强度尺度之比如源文。Δ<1/4 时只断言普通 Gaussian 密度逆积分，不主张核的正性。
- 练习 11.3：实际中心 Gaussian 协方差 A=4,B=C=2 的真实反变换和真实随机场核，Δ=4、二次相位系数 β=1/2、强度包络系数 1/32、额外衰减 15/32、相干长度 √(16/15)，输入协方差直接证明一致，核为题解所述精确闭式，不只是数值代入。

`GaussianInverse.lean` 是独立数学模块，原始式、题解的固定 Git 字节行段和 SHA-256、公理声明对齐见 `EIGHTH_SOURCE_INDEX.jsonl`；稳定局部锚见 `../../source-anchors/book-mathematical-optical-coherence/08-gaussian-inverse.md`。第11.1一般真实连续演化的 Wigner 剪切关系及整个第11.2定理仍未完成，不作为本批覆盖；已实现的是精确的静态数学密度和逆变换。无设备实作，无共享入口修改。
