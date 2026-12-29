# 数学光学相干性：第七批局部形式化

固定来源：`37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1，Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。既有六批实现、索引及公共入口保持不变。

**2 个完整新增原文数学对象** (1 个原文公式及其上下文数学论证，1 个习题及其配对题解；0 partial，0 mathlib-only)：

- 式 11.3：在实际任意非负方差 r=ℓ⁻²（零对应 ℓ=∞）的真实 Gaussian 概率测度与复随机函数上，证明联合可测与平方可积，精确计算二次相位后的连续协方差核、点强度和实际 Hilbert 协方差迹。直接分析中点差距的真实 Fourier 积分，建立实 Gaussian 条件密度；以任意非负可测函数的积分等式和真实测度外延证明联合 density 测度正是两个独立 Gaussian 经 (U,Z)→(U,βU+Z) 的推前，不只写形式 PDF。证明实际概率质量为一、两个一阶矩及三个二阶矩，并按真实中心协方差积分定义计算矩阵和行列式，得到源式 11.3 的两个精确表达。
- 练习 11.4：利用复 L² 上实际 Mathlib Plancherel 等距同构，转换源角频率 p=2πξ，构造真实模一二次相位 Fourier 乘子及其逆。验证实际 Fourier 侧 a.e. 公式、酉性和两个伴随复合恒等式。对任意有界复线性算子及其单位本征向量证明共轭后本征关系、范数及同一非零本征空间线性等价与维数保持；同一真实算子亦保持 Hilbert 随机场的均方能量并共轭协方差。没有 Gaussian 假设，非简单重命名标准库的抽象等距结论。

`GaussianJointDensity.lean` 是真实初始 Gaussian 随机场、角频率 Fourier 积分、概率密度及其实际矩阵；`FourierUnitary.lean` 是真实复 L² 的数学酉算子与谱共轭模块。精确原文与题解行段、SHA-256、源对应 Lean 声明和公理报告见 `SEVENTH_SOURCE_INDEX.jsonl`；局部稳定锚见 `../../source-anchors/book-mathematical-optical-coherence/07-fourier-gaussian.md`。本批不主张一般核 Wigner 非负、一般连续演化剪切或其余尚未形式化题目的结论，不涉及应用设备实现，不改变共享入口，不作全仓验收断言。
