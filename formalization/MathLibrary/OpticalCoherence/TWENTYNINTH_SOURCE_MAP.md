# 数学光学相干性：第二十九批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前二十八批与共享入口不动。

**2 个完整新增原文对象**：习题26.2、26.4与各自完整题解。只涉及真实有限矩阵、排列及概率测度。

- `BowtieDeterminant.lean`：实际五阶双三角形共点矩阵，真实五/四/三阶 determinant 展开及复指数恒等式，严格原五阶 determinant 公式。实际非零元素位置判据、逐剩余顶点枚举真实排列列表且成员当且仅当原列表 permutation，筛真实支撑、Lean 核内计算验证无重复、20种及1/6/5/4/4实际分类，独立互核原题解。
- `SharedEdgeCycleDeterminant.lean`：实际共享边四阶矩阵/真实复指数交叉实部，正反角真实det差4ρ⁴ sinα sinβ，真实指定参数精确 √6/625>0；实际有限 Hermitian 酉谱和 Gershgorin 正定界给两个矩阵真 PD，完整主子式真等于 det、实际 Gaussian 联合概率 measure 因 det 不同而不同。

源文准确跨度、哈希、原题解配对与声明、公理见 `TWENTYNINTH_SOURCE_INDEX.jsonl`；锚 `../../source-anchors/book-mathematical-optical-coherence/29-graph-determinant-examples.md`。
