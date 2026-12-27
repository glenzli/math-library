# 《点集拓扑》超空间的 Whitney 尺度函数

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 184 章定理 184.3（第 75–101 行；函数定义见第 68–73 行）。
原文件 SHA-256 `81e3bde0802ca4d31f200329385d0ea75bf275b64c7260163c92f76d6ac03610`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
的结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`，也与当前稿源逐字一致。
[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [WhitneyHyperspace.lean](../WhitneyHyperspace.lean) 对应
[稳定锚 h-d3c6183df3846f08](../../../source-anchors/topology-whitney-hyperspace/01-whitney-hyperspace.md)。
公开定理 `exists_whitney` 给出全部原文存在性与性质：存在实值函数，2-Lipschitz
（从而连续），逐点非负，单点为零，真包含时严格增。实值函数的逐点非负条件
精确表达原文值域限制，不放宽它。所有子集采用 Mathlib 的非空紧超空间和 Hausdorff 度量。

采用原文构造。距离最大值由紧空间上的极值定理选择，最小值由 `infDist` 表达。
距离振幅的非负性、统一直径界、两向 Hausdorff 连续性、包含单调性、单点为零均
在文件内证明，而紧性、距离函数性质及级数比较沿用 Mathlib。对真包含取差点，
其距离较小闭集有正下界，选该点附近稠密列元素使最小距离严格下降，此时最大
距离不下降，故对应振幅严格增加。用和为 1 的正权重 `(1/2)^(n+1)`（指标从
0 起始）定义加权和，实际证明逐项可和、Lipschitz 差界与严格级数不等式。
查验 pinned Mathlib 与本库未发现直接对应的 Whitney 超空间函数存在定理。
此定理不要求不可比较的不同集合有不同函数值。仅计定理 184.3，未计其他
超空间命题、公式或习题；3 个私有定义、17 个私有数学辅助定理不作为额外教材对象。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实模块编译及隔离 `lake build MathLibrary.Topology.WhitneyHyperspace` 成功。
共享 `verify_sources.py` 在隔离项目核对一个原文对象的双哈希及一个公开 Lean
定理的类型和传递公理；另逐一打印三个私有定义与十七个私有辅助定理的公理。
全部只依赖标准的 `propext`、`Classical.choice`、`Quot.sound`。
无 `sorry`、`admit` 或人为添加公理。

Math Workspace 隔离 `prepare`、`lean verify`、`lean capture`、`lean build`、
`lean coverage`、`lean dependencies` 成功：一个锚、一个公开声明匹配，零未知锚、
零漂移，一个构建通过。依赖查询成功；不把工具的锚点检查当成数学语义证明。
本次只形成独立 Lean 模块及来源对齐资料，不改变原文或公共导出入口。
