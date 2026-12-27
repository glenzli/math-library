# 《点集拓扑》Čech 完备空间的可数乘积

固定教材对象：第 186 章定理 186.2（第 28–37 行），
固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`。
[精确来源索引](SOURCE_INDEX.jsonl)。
原文整文件 SHA-256 `b29e010fec800208aa6cddceff8dc48897cef054a93d9b3b865e0af5b229143e`，
该定理固定原文片段 SHA-256 `f35d05325088f78cfbf977dcd3ab984f403df0a4b3815e0f05687eda78be5a97`。
独立第二轮严格数学审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）与当前稿源的整文件及定理片段均逐字一致。

[Lean 模块](../CechCompleteProduct.lean) 对应
[稳定锚 h-892b880993a9c028](../../../source-anchors/topology-cech-complete-product/01-cech-complete-product.md)。

## 数学内容

查验 pinned Mathlib 和本库，现有库具有乘积紧性、Hausdorff 性、乘积嵌入、乘积稠密性
以及 Gδ 集的逆像和可数交结果，本次不重新证明它们；未发现现成的可数乘积 Gδ 紧化存在定理。
第一公开声明 `product_gdelta_compactification` 使用已有
`IsEmbedding.piMap`、`DenseRange.piMap` 得到各坐标嵌入的实际乘积稠密嵌入，
用 `Set.range_piMap` 建立实际乘积像为所有坐标投影对相应因子像的逆像之交的完整等式。
以 `isGδ_induced`、`IsGδ.iInter` 证明该像 Gδ，而非仅证明包含关系。
由 Mathlib 的乘积紧性和 Hausdorff 类实例同时得到两个实际性质。
因此给定任意可数（包括有限）的指标集和一组实际的紧化，明示该乘积的紧化见证。

第二公开声明 `exists_gdelta_compactification_pi` 直接陈述教材定义下的存在结论：
给定每个因子存在紧 Hausdorff 空间及 Gδ 稠密嵌入，选择各自的实际类型、拓扑、
紧性、Hausdorff 性及嵌入，形成其依赖类型积，然后调用前一个精确构造。
结果空间宇宙是指标与各紧化宇宙的最大值，允许各因子及紧化类型不同。
两个结果均包含原文非空情形，且不需要额外把空情形排除。
另有外部编译例，在原教材 ℕ 指标、各因子非空、给定紧化条件下
调用存在结论；以及 Fin 3 指标调用显式紧化构造。
没有将结论推广至不可数指数，没有声称依赖的前置 Mathlib 结果为新增对象。
只计一个原文定理、两个公开 Lean 声明。

## 验收

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.CechCompleteProduct` 通过（897 jobs），
真实外部导入例编译通过；分别打印两个公开声明的公理，均仅依赖
`propext`、`Classical.choice`、`Quot.sound`，没有其他声明私自引入公理、占位证明。
共享 `verify_sources.py` 检查固定教材对象的整文件/片段双哈希、实际锚及两个公开声明的公理。
Math Workspace 的 prepare、lean verify/capture/build/coverage/dependencies 隔离验收通过。
本次未修改教材、之前已释放模块或共享导出入口。
