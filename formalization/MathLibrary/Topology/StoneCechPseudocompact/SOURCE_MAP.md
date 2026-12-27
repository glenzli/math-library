# 《点集拓扑》伪紧性与 Stone–Čech 紧化

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 189 章定理 189.3（第 43–49 行；定义见第 7–9 行）。
原文文件 SHA-256 `204fed6086eedfe637edd1bba5d69f5910dbb98d12f765de1effa51d2d451009`
与独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48` 及当前稿源逐字一致。
[精确来源索引](SOURCE_INDEX.jsonl)。

主体 [StoneCechPseudocompact.lean](../StoneCechPseudocompact.lean) 对应
[稳定锚 h-1ca86f36cae02d92](../../../source-anchors/topology-stone-cech-pseudocompact/01-stone-cech-pseudocompact.md)。
公开定理 `pseudocompact_iff_gdelta_dense_stoneCech` 给出完整双向等价：
非空空间每个连续实值函数的绝对值均有一致有限上界，当且仅当其 Stone–Čech
单位映射的像与每个非空 Gδ 集相交。Mathlib 已有 Stone–Čech 的紧 Hausdorff
空间、连续稠密单位映射及紧 Hausdorff 值域的延拓；完全正则 Hausdorff
情形（`T35Space`）下单位映射是稠密嵌入，因此该像版本的结论精确覆盖教材子空间
版本。一般非空源空间不必假设单位映射为嵌入；专门编译了带 `T35Space` 的
外部引用示例，验证稠密嵌入和等价式可以同时取得。查验 pinned Mathlib 和本库
未见该伪紧性刻画，不重新定义已存在的紧化构造。

正向直接复用已发布的 [PseudocompactGDelta.lean](../PseudocompactGDelta.lean)
定理 189.2（成果 `math1228-topo-pseudocompact-gdelta-validated`，
依赖 SHA-256 `28ab68035156c29db8ae5f6994e46e3658a7dccfa06e447f582842251a04e90e`），
它同时依赖 [GDeltaZeroSet.lean](../GDeltaZeroSet.lean)（引理 189.1 的模块，
SHA-256 `18ae48a2d776b784d4600ab6c6c5a97a959ef3f56b54986ff7fbaddfcc09d152`）。
反向并不假设任意其他紧化具有相同延拓性质。固定任意连续实值函数，
实际构造取值于紧区间子类型 [0,1] 的正函数 (1+|f|) 的倒数，并由
Stone–Čech 普遍性质连续延拓。紧性给出最小值；若最小值为零，其非空零点集
由实直线单点的 Gδ 性和连续性得为 Gδ，故必与原空间像相交，矛盾。
因此最小值严格正，直接证明它的倒数是 |f| 的有限一致上界。
只计本次定理 189.3 的一个教材对象及一个公开声明，不把依赖的前两条结果
重复计数，也不声称本章其余对象或习题已形式化。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
在临时隔离项目逐字复制两项依赖，实际编译依赖与本模块；
`lake build MathLibrary.Topology.StoneCechPseudocompact` 成功。
独立运行 `#print axioms`，新公开声明只依赖 `propext`、
`Classical.choice`、`Quot.sound`，无 `sorry`、`admit` 或人为添加公理。
共享 `verify_sources.py` 核对本次原文对象的双哈希、锚、公开 Lean 类型与传递公理。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 成功；隔离扫描含前两条实际依赖的锚和声明，
三个对象三个声明全部匹配、零未知锚与漂移、真实构建通过。
仅在临时隔离目录重命名依赖锚文件以避免重复章号，它们的内容与仓库原件
逐字一致。未修改原文、已发布依赖或共享导出入口。
