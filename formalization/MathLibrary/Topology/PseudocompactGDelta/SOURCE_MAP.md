# 《点集拓扑》伪紧性推出紧化中的 Gδ 稠密

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 189 章定理 189.2（第 29–37 行，定义见第 7–9 行）。
原文件 SHA-256 `204fed6086eedfe637edd1bba5d69f5910dbb98d12f765de1effa51d2d451009`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
的结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`，当前稿源逐字一致。
[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [PseudocompactGDelta.lean](../PseudocompactGDelta.lean) 对应
[稳定锚 h-ac3c9ba1c0298d69](../../../source-anchors/topology-pseudocompact-gdelta/01-pseudocompact-gdelta.md)。
`Pseudocompact` 表示每个连续实值函数的绝对值存在统一有限上界；
`GDeltaDense` 表示与每个非空 Gδ 集相交。公开定理
`gdelta_dense_of_pseudocompact` 断言伪紧源空间到紧 Hausdorff 目标空间的任意稠密
连续映射均有 Gδ 稠密的像，包含教材紧化这一特例。并不要求映射为嵌入或源空间
完全正则；定理没有关于紧化上的函数延拓能力的额外假设。

明确复用已独立验证释放的 [GDeltaZeroSet.lean](../GDeltaZeroSet.lean) 引理 189.1
`exists_zeroSet_subset_of_gdelta`（成果 `math1228-topo-gdelta-zero-validated`，
依赖模块 SHA-256 `18ae48a2d776b784d4600ab6c6c5a97a959ef3f56b54986ff7fbaddfcc09d152`）。
反设像不与某个非空 Gδ 集相交。该引理给出在该集合指定点为零、全零点集包含于
该集合的连续单位区间值函数；其限制在原空间上严格正，实际构造连续倒数。
伪紧性给出全局界。由稠密性，连续函数在零点附近的足够小值开集与像相交，
故倒数超过所给界而矛盾。查验 pinned Mathlib、本库未发现此相同的伪紧性定理。
不重复零点集构造，也不声称任意紧化的反方向判据、其他定理及习题已形式化。
只计定理 189.2，两个支持定义不作为额外教材对象。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
精确复制已释放的前一模块为只读依赖，真实模块编译及隔离
`lake build MathLibrary.Topology.PseudocompactGDelta` 成功。
共享 `verify_sources.py` 在隔离项目核验本次一个原文对象的双哈希、一个公开 Lean
定理的类型与传递公理；再逐一打印两个定义与该定理的公理，均只依赖
`propext`、`Classical.choice`、`Quot.sound` 中的公理，
其中 `GDeltaDense` 不依赖任何公理。无 `sorry`、`admit` 或人为添加公理。

Math Workspace 隔离 `prepare`、`lean verify`、`lean capture`、`lean build`、
`lean coverage`、`lean dependencies` 成功。隔离项目包含实际复用的引理与本次
新增定理，两个锚、两个公开声明，均匹配，零未知锚、零漂移、两个构建通过。
仅在临时隔离目录将前一引理锚文件名调整为不同章号，避免扫描重复；前一锚点
和模块的内容与仓库原件逐字一致。依赖查询成功。
本次只形成独立 Lean 模块及来源对齐资料，不改变原文、前一成果或共享导出入口。
