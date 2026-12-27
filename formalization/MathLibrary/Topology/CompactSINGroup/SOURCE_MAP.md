# 《点集拓扑》紧拓扑群及其子群的 SIN 性质

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 193 章定理 193.2（第 31–49 行；SIN 定义见第 7–11 行）。
原文文件 SHA-256 `4e3fbb5d554a53eedeb55f5c6af92657f3c07d32989cd6a02a6cb3fdb80074e5`，
与独立第二轮审核使用的精确基线 `084d74a79e7e64dd80d77ee0eb3a00630ffeca20`
及当前稿源逐字一致；该册第 1–196 章的第二轮核验记录依据累积清单
`392c65e664944f11b1111cca2b6a973548cbfcd5a69954be4636126548869c44`。
[精确来源索引](SOURCE_INDEX.jsonl)。

主体 [CompactSINGroup.lean](../CompactSINGroup.lean) 对应
[稳定锚 h-dceef8ddb8ccb6af](../../../source-anchors/topology-compact-sin-group/01-compact-sin-group.md)。
新定义 `SIN` 要求每个单位元开邻域都包含单位元开邻域，而后者对每个群元素的共轭映射
之像等于自身（不仅单向包含）。该定义精确对应教材。查验 pinned Mathlib 和本库，
没有该 SIN 邻域判据的现成定义或紧群定理；群、拓扑群、紧性、子群的子空间拓扑、
联合共轭连续性及广义管状邻域引理均采用 Mathlib 既有实现。

两条公开定理共同实现原文。`sin_of_compact` 将单位元开邻域沿联合共轭取开原像，
包含紧全集与单位元单点的积；实际使用广义管状邻域引理取得所有共轭变换统一的小开邻域。
取所有共轭像的并，每项开因为左右平移是开映射。实际证明并集包含单位元、包含于指定
开邻域且在任一共轭下封闭，用共轭逆元亦证明反向包含，故每个共轭像等于这个并。
`sin_subgroup` 将上一步推广为任意 SIN 群的任意子群：子群开邻域是环境开集的原像，
实际限制环境中的共轭不变开邻域到子群，并证明子群内部的共轭像仍等于自身。
无须子群闭或紧，甚至环境不需要额外 Hausdorff 假设。外部导入例实际编译教材中的
紧 Hausdorff 群及其任意子群结论。不声称本章双不变度量存在性等其他对象已经形式化。
这里只计一个源对象、两个公开 Lean 定理，另外一个私有支持定理和一个定义不额外计数。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离项目真实 `lake build MathLibrary.Topology.CompactSINGroup`
通过（1320 jobs）。两条公开定理与私有辅助定理逐一打印公理，
只依赖 `propext`、`Classical.choice`、`Quot.sound`，
定义 `SIN` 仅依赖 `propext`；无 `sorry`、`admit` 或人为增加公理。
共享 `verify_sources.py` 验证一个原文对象的双哈希以及两个公开声明的具体类型和传递公理。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过，一个锚对象匹配两个公开声明，
零未知锚、零漂移、真实构建通过。未修改原文、其他成果或共享导出入口。
