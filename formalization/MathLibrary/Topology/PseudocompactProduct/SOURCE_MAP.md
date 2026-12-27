# 《点集拓扑》非空紧因子乘积的伪紧性

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 191 章定理 191.3 及该定理之后的反向说明（第 31–48 行）。
原文文件 SHA-256 `f0358d505c33c13754bf68efff7971690f0912823ddb208422c391ae68275733`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`，与当前稿源逐字相同。
[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [PseudocompactProduct.lean](../PseudocompactProduct.lean) 对应
[稳定锚 h-9fe2ac0d62d2afc2](../../../source-anchors/topology-pseudocompact-product/01-pseudocompact-product.md)。
公开定理 `pseudocompact_prod_iff` 给出双向等价：对任意拓扑空间 X 以及非空紧空间 K，
X × K 伪紧当且仅当 X 伪紧。直接复用已发布
[PseudocompactGDelta.lean](../PseudocompactGDelta.lean) 中的 `Pseudocompact`
定义（成果 `math1228-topo-pseudocompact-gdelta-validated`，
依赖 SHA-256 `28ab68035156c29db8ae5f6994e46e3658a7dccfa06e447f582842251a04e90e`）。
此依赖又引入 [GDeltaZeroSet.lean](../GDeltaZeroSet.lean)（SHA-256
`18ae48a2d776b784d4600ab6c6c5a97a959ef3f56b54986ff7fbaddfcc09d152`），
本定理不调用零点集或 Gδ 稠密判据。查验 pinned Mathlib 和本库，
没有这一伪紧乘积刻画的现成定理。

正向复用 Mathlib 已有的 `ContinuousMap.curry` 将连续乘积函数柯里化；
在紧空间的连续实函数空间上，紧开拓扑与一致度量相容，范数是逐点规范上确界，
并支配各点取值的绝对值。实际构造连续范数函数，由源空间伪紧性的定义获得
全局有限上界，再控制每个乘积点的取值。该证明与教材中证明连续最大值函数的
做法语义一致，直接采用已形式化的一致范数定理，不重新引入重复基础设施。
反向实际将任意源连续实函数与第一投影复合，利用乘积伪紧性获得界并在非空紧因子的
某个点处取值，得到源伪紧性。没有额外分离公理，且不推称一般伪紧因子的乘积
也满足结论。此处只计教材定理 191.3 一个源对象和一个公开 Lean 声明；
第 48 行是同一对象的反向补充，未将其或依赖结果额外计数。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
在隔离项目逐字复制已发布的前两模块作为只读依赖，
真实 `lake build MathLibrary.Topology.PseudocompactProduct` 编译通过（1892 jobs）。
外部导入例实际验证闭实区间 [0,1] 的紧因子特例；并单独打印新声明的公理，
只依赖 `propext`、`Classical.choice`、`Quot.sound`，无 `sorry`、
`admit` 或人为增加公理。
共享 `verify_sources.py` 核对实际一个原文对象双哈希及一个公开 Lean 声明类型和传递公理。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过。隔离目录包含本次及两项只读依赖，
三个锚、三个公开声明均匹配、零漂移、零未知锚、真实构建通过。
只在临时隔离目录重命名依赖锚的文件名以避免重复章号，
锚和模块内容均与仓库原件一致。未改原文、已发布模块或共享导出入口。
