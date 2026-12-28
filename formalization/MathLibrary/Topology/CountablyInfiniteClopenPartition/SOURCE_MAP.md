# 《点集拓扑》可数无限小直径开闭划分

固定教材对象为第162章引理162.2（第21–30行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `f1ee7bc112222fe480a266573c8e8907cbbc900a1bdc7ac20617db966df6dc1d`；
原设定与完整引理19–30行 SHA-256
`565172875df2ef1faddc9bd19aec28f9b5063d50a7d8a8791f3c7db6030b80a6`；
原引理及证明21–30行 SHA-256
`08bc529ef8baeb19112c02549946ff6bfbe474a153826864f77a0bf107604052`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-64c4fb58a7685e8a](../../../source-anchors/book-point-set-topology/16202-countably-infinite-clopen-partition.md)。

## 完整数学语义

[Lean模块](../CountablyInfiniteClopenPartition.lean) 的
`exists_countablyInfinite_clopen_partition` 对实际完全可分 MetricSpace、
真实开闭拓扑基、任意点没有紧邻域，及任给非空开闭集 A、ε>0，证明存在
**真正的**自然数索引函数 P : ℕ → Set X。每个 P(n) 非空、开闭、有界，
实际 Metric.diam P(n)<ε，且两两不交、并集严格等于 A。非空和两两不交
保证每个指标是不同成员，故是恰好可数无限个，而不是有限划分或允许任意
空项的至多可数覆盖。

证明忠实复用教材机制：

1. A 非空开闭，若紧将构成其中一点的紧邻域，故非紧；闭子集完全，
   由标准完全与全有界推出紧的逆否得到非全有界，真实
   `Metric.totallyBounded_iff` 给出 η>0 无有限个半径 η 的球可以覆盖 A。
2. r=min(η,ε)/4。使用实际 clopen basis，在每个 x∈A 的
   A∩ball(x,r) 内选开闭邻域。空间可分度量故第二可数且遗传 Lindelöf，
   直接用标准 indexed_countable_subcover 得真实自然数索引覆盖。
3. 标准 `disjointed` 移除每一编号以前的有限并，不移除无限个开闭集。
   由有限并及差的真正开闭性、`disjoint_disjointed` 与
   `iUnion_disjointed` 得每个块开闭、两两不交及覆盖 A；
   每块又在半径 r 的球内，真实有界且直径≤2r<η,ε。
4. 若非空成员的指标集 I 有限，逐个实际成员选中心，其 η 球将有限覆盖 A，
   与1矛盾，因此 I 无限。I 是 ℕ 的子集而可数，用 Mathlib
   `nonempty_equiv_of_countable` 给真实 ℕ≃I，由此重排非空成员；
   实际双射保证不重，覆盖等式及所有原条件均保存。

Mathlib已有 Lindelöf、有限前缀去重、完全全有界紧与可数无限集双射理论，
直接复用；未找到包含本引理真实无限数量、严格小径及开闭划分的直达命题。
1完整原编号引理，1公开锚与1私有差分开闭性辅助，不计新独立编号。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
实际隔离1238 jobs构建通过，无源警告；四外部实际 Lean 验收例核验真实
range 可数且无限、每个 A 中点存在唯一归属指标、每块任意两点距离严格小于 ε、
完整原命题。verify_sources.py 已核验精确源码与锚和唯一公开声明实际传递公理；
另1私有同源实际回放，均仅标准三公理。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 全通过；
1匹配/current/build-passed、1锚声明、0未知/漂移。
正式书域16202实际 bookKey=book-point-set-topology、chapter=16202、issueCount=0；
与已释放16201相邻正式页联合投影零结构错误警告，各页issueCount=0。

仅四独立本地工件，无修改教材、旧页、共享入口、保护范围，未提交推送。
