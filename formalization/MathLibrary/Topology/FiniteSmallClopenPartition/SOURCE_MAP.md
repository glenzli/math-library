# 《点集拓扑》有限小直径开闭划分

固定教材对象为第161章引理161.1（第9–20行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整页字节一致。
整文件 SHA-256 `729f5afe9b94ea4d96ee5464850a14b13639a116416b834830df8e343114068a`；
零维定义及完整引理7–20行 SHA-256
`b012d128c4988b27f639ed4d03304a4a185ddce01bf57cfecab0b4a1478434bc`；
原引理及证明9–20行 SHA-256
`baef7d515a6ff2a99c2a6307e31dd3dc33c6a9e4ef8e9fa808e5d0adf9853287`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-81fa1f9045702590](../../../source-anchors/book-point-set-topology/16101-finite-small-clopen-partition.md)。

## 完整数学语义

[Lean模块](../FiniteSmallClopenPartition.lean) 的
`exists_finite_small_clopen_partition` 断言真实紧度量空间且所有开闭集构成拓扑基时，
任意非空开闭集 A、任意 ε>0，存在正整数 m 与 `Fin m → Set X`
的真正有限划分，每块非空、开闭、有界、直径严格小于 ε，任意不同索引不交，且全部并恰为 A。

实际选择每个 A 中点的开闭邻域，包含于原 A 与半径 ε/3 的开球的交。
原 A 是紧空间的实际闭子集，因而真实紧，取有限子覆盖。
由标准 `totallySeparatedSpace_of_t0_of_basis_clopen` 转移得到全不连通条件，
直接复用 Mathlib 既有 `exists_clopen_partition_of_clopen_cover`：
以空集合为预定闭集，得到相对原有限开闭覆盖的真正两两不交开闭细化。
该一般标准结果允许空成员、也不负责度量尺度与恰好正有限索引；
此处给出原教材实质增量，保留全部真非空块，证明其子类型非空，
再用实际有限类型等价 `Fintype.equivFin` 重编号，确保每个成员一次且不引入空块。
因细化块仍包含在原小球中，实际有界、直径至多 (2ε/3<ε)；
由等价单射继承不交，双包含证明完整覆盖 A。

1完整编号引理、1公开锚声明、无私有辅助。不重复 Mathlib 的一般开闭细化。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
1235 jobs 实际构建通过，无源警告。
4个外部真实 Lean 例验证完整有限非空严格直径划分、A中任一点唯一成员及每块包含于原 A、
实际同块任意两点距离严格小于 ε、非空全空间特例。
公开声明真实传递公理仅标准三公理；精确源索引与实际书域唯一页结构验证通过，
无结构错误警告、未知或漂移。
仅新增独立四本地工件，不提交推送，不改旧批、共享入口、受限范围或旧结构冲突。
