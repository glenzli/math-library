# 单点位移的保持性与终止

本模块对应《相交族与位移法》第1章 §1.2 的引理 1.1 及势函数论证。教材固定于 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`，第1章文件 SHA-256 为 `30321260b46c25491a1c75f52ba112183b2236ad6617abfdf2488c0d376ace2f`。[教材来源](../../../../../books/msc-05-intersecting-families-and-shifting/01_shifting_and_ekr_bound.md)

[来源索引](SOURCE_INDEX.jsonl)记录固定教材原文的标题、行区间和双 SHA-256。原文有 0 个稳定 `h-*` 对象，隔离 Math Workspace 配置有 0 个 Lean 项目。

| 原文对象 | Lean 对应 |
| --- | --- |
| 单点位移 | 用 Mathlib 的 `UV.compression {i} {j}`。目标标号为 `i`，移除标号为 `j`。目标集合已经在原族中时，原成员保留。 |
| 引理 1.1 的一致度与大小 | 单点集基数相同，直接使用 `Set.Sized.uvCompression` 和 `UV.card_compression`。 |
| 引理 1.1 的相交性 | `singleton_shift_intersecting` 使用实际 UV 成员关系。若压缩后的两个成员不交，至少一个是新出现的成员，其原像由换回 `j` 得到。另一个成员不含 `i`，原来已在族中。相交性迫使它含 `j`，压缩后仍保留则它的替换也在原族中。这两个原族成员不交，得到矛盾。 |
| 已位移与势函数 | `shifted_iff_replacement_closed` 把每次压缩固定全族与原文的替换闭包对应起来。`shiftPotential` 使用 `Fin n` 的标签值加一。实际移动的单个成员恰好少 `j-i`；保留成员的权重相同，移动成员的像互异。 |
| 有限步终止 | `singleton_shift_potential_lt` 证明向较小标号的位移只要改变了族，就会严格降低势。`properShift_wellFounded` 给出良基关系。`exists_shifted_family` 构造有限步路径，并随路径保留族基数、一致性及已有的相交性。 |

引理 1.1 的相交性适用于任意互异标号。向较小标号移动的限制用于势函数终止。独立小规模枚举覆盖底集大小 2 至 5 的 21,788 次单点位移，并核对目标已在原族中的保留情形。

复核使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。将本模块的私有 `.olean` 根放在 Lake 解析后的 `LEAN_PATH` 首位，再从 `formalization/` 运行 `python3 verify_sources.py --index MathLibrary/Combinatorics/IntersectingFamilies/ShiftPreservation/SOURCE_INDEX.jsonl`。
