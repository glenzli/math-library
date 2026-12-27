# 单次反位移

本模块对应《相交族与位移法》第2章第 28–42 行的引理 2.3。原文固定在 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`，章节 SHA-256 为 `5b419aa57149184f2dcc2a48e3ef14da72cf5ba406dc00cdbb68ce5642d03457`。[教材来源](../../../../../books/msc-05-intersecting-families-and-shifting/02_star_uniqueness_and_reverse_shifting.md)

[来源索引](SOURCE_INDEX.jsonl)登记引理的原文标题、行区间及双 SHA-256。原文含 0 个稳定 `h-*` 锚点，隔离 Math Workspace 的 Lean 项目数为 0。

| 声明 | 对应 |
| --- | --- |
| `uniform_star` 和 `mem_uniform_star` | 包含中心的全部 `k` 元集。 |
| `compress_singletons` | 对单个集合，Mathlib 的 UV 压缩在缺少 `i` 且包含 `j` 时删去 `j` 并加入 `i`。族压缩直接用 Mathlib 定义，保留替代集已出现时的原成员。 |
| `residual_pair_choice` | 压缩结果以 `i` 为中心时，实际的输出等式推出每个余集在原族中恰好选用 `i,j` 之一。 |
| `residual_labels_agree` | 若不交的余集选用不同标号，原族包含两个不交成员。余集图的连通性由已复核的 [DisjointnessGraph](../DisjointnessGraph.lean) 提供。对路径归纳得到统一标号。 |
| `star_of_singleton_compression` | 保留 `1 ≤ k`、`2*k < Fintype.card α`、一致性、相交性和实际压缩等式，结论为原族等于某一单星。 |

代码对任意有限标号型陈述。取 `α = Fin n` 对应原文的 `[n]`，原文的 `i<j` 蕴含代码所需的 `i≠j`。中心等于 `i` 时，删去两个标号后的底集有 `n-2` 个元素，严格不等式给出 `n-2 ≥ 2(k-1)+1`。当 `k=1` 时，余集全为空集，无需正大小的余集图。中心等于 `j` 时，任何实际替换都会使输出失去中心。中心在两个标号之外时，替换保持中心成员关系。后二种情形用压缩保基数完成集合相等。

已完成引理 2.3 的全部情形。其他章节命题和习题证明沿用各自的来源范围。隔离计算验证了 `n=5,k=2` 的实际压缩，以及教材中 `n=2k=6` 的边界例。

复核使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。将已验收的不交图模块和本模块编译进同一私有 `.olean` 根，置于 Lake 解析后的 `LEAN_PATH` 首位，再从 `formalization/` 运行 `python3 verify_sources.py --index MathLibrary/Combinatorics/IntersectingFamilies/ReverseShifting/SOURCE_INDEX.jsonl`。
