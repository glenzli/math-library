# 末标号分裂、逆位移与不交图的实例

本模块核对《相交族与位移法》第二章前三道习题与配对解答。来源固定在 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`。教材标号 $a$ 写作 `Fin n` 中值为 $a-1$ 的元素。原文没有 Math Workspace 原生锚点，索引沿用原题与题解的标识，并用整文件和原区间的 SHA-256 定位。[习题第 58–74 行](../../../../../books/msc-05-intersecting-families-and-shifting/02_star_uniqueness_and_reverse_shifting.md) · [题解第 43–63 行](../../../../../books/msc-05-intersecting-families-and-shifting/SOLUTIONS.md)

| 原文问题 | Lean 对应 |
| --- | --- |
| 习题 2.1 的两支计数 | `seven_label_branch_sizes` 用实际末标号分裂。两支相交且可搬到六标号底集，分别应用三元和二元的 EKR 上界。两支大小相加等于原族的 $15$，故恰为 $10,5$。 |
| 习题 2.1 的不交见证 | `seven_label_disjoint_witness` 从以 $1$ 为中心的第二支提取 $\{1,3\}$，恢复第七标号得到原族中的 $\{1,3,7\}$，排除 $\{2,4,6\}$。 |
| 习题 2.2 的三个中心 | `five_reverse_shift_classification` 用已有逆位移定理将原族化为单星，证明第一中心的原族恰可能取中心 $1,2$，第二中心没有原族，第三中心恰可取原中心 $3$。`five_star_shift_values` 检查三个实际输出。`five_star_candidate_moves` 逐一核对第二中心的有效替换和第三中心唯一候选已有的目标。 |
| 习题 2.3 的五标号路径 | `five_pair_path` 是现有不交图上的游走，`five_pair_path_spec` 核对长度、无重复顶点以及顶点序列 $\{1,2\},\{4,5\},\{1,3\}$。 |
| 习题 2.3 的四标号分支及门槛 | `four_pair_adjacent_iff` 证明边恰连互补二元集。`four_pair_reachable_iff` 证明游走始终留在该互补对。`four_pair_components` 与 `four_pair_component_count` 列出全部三个分支。`four_pair_replacement_obstruction` 构造相差一项的两个顶点，核对并集外仅一个元素、两点不可达且无共同邻居。 |

末标号和搬运使用 [分裂](../LastLabelSplit/Splitting.lean) 与 [已位移星](../ShiftedStars/Extremal.lean) 模块。单星及逆位移采用 [既有单点压缩定理](../ReverseShifting/Star.lean)。路径与分支使用 [本章的不交图](../DisjointnessGraph.lean)。
