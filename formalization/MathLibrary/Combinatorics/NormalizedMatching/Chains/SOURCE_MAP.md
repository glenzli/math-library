# 均匀等级边缘的有限随机链

本模块核验《序集与格》第 37 章第 39–52 行，固定在 Git 修订 `32a22174cab00dc9d23eec24a82458d6df21a84c`。原文与发布版本及独审结果树逐字一致。该段的原生 Math Workspace 锚点数为零，索引使用原文件和精确行段的 SHA-256。 [教材原文](../../../../../books/ordered-sets-and-lattices/37_normalized_matching_and_q_strong_sperner.md)

| 教材结论 | Lean 核验 |
| --- | --- |
| 从第一层均匀出发，经边逐层采样 | `RankPath` 对每层选一个实际点。`singleRank` 在第一层均匀取值，`appendRank` 用前缀概率乘以最后一步的转移概率。`transition` 将相邻运输的权重乘以出发层的大小，其行和由 `transition_row` 核验为一。 |
| 得到一条贯穿各等级的真实随机链 | `distributionOfTransports` 递归构造完整的路径权重。`appendWeight_prefix_mass` 核验延长后对末点求和恢复原前缀概率。`UniformRankChainDistribution` 记录非负性、总质量一、边支持及每层均匀边缘。若边表示偏序中的严格比较，`strictMono_of_positive` 给出每条正权路径上的严格链。 |
| 每层均匀且条件概率符合公式 | 新层边缘由 `uniform_transition_col` 决定，较早各层的边缘由前缀质量等式保留。`distributionOfTransports_joint` 验证整条链在相邻两层上的联合权重正好等于所选运输，`distributionOfTransports_conditional` 给出给定出发点之后的实际条件概率。 |
| 随机链的均匀边缘反推归一匹配 | `adjacentTransport` 对任意给定的链分布在相邻两层取联合边缘，两侧均匀性给出行列和，边支持给出非边零权重。`normalized_iff_uniform_rank_chain` 复用相邻归一匹配与均匀运输的等价性。 |

构造接受任意有限层数，单层时直接使用均匀分布。 [链分布](UniformRankChains.lean) · [相邻层运输](../Transport/SOURCE_MAP.md)
