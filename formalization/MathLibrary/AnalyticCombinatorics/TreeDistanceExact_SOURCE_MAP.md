# 命题12.1、练习12.1：真实带标号树图距离的精确分布

固定原教材 37c3c1b29ead8fc126872ee508b73188422f7a03，原命题14–28及直接上下文7–12、32–36；原习题70–74与配答 SOLUTIONS.md 789–793。稳定锚 h-d5b8c6e8e01f640a、h-75ec2184993118dd。真实 SimpleGraph.dist，不以抽象替代模型代替图距离。

| 原源义务 | 实际 Lean 证据 |
| --- | --- |
| 真实图距离及唯一简单路径、重标号 | actualTreeDistance, uniqueTreePath_length_dist, actualTreeDistance_pos, actualTreeDistance_le, actualTreeDistance_relabel |
| 真双标记路径删/重建限制、EGF Lagrange 系数 | doublyPointedDistanceSequenceEquiv, distancePointed_egf_coeff, rootedPathPower_coeff, distancePointed_count |
| 真实异标签有序对及固定标签概率 | doublyPointedDistancePairEquiv, distinctOrderedPairs_card, distancePointed_count_fixed, distanceCount_fixed_formula, distanceProbability_exact, distanceProbability_zero_outside |
| 独立指定森林完成计数 | specifiedPathForest_acyclic, specifiedPathForest_component_count, specifiedPathForest_component_product, specifiedPathForest_completion_count, specifiedPathForest_support_iff |
| 实际中间有序标签、唯一支持、图纤维分解 | innerPathListEquiv, otherPathLabels_card, innerPathList_count, innerPathFromTree_support, fullPathList_nodup, treeDistanceForestEquiv, distanceCount_fixed_forest_formula |
| 真双变量形式 EGF 及有限贡献 | markedTreeDistanceSeries_coeff, markedTreeDistanceSeries_geometric, markedTreeDistanceSeries_rational, markedTreeDistanceSeries_finite_size |
| 真尾递推及完整尾式 | distanceTailProduct_succ, distanceTail_split, distanceTail_zero_of_ge, distanceTail_exact |
| 五点真实尾、点质量、期望（原习题及配答） | distanceFive_tail_table, distanceFive_distribution, distanceFive_mean |

命题明确给出原文两条独立计数路径的完整实际数学对象与双射，非 EGF 同一证明重复表述。真实指定路径森林缩并完成计数包含整树路径边界；中间标签列表与嵌入计数和唯一支持给真实分解。实际尾式及五点分布/均值均严格验证。Lean4.29.1 / Mathlib5e932f97，原源/答案/公理核验见 JSONL。
