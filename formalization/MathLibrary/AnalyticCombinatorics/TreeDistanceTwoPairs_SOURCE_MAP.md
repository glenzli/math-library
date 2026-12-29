# 练习12.2：真图距离2的无序对数期望

固定教材 37c3c1b29ead8fc126872ee508b73188422f7a03，原题76–80、原配答 SOLUTIONS.md 795–799、直接上下文14–19。稳定锚 h-2a898b36d2733941。

| 原文及配答义务 | 真 Lean 证据 |
| --- | --- |
| 真实际无序对计数、距离2筛选 | increasingVertexPairs_mem, increasingVertexPairs_card, distanceTwoPairFinset, distanceTwoPairCount, distanceTwoPairCount_indicator |
| 原固定对概率1/3，全体15无序对、真实 E=5 | distanceTwo_six_pair_probability, distanceTwo_six_pair_mean |
| 两步简单路、实际图距2与唯一中点双向、真图恒等式 | actualTwoStepPath_isPath, twoStepPath_dist, actualTwoStep_midpoint_unique, actualTreeDistance_two_iff_midpoint, actualTwoStep_midpoint_count, distanceTwoPair_center_identity |
| 真实 Prüfer 单点二项式分布加权期望、Pascal | six_degreeMinusOne_expect, six_degreeMinusOne_first_mean, six_degreeMinusOne_choose_mean, six_degree_choose_mean |
| 独立真图度数期望核对 | distanceTwo_six_prufer_mean |

原两算法均完整：真实图距离、真实无序对和真实唯一简单路与真邻点 finset；真正 Prüfer Bin 单点分布、全部数值、独立计算。固定 Lean4.29.1/Mathlib5e932f97，原源及配答、公理见 JSONL。
