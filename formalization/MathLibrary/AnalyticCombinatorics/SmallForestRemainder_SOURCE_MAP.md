# 练习15.1：真实小余量三个精确概率及极限

固定来源修订 74208c588675615c7da6564a56b36b0fff4744f4；原57–61、配答923–927，锚 h-4237109dae47fdd4。本章源与先前冻结版本字节相同。唯一独立习题完整 proved。

| 真义务 | Lean |
| --- | --- |
| 真边集和至多两标签森林图的双射 | SmallForestEdgeSelection, smallForestSelectionGraph_edgeSet, smallForestSelectionGraph_acyclic, smallForestSelectionEquiv |
| 三真实图计数与临界系数 | smallForest_actual_count, smallForest_zero_one_two_counts, smallForest_critical_coeffs |
| 真 n≥5 三余量概率精确式 | forestRemainder_zero_one_two_exact |
| 真实极限 PMF 三点质量与三概率 Tendsto | forestRemainder_zero_one_two_limit_mass, forestRemainder_zero_one_two_limits |

原真图计数、归一概率与点概率极限使用已验定理15.1；具体小图计数及精确三数本地独立验证。不重证已有 Mathlib 标准结论。按负载约束只验证目标 strict 内核、真公理报告及原源/配答/锚，不重跑全项目。
