# 练习12.3：真实双标记树深度总和 EGF

固定教材 37c3c1b29ead8fc126872ee508b73188422f7a03，原题82–86、配答 SOLUTIONS.md 801–805、直接上下文7–12及14–28。稳定锚 h-cc106c8dde645893。

| 原文和配答义务 | 真 Lean 证据 |
| --- | --- |
| 真树根与终点双标记，实际深度总和、距离纤维计数 | pointedDepth, totalPointedDepth, pointedDepth_weight_partition, totalPointedDepth_partition, totalPointedDepthEGF_coeff |
| 真双变量外变量求导、rational identity、有限系数与 u=1 合法性 | markedDepthDerivative, markedDepthDerivative_rational, markedDepthDerivative_coeff, markedDepthDerivative_finite, markedDepthAtOne, totalPointedDepthEGF_derivative_at_one |
| 形式代入与实际 EGF T²/(1−T)² | depthOuterSeries_coeff, depthOuterSeries_subst, geometricOuter_derivative_identity, depthOuterSeries_identity, totalPointedDepthEGF_closed |
| 实际前四项、三贡献4/6/3、总系数13、计数312 | rootedTree_initial_four_coeff, pointedDepth_four_coeff_contributions, totalPointedDepthEGF_four, totalPointedDepth_four |

真实图树深度、实际双标记计数、实际 formal derivative 与逐内系数有限代入，固定 Lean4.29.1/Mathlib5e932f97，原源、配答和公理严格验收见 JSONL。
