# 练习14.2：真实无根森林图计数、分块及 EGF

固定原修订 37c3c1b29ead8fc126872ee508b73188422f7a03；原76–80、配答881–891，锚 h-4c3207ec7df94408。独立习题完整 proved。

| 真义务 | Lean |
| --- | --- |
| 真实无根森林图、分块双射及分量数保存 | UnrootedLabelledForest, unrootedForestPartitionEquiv, unrootedPartition_components_card |
| 真无根类及无序分块实际有限计数 EGF | unrootedTreeClass, unrootedForestWithK_equiv, unrootedForestByKCount, unrootedForestWithK_egf, unrootedForestWithK_coeff |
| 真实图无环、实际边数计数与四个计数 | unrootedForest_two_edges_acyclic, fourForestSelectionEquiv, fourForestEdgeSelection_count, fourForest_actual_counts |
| 独立实际 U^k 系数和阶乘核对 | unrootedTreePower_coeff_succ, fourForest_power_coefficients, fourForest_EGF_checks |
| 全体真实图分量数纤维、缩放卷积 | unrootedForestEnumerate, unrootedForestWeightSum_by_components, criticalUnrootedTreePower_coeff, unrootedForestScaledCount_convolution |
| 真实形式标记 exp 与实际图系数 | unrootedForestMarkedCoeff_convolution, criticalUnrootedTreeSeries, unrootedForestMarkedSeries_exp, fourForest_markedCoeff_actual |

四点真实图通过实际六个无向边的子集直接独立计数（与配答的1+3、2+2中间分拆不同，同一分量计数结论），真实 EGF 不用这些数反推，严格独立核对。没有计入临时选根，也没有额外统计公式14.3上下文。
