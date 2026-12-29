# 命题15.3：真实均匀森林余量的均值、二阶矩及方差

固定来源 e220767828d33e502f6a20625a7aa0440976984a；原36–49、背景7–20，锚 h-72034e1234968842。唯一独立命题完整 proved。

| 真义务 | Lean |
| --- | --- |
| 实际连通分量的平衡子族与真装饰划分/补集恢复 | forestBalancedSubset_exists, forestBalance_complement_sup, forestBalanceJoin_split, forestBalancedSplitForget_select |
| 真实坏事件注入、标签选择-两真森林的准确计数上界 | forestBalancedSplitSelect_injective, forestBalancedSplitData_card, forestNoLargeTreeEvent_card_le, forestBalancedSplit_scaled, forestNoLargeTreeProb_le |
| 真实 a,u 的两侧幂界，(15.3) O(n^-3/2) | forestCriticalMass_asymptotic, forestPowerBounds, forestNoLargeTreeProb_power_bound |
| 实际完整 PMF 尾及有限阶矩、好坏划分 | forestBadSizesEquiv, forestNoLargeTreeProb_eq_bad_mass, forestRemainderMoment_split, forestRemainderMoment_eq_tsum |
| 实际 forest EGF 求导、true pointing 与 ∑ s a_s | forestCriticalSeries_derivative, forestCriticalMass_pointing, forestCriticalMass_firstMoment |
| 真实比值界、DCT 及坏区消失，一阶趋1 | forestRemainderRatio_bounds, forestRemainderGoodFirst_limit, forestRemainderBadFirst_limit, forestRemainderMean_limit |
| sqrt telescoping 上界、实际整区间正下界，二阶矩同阶 | forestHalfPower_sum_bound, forestRemainderGoodSecond_upper, forestRemainderBadSecond_upper, forestRemainderSecond_lower, forestRemainderSecond_bounds |
| 实际中心方差，相同正双侧阶数 | forestRemainderVariance, forestRemainderVariance_eq_central, forestRemainderVariance_bounds |

真实图和余量 PMF、Stirling及前序真森林 EGF 精确复用。固定工具链、单目标 strict、公理与原来源锚校验，不重跑全项目。无未证隐藏条件。
