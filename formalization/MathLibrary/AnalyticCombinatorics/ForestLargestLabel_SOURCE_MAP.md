# 练习15.3：实际均匀并列最大树选择的固定标签余量概率

固定来源 ce996c84cc27e84d94f6407657cd57eb3fb0670b；原69–73、配答935–939，锚 h-471796c59826761b，唯一独立练习完整 proved。

| 真义务 | Lean |
| --- | --- |
| 真实无根森林图置换及可达关系/分量集合映射、大小保持 | forestGraphRelabel, forestRelabel_part, forestRelabel_parts, forestRelabel_largestSize, forestLargestChoices_relabel |
| 真实并列最大块均匀 PMF 与固定标签事件精确完整质量 | forestLargestChoices_nonempty, forestLargestChoicePMF, forestLabelOutsideGiven_uniform |
| 真条件概率重标号对称，求所有标签条件概率之和恰余量 | forestLabelOutsideGiven_relabel, forestLabelOutsideGiven_sum |
| 两阶段实际概率及任意标签置换不变 | forestLabelOutsideProb, forestLabelOutsideProb_relabel, forestLabelOutsideProb_same |
| 真图平均和余量 PMF 一阶矩一致、精确单个概率 | forestAllRemainderEventsEquiv, forestRemainderMean_eq_graph_sum, forestLabelOutsideProb_sum, forestLabelOutsideProb_exact |
| 标签1的实际概率与1/n原渐近 | forestFirstLabelOutsideProb_equiv |

复用实际森林余量 PMF/真实均值严格验收。原题及配答全体所求，固定工具链单目标 strict、公理及源锚，不重跑全仓。
