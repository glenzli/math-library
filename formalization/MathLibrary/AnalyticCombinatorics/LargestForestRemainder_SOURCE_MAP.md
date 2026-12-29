# 定理15.1：实际最大树移除后的真余量分布

固定原修订 37c3c1b29ead8fc126872ee508b73188422f7a03；原9–20，锚 h-4f7b69d212796771。唯一独立定理完整 proved。

| 真义务 | Lean |
| --- | --- |
| 任意标签子集的真实无根树装饰、真有限计数 | ForestPartitionOn, forestPartitionOn_card |
| 固定实际块的拆分/重建双射 | forestPartition_avoid_block, forestPartition_removeBlock, forestPartition_addBlock, forestPartition_blockEquiv |
| 真实连通块最大值及唯一性 | forestLargestSize, forestRemainderSize, forestPartition_large_block_max, forestPartition_large_block_unique, forestPartition_max_exists |
| 真实余量事件、真组合计数 | LargestForestRemainderEvent, forestRemainder_eventEquiv, forestLargeBlockData_card, forestRemainder_event_count |
| 真实临界森林系数可和、指数质量 | forestCriticalMass, forestCriticalMass_tsum, forestCriticalMass_total |
| 实际 uniform 图余量推前、精确(15.2)概率 | forestRemainderPMF, forestRemainderPMF_real_count, forestRemainderPMF_exact |
| 真实极限PMF、实际点概率和全计数空间 L1 | forestRemainderLimitMass, forestRemainderLimitPMF, forestRemainderPMF_pointwise, forestRemainder_distribution_L1 |
| 真任意事件误差、紧性和唯一最大树实际概率趋1 | forestRemainder_event_error, forestRemainder_event_limit, forestRemainder_tight, forestUniqueLargest_of_small, forestUniqueLargestProb_limit |

真实图分块与概率推前，无替代模型、无隐含额外假设。仅统计原独立编号定理。本批按负载约束只使用固定目标 strict 编译、单次真实公理审计、独立源/锚哈希验证，不重跑全工程依赖图。
