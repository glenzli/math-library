# 练习15.5：真实带权森林的小树 Poisson 向量与余量均值

固定来源 761a630e5b7720f2ccf71a910c3e1c7e63c33f61；原81–85、配答951–962、前提14.4（θ>0固定），锚 h-1e76f06214ac3ef3。唯一独立练习完整 proved。

| 真义务 | Lean |
| --- | --- |
| 真 profile 块数、最大块删除的真实权因子 | weightedProfileBlocks, forestSizeProfile_blocks, weightedRemainderProfile_blocks, weightedProfileProduct |
| 实际带权图 PMF 真纤维权重、固定余量 profile 精确式 | weightedForestFiberWeight, weightedForestFiberPMF_real, weightedForestRemainderProfilePMF_exact |
| 真实 θu rate、全 Finsupp 归一 PMF 与点概率极限 | weightedForestRemainderRate_total, weightedForestRemainderProfileLimit_hasSum, weightedForestRemainderProfileLimitPMF, weightedForestRemainderProfilePMF_pointwise |
| 任意有限坐标真实独立 Poisson 联合质量，全状态 TV 和真实带尺度均值 | weightedForestRemainderMarginal_exact, weightedForestRemainderTV_limit, weightedForestRemainderCoordinatePMF_eq, weightedForestRemainderCoordinate_mean, weightedForestRemainderLimitMeans_total |
| 任意真标签集实际权同一、唯一大块真余量尺寸概率 | weightedPartitionLayers, weightedPartitionWeightSum_card, weightedRemainder_large_blocks, weightedRemainder_size_fiber, weightedForestRemainderPMF_exact |
| 实际平衡分割真权保存、组合注入及归一概率界 | weightedForestBalanceDataWeight_select, weightedForestBalanceDataWeight_sum, weightedForestNoLargeTreeWeight_bound, weightedForestNoLargeTreeProb_le |
| 真实系数幂界、坏事件 O(n^-3/2)、实际坏尾质量同一 | weightedForestCriticalMass_asymptotic, weightedForestPowerBounds, weightedForestRemainderRatio_bounds, weightedForestNoLargeTreeProb_power_bound, weightedForestNoLargeTreeProb_eq_bad_mass |
| 真加权 EGF 的总质量、形式导数和第一矩 | weightedForestCriticalMass_total, weightedForestCriticalSeries_derivative, weightedForestCriticalMass_pointing, weightedForestCriticalMass_firstMoment |
| 真余量逐点概率、完整有限期望、好坏区 DCT/界及均值趋 θ | weightedForestRemainderPMF_pointwise, weightedForestRemainderMean_eq_tsum, weightedForestRemainderMean_split, weightedForestRemainderBadMean_bound, weightedForestRemainderGoodMean_limit, weightedForestRemainderBadMean_limit, weightedForestRemainderMean_limit |

真实图计数和严格一般 profile 归一、原加权系数渐近及真分割合并注入精确复用。固定 θ 的真正正参数范围，没有把条件化或抽象代数权重冒充真实图概率。完整原题及配答。固定 pinned 目标 strict，真实公理、源答与锚，不重跑全工程。
