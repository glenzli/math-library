# 随机环境中的随机游走

在一条无限的直线上，每个格点各有一个向右转的概率。格点的概率随机选定后保持不变，游走者每次经过同一位置都会面对同一枚硬币。本册先固定一份介质，算出有限区间的首达概率，再用两侧介质的对数和判断游走会不断返回，还是最终走向某一侧的无穷远。

## 正文

1. [第一章　沿着一段介质，先碰到哪一端](01_quenched_scale_and_hitting.md)。区分固定介质下的路径律与对介质平均后的路径律，建立边权、尺度和有限区间首达公式。
2. [第二章　两侧介质怎样决定常返方向](02_iid_recurrence_and_transience.md)。先用两侧尺度判定固定介质中的访问行为，再证明有界独立同分布介质的三种对数均值分类。

[习题解答](SOLUTIONS.md)

## 先修与接续

第一章使用条件概率、离散时间马尔可夫链和有限首达方程。第二章再用基本期望、方差估计、单调及有界收敛。所用的有界增量强大数定律和停时计算均在正文展开。相邻教材有《随机过程》的[吸收链与首次到达时间](https://github.com/glenzli/math-library/blob/04c9cd62eeed6471f0c021fa20beebc530e595c6/books/stochastic-processes/02_absorption_and_hitting_times.md)和《概率论与数理统计》的[可积独立同分布变量的强大数定律](https://github.com/glenzli/math-library/blob/04c9cd62eeed6471f0c021fa20beebc530e595c6/books/probability-and-statistics/46_integrable_iid_strong_law_by_truncation_and_maximal_control.md)。

《分枝过程》里，随机介质按代更新，一代的分枝个体共用该代环境。两种模型都能把沿途的乘积变成对数和，可接着比较它们各自的临界论证。[共享随机环境中的灭绝与对数阈值](https://github.com/glenzli/math-library/blob/04c9cd62eeed6471f0c021fa20beebc530e595c6/books/branching-processes/09_branching_in_random_environments.md)

本册为 MSC 60K37 随机环境中的过程提供一维近邻模型的入口。后续可由首达时间进入陷阱和驻留时间，再研究相关介质及随机介质中的反常尺度。[MSC2020 分类表](https://zbmath.org/static/msc2020.pdf#page=163) · [Solomon（1975），Random Walks in a Random Environment](https://doi.org/10.1214/aop/1176996444)
