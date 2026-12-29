# 练习15.4：真实剩余森林极限尾渐近与一、二阶矩

固定来源 318630fa9f27b855dae31943dbac855cdf774d06；原75–79、配答941–949，锚 h-3348088d79d51ed9。唯一独立练习完整 proved。

| 真义务 | Lean |
| --- | --- |
| 真实极限 PMF 原子渐近 | forestRemainderLimitPMF_asymptotic |
| 真实测度事件与实际整个尾、起点索引和实数质量一致 | forestRemainderLimitTailENNReal_actual, forestRemainderLimitTailENNReal_ofReal, forestRemainderLimitTail_actual |
| 实际错误尾小 o 与严格积分幂尾渐近；原精确首项 | forestRemainderLimitTail_equiv_power, forestTail_power_error, forestTail_power_asymptotic, forestRemainderLimitTail_asymptotic |
| 实际 PMF 任意非负增量 Tonelli、精确一二阶尾和 | forestRemainderLimit_layerCake, forestRemainderLimit_first_tail_identity, forestRemainderLimit_odd_sum, forestRemainderLimit_second_tail_identity |
| 从刚证尾渐近独立判断一阶有限、二阶无穷，并等价真实测度非负积分 | forestRemainderLimitTail_summable, forestRemainderLimit_first_finite, forestRemainderLimitWeightedTail_asymptotic, forestRemainderLimitWeightedTail_not_summable, forestRemainderLimit_second_infinite, forestRemainderLimit_true_first_finite, forestRemainderLimit_true_second_infinite |

复用真归一极限 PMF、实际临界渐近及已验一般幂尾积分比较，非负尾和及矩判断独立证明。严格固定工具链单目标、真实公理、原源答与锚。未使用前一命题的均值数值替代本题尾和判断。
