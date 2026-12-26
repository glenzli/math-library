# 完全收敛与样本均值

样本均值沿一份越来越长的数据逐路径收敛，只需一个绝对一阶矩。若要求固定误差线之外的读数有有限的预期总次数，独立同分布的模型恰好需要二阶矩。这一区别还决定了为每个样本量独立重抽一整行时，读数会不会几乎必然收敛。

本书对应 MSC2020 的 60F15。预备知识是独立性、单调收敛、Markov 不等式及基本矩计算。事件尾部和强律可参阅《概率论与数理统计》的固定版本。[第 45 章　Borel–Cantelli 引理](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/45_borel_cantelli_and_second_moment_recurrence.md)、[第 46 章　可积独立同分布强律](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/46_integrable_iid_strong_law_by_truncation_and_maximal_control.md)

## 正文

1. [第一章　给所有样本量的偏差概率求和](01_complete_convergence_and_sufficiency.md)
2. [第二章　从偏差次数反推二阶矩](02_second_moment_necessity_and_row_couplings.md)

[习题解答](SOLUTIONS.md)与两章各五道习题配对。

## 后续阅读路线

3. 从末端误差到部分和的最大误差。沿时间区块控制一次尚未结束的采样。
4. 加权偏差级数与不同归一化。比较尾部的矩条件、样本量的幂与误差阈值的幂。
5. 超过阈值的幅度。把事件概率的求和改成截断损失的期望求和。
6. 随行号变化的观测分布。区分整行同分布、行内非同分布与各行共享读数。
7. 相关读数和可替换的独立性估计。检验哪些混合矩足够控制中心化和，哪些相关结构允许大批误差同时发生。

完全收敛及独立同分布样本均值的充分性见 Hsu 与 Robbins 的原文。必要性由 Erdős 证明。两章给出截断四阶矩与独立拷贝的完整证明，并单独指出调用可积强律的位置。[Hsu 与 Robbins（1947）](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078977/)、[Erdős（1949）](https://www.jstor.org/stable/2236860)
