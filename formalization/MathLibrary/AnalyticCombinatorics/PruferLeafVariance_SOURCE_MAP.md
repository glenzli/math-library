# 命题11.3：真实叶数方差首项及集中

固定教材 37c3c1b29ead8fc126872ee508b73188422f7a03，`11_random_labelled_tree_degree_statistics.md` 36–43（原命题11.3）和上下文24–34（两叶概率、真实方差公式和集中）。稳定锚 h-cdc40972d6d08cf5。本编号是命题而非练习，无配对解答。

| 源义务 | 实际 Lean 证据 |
| --- | --- |
| 任意真实不同标签的两叶事件 | degreePair_relabel_exists, degreePair_probability_relabel, leafPair_probability；真图重标号、原11.1真实联合概率 |
| 实际叶指标期望、对角及非对角协方差 | actualLeafIndicator, leafIndicator_mean, leafIndicator_square, leafIndicator_cov_diag, leafIndicator_cov_off |
| 真方差精确公式及 n/4 上界 | actualLeafVariance, actualLeafVariance_formula, leafQ_le_Psq, actualLeafVariance_bound；另 n=2 的 actualLeafVariance_two |
| 真实协方差首项及方差首项 | leafPower_difference_bounds, leafPower_factor_limit, leafPower_A_limit, leafPower_B_limit, leafPair_cov_scaled_limit, actualLeafVariance_limit |
| 原文精确 log 比率及 O(n^-2) | leafLogTaylor_two, leafLog_second_difference, leafLog_ratio_identity, leafLog_ratio_error（真实上界22/n²） |
| 实际均方及概率收敛 | realUniformTreeMean_*、actualLeafFraction, leafMSE_formula, leafMSE_limit, leafDeviation_bound, leafDeviation_limit |

命题原结论与源上下文完整。使用精确几何幂差双向界并实际夹逼得到协方差首项，不依赖未证的相互独立假设或对数误差。原文对数误差也由真实 real log 泰勒界单独核验。所有均方和概率是在真正所有无根标号树等概率的有限分布上，不是替代模型或条件化。Lean 4.29.1 / Mathlib 5e932f97，源/上下文精确哈希、实际公理重放见 JSONL。
