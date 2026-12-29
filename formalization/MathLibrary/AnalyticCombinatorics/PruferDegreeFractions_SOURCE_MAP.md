# 练习11.2、11.3：真实四点树叶数分布与二度、三度以上比例

固定原教材 37c3c1b29ead8fc126872ee508b73188422f7a03，11_random_labelled_tree_degree_statistics.md 86–90、92–96，SOLUTIONS.md 763–767、769–773。稳定习题锚 h-dc0962d15c45065e、h-128c831275d1e2bd；编号与配答 exact，完整证据和公理回放见 JSONL。

| 源义务 | 实际 Lean 证据 |
| --- | --- |
| 长度二字实际图叶集合 | fourWord_leaf_iff, fourWord_leaf_count；真实 Prüfer 双射保图度减一 |
| 等/异字母纤维真实计数 | fourWords_count, fourEqualWordsEquiv, fourEqualWords_count, fourUnequalWords_count, fourLeaves_three_count, fourLeaves_two_count |
| 真叶数完整分布及均值、方差 | fourLeaves_distribution, fourLeafBernoulli_mean, fourLeafBernoulli_count, fourLeaves_mean_variance |
| 实际一、二标签度2概率及真实极限 | degreeTwo_probability, degreeTwoPair_probability, degreeTwoQ_joint, degreeTwoP_limit, degreeTwoQ_limit |
| 实际指标和及协方差 | degreeTwoCount_indicator_sum, degreeTwoIndicator_mean, degreeTwoIndicator_cov, degreeTwoCount_mean, degreeTwoCountVariance_formula |
| 真实比例、期望方差及均方收敛 | degreeTwoFraction_mean, degreeTwoFractionVariance_formula, degreeTwoFraction_mean_limit, degreeTwoFractionVariance_limit, degreeTwoMSE_formula, degreeTwoMSE_limit |
| 真度≥3比例及均方极限 | degreeFraction_partition, degreeAtLeastThreeMSE_bound, degreeAtLeastThreeMSE_limit |

两题完全按原题与配答证明，无额外不实独立性、无替代树模型。Lean4.29.1 / Mathlib5e932f97。
