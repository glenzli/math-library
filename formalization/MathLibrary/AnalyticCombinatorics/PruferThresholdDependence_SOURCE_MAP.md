# 练习11.4：真实不同标签任意阈值负相关

固定教材 37c3c1b29ead8fc126872ee508b73188422f7a03，11_random_labelled_tree_degree_statistics.md 98–102，与 SOLUTIONS.md 775–779 严格配对。稳定锚 h-3dd845017537818c。真实图树均匀分布、真实编码词，不添加独立性假设。

| 源义务 | 实际 Lean 证据 |
| --- | --- |
| 真条件纤维与剩余均匀字的分解 | remainingPositionsEquiv, occurrenceProductEquiv, occurrenceProduct_hits, occurrenceConditional_fiber, occurrenceConditional_weight, occurrenceConditional_law |
| 原条件图概率和精确二项律 | treeDegreeCount_conditional, treeDegreeCount_conditional_exact, wordHitEvent_away_exact, awayWord_success_pattern |
| 前缀单调耦合 | wordSplitEquiv, wordSplit_hits_le, finiteUniformMean_prod_left, wordTail_mono |
| 原条件平均与反单调协方差 | occurrenceConditional_sum, finiteUniformCov_nonpos_of_anti, distinctWord_threshold_negative |
| 真图树任意阈值负相关、严格不独立实例 | treeProb_word_hits, distinctTree_threshold_negative, treeThree_threshold_single, treeThree_threshold_joint, treeThree_threshold_nonindependent |

原题及原配答结论完整；条件非空时的真实条件概率比、实际 iid 字实现、有限和等式、两个副本的协方差不等式以及 n=3 的严格反例均核验。n≥2 任意异标签、任意 a,b≥0，不改变边界。Lean4.29.1 / Mathlib5e932f97，实际公理与源/题解精确哈希见 JSONL。
