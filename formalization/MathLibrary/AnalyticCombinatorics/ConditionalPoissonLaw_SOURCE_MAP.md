# 定理13.1 部分：真有限占位的实际条件 Poisson 律

固定教材 37c3c1b29ead8fc126872ee508b73188422f7a03，原定理26–68、直接条件律上下文16行。稳定锚 h-2c455ec46b24a754。状态 partial；不计完整原定理。

| 已完成真实前置义务 | 真 Lean 证据 |
| --- | --- |
| 实际有限字、真实占位向量、总数和有限合法索引 | actualWordOccupancy, actualWordOccupancy_sum, actualWordExponent_mem, wordOccupancyFiber |
| 真实权重多项式及 multinomial 纤维基数、非法空纤维、总 n^m | actualWord_weight_polynomial, wordOccupancyFiber_card, wordOccupancyFiber_empty_of_sum_ne, wordOccupancyFiber_card_sum |
| 实际独立Poisson联合质量与真实纤维关系、事件总质量及正性 | poissonMass_fiber_relation, actualPoissonTotalMass_exact, actualPoissonTotalMass_positive |
| 真条件概率与真有限均匀字逐点相等、精确条件公式 | conditionalPoissonOccupancyMass, wordOccupancyMass_eq_conditionalPoisson, wordOccupancyMass_conditional_formula |
| 真图树占位、真实Prüfer双射、m=n−2条件律 | treeOccupancyMass_word_eq, treeOccupancyMass_eq_conditionalPoisson |

未完成原 Fourier (13.3)、Taylor(13.4)、统一支配和 DCT、协方差正定与多维 CLT 等，不得虚算。固定 Lean4.29.1/Mathlib5e932f97，严格源及公理见 JSONL。
