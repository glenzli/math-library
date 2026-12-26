# 固定置信的序贯选优

每轮抽取还没有淘汰的候选，直到剩下一组。要控制返回错误的概率，可以为每一组、每个样本前缀分配可和的错误额度。本册证明这一规则何时保留真实最优组、何时会停止，以及真实差距怎样决定测量次数。

本册对应 MSC2020 的 62L05。预备知识是独立性、指数 Markov 不等式及基本的条件概率。固定样本选优与随时有效的置信区间分别见相邻教材。[《排序与选择》第 2 章](https://github.com/glenzli/math-library/blob/27f27b7c100458d8ac91333759b1b2e293838225/books/msc-62-ranking-and-selection/02_indifference_zone_and_sample_size.md)、[《统计假设检验》第 14 章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/statistical-hypothesis-testing/14_anytime_evidence_and_confidence_sequences.md)

1. [第一章　边测边淘汰，什么时候可以停](01_summable_budgets_and_safe_elimination.md)

[习题解答](SOLUTIONS.md)与本章五道习题配对。

第 2 节中的置信区间淘汰方法可参阅 Even-Dar、Mannor 与 Mansour 对逐次淘汰的研究。本册自证同步读数方案在独立、次高斯模型下的明确置信与读数上界。[Even-Dar、Mannor 与 Mansour（2006）](https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf)
