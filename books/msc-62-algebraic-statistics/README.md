# 代数统计

列联表的行列边际是一个线性映射的输出。保留边际后，相容的整数表组成一个纤维。代数统计用这个纤维描述条件分布，再研究哪些保持边际的动作可以用于抽样。本册从独立模型和两行表出发，所属分类为 MSC2020 62R01。[MSC2020 分类，第 168 页](https://msc2020.org/MSC_2020.pdf#page=168)

## 先修

第一章用到条件概率、独立抽样和组合计数，可与两行两列的固定边际精确检验并读。第二章用到有限马尔可夫链的转移矩阵。正文证明该章所需的细致平衡、连通性和固定纤维收敛界。
[列联表的独立性检验](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/16_contingency_table_independence.md) · [平稳分布与细致平衡](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/stochastic-processes/04_stationary_reversal_detailed_balance.md)

## 已写正文

1. [固定行列总数以后，还有哪些表](01_contingency_fibers_and_exact_conditioning.md)。证明行列边际的充分性与纤维的阶乘权重，计算精确条件尾概率以及存在结构零时的修正。
2. [在同一个边际纤维里交换](02_two_row_moves_and_reversible_sampling.md)。证明两行纤维的最短交换路径，构造以条件律为目标的可逆链，再用三个状态算出有限步概率与精确尾概率之间的差。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　更多行与受限支持 | 在一般两向表中寻找能逐步修补差异的动作，再用行列二分图的偶圈处理结构零。 |
| 04　充分统计量的整数映射 | 从独立模型推广到有限对数线性模型，证明更一般的条件纤维与加权分布公式，并比较不同边际约束。 |
| 05　从动作到二项式 | 把整数动作编码为单项式之差，建立纤维连通与相应二项式理想之间的关系，再解释生成动作集的计算条件。 |
| 06　条件检验的计算误差 | 在可枚举实例上比较精确计数、直接置换和局部链，分别量化启动偏差与链上平均量的波动。 |

Markov 基与一般离散指数族的条件抽样可进一步读 Diaconis 和 Sturmfels 的原始论文。当前两章对所用的两行连通性和条件抽样定理均给出书内证明。[Diaconis 与 Sturmfels，1998，Annals of Statistics 26(1)，363–397](https://doi.org/10.1214/aos/1030563990)
