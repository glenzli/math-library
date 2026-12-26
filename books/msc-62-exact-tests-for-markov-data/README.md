# Markov 数据的精确检验

一段只记录 0 和 1 的轨迹，可能换过相同次数的状态，却在时间顺序上有很不一样的形状。若允许齐次 Markov 模型的转移概率未知，固定起点和四种相邻转移的次数，就能得到不依赖这些概率的参照分布。本册用有限计数说明怎样构造这个参照，再检验轨迹中对排列敏感的局部模式。

## 正文

1. [第一章　固定转移次数后，哪些路径还能出现](01_binary_markov_fibers.md)。证明条件路径等权，用交替游程计算路径数，处理终点和退化转移。
2. [第二章　怎样检验路径中的时间顺序](02_exact_order_sensitive_tests.md)。计算三元模式的条件上尾，用递推和均匀合成构造参照，并和普通打乱的结果比较。

[习题解答](SOLUTIONS.md)

## 先修与接续

第一章使用有限计数、条件概率和齐次 Markov 链的路径律。第二章再用条件检验与有限递推。可先读《随机过程》的[链的转移与多步路径](https://github.com/glenzli/math-library/blob/59972a2bc8eac2c8529e1654437aa800f1eb49d0/books/stochastic-processes/01_stochastic_processes_foundations.md)和《统计假设检验》的[从可交换性得到有限样本显著性](https://github.com/glenzli/math-library/blob/59972a2bc8eac2c8529e1654437aa800f1eb49d0/books/statistical-hypothesis-testing/04_permutation_exact_randomized_p.md)。

相邻配对计数也用来研究 Markov 型类和转移熵。这里的目标是用固定计数后的路径分布计算有限样本检验。[《数学统计力学》的 Markov 型类章节](https://github.com/glenzli/math-library/blob/59972a2bc8eac2c8529e1654437aa800f1eb49d0/books/mathematical-statistical-mechanics/17_markov_types_and_transfer_entropy_variation.md)

本册属于 MSC 62M02 的 Markov 过程假设检验。由二状态路径可继续研究多状态链的条件枚举、多条轨迹的联合检验及更高阶模型。[MSC2020 分类表](https://zbmath.org/static/msc2020.pdf#page=167) · [Besag 和 Mondal（2013），Exact Goodness-of-Fit Tests for Markov Chains](https://doi.org/10.1111/biom.12009)
