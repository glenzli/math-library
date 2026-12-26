# 路径签名与交织恒等式

给定一串观测点，可以先沿顺序连成折线，再问这条折线记录了哪些事件的先后。整段位移只读出首尾。二重积分开始区分哪个方向先推，三重以及更高的积分还区分更长的方向序列。路径签名把这些读数放进同一个张量序列，使拼接路径、计算坐标乘积和改变行走时钟都有精确的代数规则。

本书对应 MSC2020 的 60L10（签名与数据流）。前两章处理实有限维空间中连续、有限分段 $C^1$ 的路径，使用有限维张量、单变量微积分与 Fubini 定理。二阶积分与驱动方程的关系可对照《粗糙路径与驱动方程》的[第二章](https://github.com/glenzli/math-library/blob/04c9cd62eeed6471f0c021fa20beebc530e595c6/books/msc-60-rough-paths-and-driven-equations/02_second_level_and_chen_relation.md)。

## 正文

1. [第一章　把一段路径写成张量序列](01_iterated_integrals_and_chen_identity.md)
2. [第二章　交织、换时钟与原路回走](02_shuffle_reparametrization_and_reversal.md)

[习题解答](SOLUTIONS.md)与两章各五道习题配对。

## 后续阅读路线

3. 折线数据的截断签名。明确时间戳、坐标尺度与截断等级，并逐段检验数值计算。
4. 对数签名与 Lie 括号。用截断张量代数的对数重写低阶信息，计算阶序改变留下的交换子。
5. 有界变差路径。用 Stieltjes 积分扩大构造范围，并证明所需的连续性。
6. 树状等价与签名识别。区分自带时间的路径、原路消去和一般等价类。
7. 增强路径的高阶签名。说明高阶延拓所需的正则性与低阶资料。
8. 数据流上的测试。比较是否追加时间坐标，并检验离散化与截断对结果的影响。

## 参考阅读

Chevyrev 与 Kormilitzin 的入门讲义介绍签名代数及折线数据的应用。[A Primer on the Signature Method in Machine Learning](https://arxiv.org/abs/1603.03788)

前两章直接证明直线指数、Chen 恒等式、交织和两种签名不变性。一般有界变差路径的唯一性与树状等价可参照后续阅读的出处。[Ben Hambly 与 Terry Lyons, Uniqueness for the signature of a path of bounded variation and the reduced path group](https://annals.math.princeton.edu/2010/171-1/p02)
