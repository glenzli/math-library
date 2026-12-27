# 非阿基米德闭圆盘与闭环域

若幂级数要在整个闭单位圆盘上取值，边界就决定了系数必须满足怎样的收敛条件。把多项式按 Gauss 范数补全，会得到能在圆盘上求值的受限幂级数。把求值放宽为有界乘法半范数，还会得到 Gauss 点，它直接读出整列系数中的最大范数。

闭环域的内边界允许出现负幂，同时限制了负幂系数的衰减速度。第二章通过关系 $TU=a$ 对两变量 Tate 代数取 Banach 商，在商中给出唯一的 Laurent 展开，并用两端的 Gauss 范数计算商范数。这两个局部模型是本书对应 MSC 2020 32P 的入口。

先修是超度量绝对值、完备赋值域、级数收敛和赋范空间。《非阿基米德 Banach 空间与算子》第一章介绍超度量收敛与零收敛序列空间；本书给出所用完备性和乘法的具体证明。

## 正文

1. [从受限幂级数到闭圆盘](01_tate_algebra_and_the_closed_disc.md)
2. [用受限 Laurent 级数表示闭环域](02_closed_annuli_and_laurent_series.md)

[习题解答](SOLUTIONS.md)

## 参考读物

谱的定义见 Michael Temkin 的讲义第 2.2.2 节。闭圆盘与 Laurent 域的关系见该讲义例 3.2.2.2，第 2 项。本书只用具体级数证明这两个模型中的结论。[Introduction to Berkovich analytic spaces，arXiv:1010.2235v2](https://arxiv.org/abs/1010.2235v2)
