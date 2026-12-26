# Ising 模型的精确重整化

在 Ising 模型里，求和消去一部分自旋后，原先隔着中间点的两个自旋可以用一条新的作用键描述。一维链的无外场模型允许精确计算这条键。改用由串联和并联组成的菱形层级格，几乎同样的一步计算就产生了一个排斥的正不动点。

本册先建立保留自旋边际权重的精确消元，再分析层级格的迭代和端点相关，最后从不动点附近的迭代次数推出可检验的长度尺度指数。先修为有限概率、初等微积分和简单的图论。

1. [怎样把两条 Ising 键合成一条](01_ising_chain_decimation.md)
2. [菱形层级格为何出现临界不动点](02_diamond_hierarchy_and_fixed_point.md)
3. [离开临界区需要多少次粗粒化](03_exit_scale_and_critical_exponent.md)

[习题解答](SOLUTIONS.md)

## 延伸阅读

本册给出 MSC2020 82B28 中的精确平衡重整化例子。 [MSC2020 分类表，第 201 页](https://msc2020.org/MSC_2020.pdf#page=201)

Berker 与 Östlund 的论文给出了层级几何与有限系统重整化的早期背景。 [Renormalisation-Group Calculations of Finite Systems](https://doi.org/10.1088/0022-3719/12/22/035)
