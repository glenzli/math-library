# 粗糙路径与驱动方程

同一条驱动轨迹可以由不同的光滑路径逼近。对多方向的方程，逼近路径绕过的面积可能留在解中，即使那些小环在坐标图上已经消失。本书先构造只用一阶增量的 Young 积分，再找出二阶数据应满足的拼接规则。二阶增量、受控路径和粗糙微分方程由同一个问题串起来，即怎样把短区间上的计算稳定地累积到整个时间段。

本书对应 MSC2020 的 60L20（粗糙路径）。前两章使用实分析中的一致收敛、Riemann 积分与有限维线性代数。读到随机提升时再用布朗运动和 Itô 积分。《随机微积分》计算了随机离散化遗漏的面积，也给出一个改变布朗插值会改变解的例子。本书第二章用确定性的二阶 Hölder 估计说明这种现象在增强路径空间中对应什么。可对照《随机微积分》的[第三十一章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/stochastic-calculus/31_scalar_milstein_and_missing_levy_area.md)与[第四十三章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/stochastic-calculus/43_planar_loops_and_iterated_area_corrections.md)。

## 正文

1. [第一章　把短段积分缝成一条路径](01_variation_and_young_integration.md)
2. [第二章　闭环归零以后留下的二阶增量](02_second_level_and_chen_relation.md)

[习题解答](SOLUTIONS.md)与两章正文逐题往返。

## 后续阅读路线

3. 受控路径。将被积路径的增量拆成由驱动给出的一阶项和高阶余项，计算光滑函数复合后的导数项。
4. 粗糙积分。用 Chen 关系消掉补偿和式的二阶缺陷，证明积分与受控结构的估计。
5. 粗糙微分方程。用受控路径上的不动点构造解，确定局部估计、拼接和连续依赖所需的向量场正则性。
6. 光滑逼近与面积漂移。比较增强路径的极限，并在解的增量中识别 Lie 括号。
7. 随机提升。从布朗运动的二重积分构造增强路径，比较 Itô 和 Stratonovich 约定。
8. 更高阶的增量与签名。把 Chen 乘法延伸到更高阶，在二阶估计不能缝合时查看需要保留的项。

## 参考阅读

- Young 的原论文讨论 Stieltjes 积分存在性的更一般变差条件。[L. C. Young, Acta Mathematica 67（1936），251–282](https://doi.org/10.1007/BF02401743)
- Friz 与 Hairer 的专著涵盖二阶粗糙路径、缝合和受控积分。本书前两章直接证明所用结论。[Peter K. Friz 与 Martin Hairer, A Course on Rough Paths，第 2 版，2020，第 2、4 章](https://link.springer.com/book/10.1007/978-3-030-41556-3)
