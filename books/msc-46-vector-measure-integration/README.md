# 向量测度的半变差与积分

若每个可测集合都返回一个 Banach 空间中的向量，积分有界实函数并不需要把所有集合块的范数加起来。给每个方向单独取标量变差，再比较这些方向，得到的是另一种控制量：半变差。它还能说明为什么一个集合序列缩到空集后，其中任何子集对积分的贡献都会一起消失。

第二章把同一个积分问题搬到可数原子上。在 $\ell^2$ 中，逐方向可积已经足以形成向量；在 $c_0$ 中，可以有每个方向都收敛、却没有一个向量同时表示这些结果的例子。这里积分的是**实值函数，测度取向量值**；不是以标量测度为底的 Bochner 积分，因此不重复 [《测度与积分》第 21、22 章的密度路线](https://github.com/glenzli/math-library/blob/e06d7b8d7e287899952de262fd7ab05d106c28db/books/measure-and-integration/README.md)。

需要标量有符号测度的总变差、Banach 空间及其对偶、一致有界原理和基本数项级数。关联分类是 [MSC2020 的 46G10](https://msc2020.org/MSC_2020.pdf#page=121)。

1. [没有有限总变差，为什么仍能积有界函数](01_semivariation_and_bounded_integration.md)
2. [每个方向都能积分，为什么未必有一个积出来的向量](02_unbounded_atomic_integrals.md)

[习题解答](SOLUTIONS.md)
