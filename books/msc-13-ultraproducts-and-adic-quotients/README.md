# 截断多项式环的超积与进完备化

把各个域上的多项式截断到越来越高的阶，再用超滤合成一个环。每个截断环都是 Noether 环，超积却有严格递增的主理想链。逐阶保留系数所得的完备化，又是一个通常的形式幂级数环。MSC2020 入口为 13L05。

先修：商环、单位、主理想和形式幂级数的乘法。非主超滤的存在作为输入。需要逻辑背景时可先读《模型论》第七章〈超积：用指标集传递公式真值〉。本书需要的环运算和固定阶数的传递都直接从等价类证明。

1. [截断环的超积为何会失去 Noether 性](01_ultraproducts_of_truncated_polynomial_rings.md)。计算超积中的单位与剩余域，再用随截断长度变化的幂得到严格主理想链。
2. [逐次保留系数得到形式幂级数环](02_formal_power_series_and_adic_quotient.md)。构造系数映射，计算它的核与各有限商，最后识别进完备化。

[习题解答](SOLUTIONS.md)

## 延伸阅读

- Schoutens 的书介绍交换环超积与完备化的相互作用。[The Use of Ultraproducts in Commutative Algebra](https://doi.org/10.1007/978-3-642-13368-8)
- Schoutens 的课程说明一般超积为何不能保住 Noether 性，并给出通过除去无穷小元素得到幂级数环的背景。[Ultraproducts at the Cross-Roads of Model Theory, Algebra and Geometry](https://schoutens.github.io/PDF/UltraproductsSummerSchool2018.pdf)
