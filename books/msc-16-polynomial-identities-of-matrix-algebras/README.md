# 矩阵代数的多项式恒等式

一个非交换多项式可以在自由结合代数里非零，却在所有同阶矩阵代入时恒为零。本书证明 $n$ 阶矩阵满足 $2n$ 次标准恒等式，并用矩阵单位说明任意低于 $2n$ 次的非零多项式都能找到反例。MSC2020 入口为 16R10 和 16R20。

先修：矩阵单位、迹、行列式、Cayley–Hamilton 定理，以及结合代数和商代数的基本概念。证明只用到外代数的基与乘法符号，这些内容在第二章给出。

1. [把矩阵恒等式写成自由代数里的多项式](01_free_associative_polynomials_and_polarization.md)。说明字词、代入和 $T$-理想，并在任意特征下把低次数恒等式转成多线性的。
2. [用外代数证明 Amitsur–Levitzki 恒等式](02_exterior_algebra_and_amitsur_levitzki.md)。把矩阵装入一个奇次矩阵，再用偶次幂的迹和 Cayley–Hamilton 定理证明恒等式。
3. [用矩阵单位证明次数下界](03_matrix_unit_paths_and_minimal_degree.md)。构造只让指定词序乘积非零的代入，得到最小次数。

[习题解答](SOLUTIONS.md)

## 延伸阅读

- Amitsur 与 Levitzki 的原文研究最小恒等式，并证明矩阵的标准恒等式。[Minimal Identities for Algebras](https://doi.org/10.1090/S0002-9939-1950-0036751-9)
- Rosset 的证明用一形式矩阵、中心的偶次项与 Cayley–Hamilton 定理。本书第二章采用这条思路。[A New Proof of the Amitsur–Levitzki Identity](https://doi.org/10.1007/BF02756797)
