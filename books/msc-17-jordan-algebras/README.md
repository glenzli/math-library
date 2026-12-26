# Jordan 代数

两个对称矩阵的普通积可能不再对称。把两个乘法次序取平均以后，积重新留在对称矩阵空间中，单个矩阵的幂也仍然可以计算。本书从这种乘积出发，证明 Jordan 恒等式如何保证幂结合性，以及一个幂等元如何把整个代数的乘法分到三个 Peirce 分量。最后用实对称矩阵计算谱投影、Jordan 标架和半正定平方锥。

先修是域上的向量空间、线性映射、结合代数和矩阵乘法。《结合代数》第一章可用来复习矩阵单位与双线性乘法。第三章还用到实有限维空间中单位球面的紧性与一元求导。正文前两章的域只要求特征不为 $2$，第三章在实数域中讨论矩阵的谱与正性。

## 正文

1. [从对称乘积到 Jordan 恒等式](01_symmetrized_products_and_jordan_identity.md)
2. [幂等元与 Peirce 分解](02_idempotents_and_peirce_decomposition.md)
3. [实对称矩阵的谱、Jordan 标架与平方锥](03_symmetric_matrices_spectral_and_positive_cone.md)

[习题解答](SOLUTIONS.md)

本册对应 MSC2020 的 Jordan 代数类 17C，当前三章聚焦恒等式、单个幂等元的分解以及实对称矩阵的有限维模型。[MSC2020 分类原表，17Cxx](https://journals.imist.ma/images/mjpaa/MSC2020.pdf#page=49)

## 参考阅读

- 线性 Jordan 恒等式、特殊代数和 Peirce 分解的进一步代数理论，可读 McCrimmon 的 *A Taste of Jordan Algebras*（2004），第 132–152 页与第 235–246 页。[Springer 书目与目录](https://link.springer.com/book/10.1007/b97489)
- 一般欧几里得 Jordan 代数的谱定理、对称锥与多幂等元分解，可从 Faraut 与 Korányi 的 *Analysis on Symmetric Cones*（1994）第 III、IV 章继续阅读。[第 III 章](https://doi.org/10.1093/oso/9780198534778.003.0003) · [第 IV 章](https://doi.org/10.1093/oso/9780198534778.003.0004)
