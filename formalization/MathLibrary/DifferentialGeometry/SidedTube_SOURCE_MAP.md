# Exercise 34.5 — signed difference of the true sides of a sphere tube

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter 34 lines 72–76, paired answer 1911–1915, context 19–30 and 34–44. Actual shape determinant, real interval and surface integration from the stated density, actual spherical shape matrix and geometric side shell Lebesgue measures.

完整原题和配答：原题明确使用前文已给出的法向体积因子(34.2)，对任意真实二维形算子矩阵的det(I−tS)用实际行列式、迹严格展开1−t·tr S+t²·det S；真实三次原函数、普通导数和区间基本定理给出正、负侧精确积分。对任意有限表面积测度和真实可积主曲率迹、行列式场，逐点区间积分函数都可积，Bochner线性将两侧体积积分差精确化为−ε²∫Σtr S dA；未假设目标结论，也不冒称一般管状邻域公式已经证明。真实欧氏球面外单位法向的Fréchet导数在从真实正交补构造的单位正交切标架中，按源号约定S=−Dν严格读出−I/R，实际迹−2/R、行列式1/R²，以之前验收的真实球面测度及4πR²面积直接积分，得到8πRε²。另一方面定义实际真管中外部dist>R与内部dist<R的几何点集合，分别等于开外球减闭内球；真实体积测度差与准确三维Lebesgue球体积定理给出源配答中的立方差。严格证明实际外内壳体积差与曲率积分预测相同且为8πRε²>0。

Exact source SHA256: cbb9deb1774b442e6c2955416e504bc14d49ca489ad6726ab25f1c46d310449b

Exact paired answer SHA256: 8c446f57cf78c3e192fdab561cea13d7b90ae1b52e53937dfe3e162c21014a25
