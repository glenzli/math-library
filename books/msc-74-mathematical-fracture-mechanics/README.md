# 反平面断裂力学的数学

想象一块带直裂缝的弹性材料，缝的两侧沿厚度方向相对滑动。一张平面上的标量位移图足以描述这类剪切。裂尖附近的应力会增大，所占区域却会缩小。把这两种效应放在同一计算里，就能从一个局部场读出裂纹延长时的能量变化。

本书从各向同性、均质、小应变的反平面准静态模型入手。全文按单位厚度记能量，先修包括多元微积分、常系数常微分方程、线性代数和 $L^2$ 中的基本收敛。第三章用到闭子空间的完备性，所需的最小化论证在章内给出。第四章另外建立标量柔度模型，以比较不同的外边界控制。

## 正文

1. [切开一条缝之后，位移在尖端怎样变化](01_antiplane_crack_tip_fields.md)
2. [沿不同的线量，为什么得到同一能量通量](02_path_independent_crack_integral.md)
3. [裂纹向前移一点，重新平衡后少了多少能量](03_shape_variation_and_energy_release.md)
4. [能量相等时，裂纹会不会接着走](04_griffith_criterion_and_load_control.md)

[习题解答](SOLUTIONS.md)

## 延伸阅读

本册是 MSC2020 74R 中脆性断裂的反平面入门，使用分类代码 74R10。Math Library 的弹性力学卷可供回顾小应变与线性剪切。下列历史论文可用来对照本册的能量判据和路径积分。本册的证明从各章明确的模型假设出发。

- A. A. Griffith，《The Phenomena of Rupture and Flow in Solids》，*Philosophical Transactions of the Royal Society A* **221** (1921)，163–198。[期刊记录](https://doi.org/10.1098/rsta.1921.0006)
- J. R. Rice，《A Path Independent Integral and the Approximate Analysis of Strain Concentration by Notches and Cracks》，*Journal of Applied Mechanics* **35** (1968)，379–386。[期刊记录](https://doi.org/10.1115/1.3601206)
