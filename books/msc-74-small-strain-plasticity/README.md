# 小应变塑性的数学

拉伸一个理想试件，卸至零应力后还可能留下永久应变。若下一次屈服所需的应力随历史变化，还要记录累计的塑性变形。前两章用标量应变历程展示这些状态，第三章把更新推广到三维材料点的偏应力。

## 阅读顺序

1. [卸去载荷后，为什么试件还会伸长](01_ideal_uniaxial_plasticity.md)建立一维应变分解，从增量能量导出理想弹塑性的应力修正，并计算卸载功和永久应变。
2. [反向塑性变形怎样改变下一次屈服](02_linear_isotropic_hardening.md)引入累积塑性应变和硬化储能，比较理想模型与线性各向同性硬化。
3. [多轴加载时，应力怎样返回屈服面](03_deviatoric_stress_and_radial_return.md)分离体积与畸变反应，求 von Mises 模型的理想径向返回与硬化校正。

[习题解答](SOLUTIONS.md)与正文逐题配对。前两章使用实数上的分段函数和一元微积分，第三章使用对称矩阵的迹、内积与范数。这里将小的总应变历程作为材料点输入，求应力与内部变量。结构级载荷问题和有限应变需要另建相应的运动学与平衡模型。

## 延伸阅读

《弹性与连续固体力学的数学基础》给出弹性连续体的先修。《变分不等式》第二十一、二十二章及《泛函分析》第一百六十三章讨论抽象 Play–Stop 算子与凸屈服集。

- 小应变率无关塑性及返回映射的更一般分析见 J. C. Simo 与 T. J. R. Hughes 的专著。[Computational Inelasticity](https://link.springer.com/book/10.1007/b98904)
- 各向同性硬化的 von Mises 积分算法可参照 E. A. de Souza Neto、D. Perić 与 D. R. J. Owen 的小应变塑性章节。[Finite Elements in Small-Strain Plasticity Problems](https://doi.org/10.1002/9780470694626.ch7)

本册对应 MSC2020 的小应变率无关塑性 74C05。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=184)

[CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)
