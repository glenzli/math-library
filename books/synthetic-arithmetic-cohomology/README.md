# 综合算术交理论与上同调

两个图在曲面上的交点可以从一条曲线上的联合评价映射恢复。把图的交数读成评价的余核长度，就有可能不先构造一张真正的算术曲面，而在算术轴上直接构造有关截面、限制及交的资料。对极点界取尺度极限，整数格点的对数计数变成实值宽度；双轴间的接缝进一步携带从 Artin 零点取样所得的谱能量。在这套新的语言中，不同类型的算术与解析数据由共用的截面、过滤和行列式关联起来。

本书以 2026 年 12 月 19 日和 25 日版 OpenAI 原稿为出发点，独立编写中文教材，共 22 章、88 个有完整解答的练习。它将 synthetic arithmetic intersection theory 与 synthetic arithmetic cohomology 作为连续的理论谱系，而非互不相干的两个名称；中文也可称合成算术交理论、合成算术上同调。第一部分从经典交数、Frobenius 图及 Laplace 变换进入；第二部分建立实值长度、pole、seam、谱能量、正插值、Čech 和 Riemann–Roch 公式；第三部分研究系数的有限标号、同调的局部化、Selmer 条件和整数体积；第四部分解释高度、周期与首项系数之间的比较。

**阅读起点。** 本科线性代数、复分析、基础抽象代数。进入第 2、10 章时需了解曲线、除子与交数，第三部分需熟悉有限群表示和同调代数，第四部分需了解椭圆曲线/阿贝尔簇与 $L$ 函数。可以先读本库的 [算术张量几何](https://github.com/glenzli/math-library/blob/main/books/arithmetic-tensor-geometry/README.md)、[代数交叉理论](https://github.com/glenzli/math-library/blob/main/books/algebraic-intersection-theory/README.md)、[同调代数](https://github.com/glenzli/math-library/blob/main/books/homological-algebra/README.md) 和 [Langlands 纲领入门](https://github.com/glenzli/math-library/blob/main/books/langlands-program/README.md)。本书自身仍尽量从可计算实例引出新对象。

**版本与证明责任。** 第一版为来源定向的独立讲义：书内命题给出实际证明，原稿主定理以及大规模同时截面、核型行列式和完整全局高度构造作为带精确出处的外部研究结果阅读，不将证明路线或例子宣称为全套证明。尚未对全部原稿独立数学审阅或重放 Lean 内核；最新原稿自述的定理与 Lean Comparator 范围见 [原始资料与证明范围](SOURCES.md)。

## 目录

### 第一部分　综合算术交理论

1. [从交点到评价映射](01_projection_and_intersection.md)
2. [Frobenius 图与局部权重](02_frobenius_graphs.md)
3. [从加权素数和到临界线](03_smoothed_trace_laplace.md)

### 第二部分　算术截面、接缝与 Riemann–Roch

4. [算术轴上的格点计数与宽度](04_arithmetic_axes.md)
5. [实值长度范畴、过滤与截面格](05_length_categories.md)
6. [两轴接缝、联合评价与核](06_seams_joint_kernels.md)
7. [Artin 零点的谱能量](07_spectral_energy.md)
8. [正插值与有符号接缝的延拓](08_positive_interpolation.md)
9. [有限 Čech 复形与长度 Euler 特征](09_cech_and_euler.md)
10. [二轴 Riemann–Roch 与宽度分区](10_two_axis_riemann_roch.md)
11. [多轴的森林行列式与未知环修正](11_forest_determinants.md)
12. [从零点读数回到谱，以及联合秩](12_zero_recovery.md)

### 第三部分　系数比较、Selmer 复形与局部体积

13. [损失、容量与零代价覆盖](13_loss_capacity_topology.md)
14. [有限系数不能靠有理截面直接张量](14_finite_coefficients.md)
15. [Galois 上同调的局部化图与两轴比较](15_galois_localization_fiber.md)
16. [Kummer 条件、Selmer 群与有限秩证书](16_kummer_selmer_certificates.md)
17. [积分系数、行列式与局部缺陷](17_integral_recovery_and_determinants.md)

### 第四部分　周期、L 函数与 BSD

18. [周期、高度与调节子的共同行列式](18_period_height_regulator.md)
19. [局部 Euler 因子与截面势](19_local_euler_and_section_potentials.md)
20. [相对比较、绝对校准与解析阶](20_relative_and_absolute_volumes.md)
21. [Birch–Swinnerton–Dyer 的秩、绝对值与符号](21_strong_bsd.md)
22. [Artin 扭曲、分量秩与尚未解决的相位](22_artin_twists.md)

[习题解答](SOLUTIONS.md) · [原始资料与证明范围](SOURCES.md)
