# 第22章　Artin 扭曲、分量秩与尚未解决的相位

若阿贝尔簇在扩域后获得更多有理点，Mordell–Weil 群作为 Galois 表示分解成若干分量。普通 BSD 只给总秩；即使知道所有首项的乘积，也不一定知道每个分量的消失次数或复相位。

即使普通扩域函数的中心阶已经确定，也可能是数个角色分量贡献的总和。不同分量的复首项相乘还可能丢掉全部相位信息。因此等变研究必须跟踪表示的实际分量，而不能以总维数或绝对值乘积代替各自的结论。

## 22.1 总秩不能恢复每个不可约分量

令 $F/K$ 为有限 Galois 扩张，$G=\operatorname{Gal}(F/K)$。按 Maschke 定理，把有限维复表示 $A(F)\otimes_{\mathbb Z}\mathbb C$ 分解为 $\oplus_{\tau\in\widehat G}V_\tau^{\oplus m_\tau}$。总秩为 $\sum_\tau m_\tau\dim\tau$。对应 Artin 因子分解（标准 Artin 表示诱导输入）写
$L(A/F,s)=\prod_\tau L(A/K,\tau,s)^{\dim\tau}$。
若各因子在中心亚纯且阶为 $n_\tau$，乘积的阶只给
$\sum_\tau n_\tau\dim\tau$，这一个等式通常不足以逐个确定 $n_\tau$。

例 $G$ 为五阶循环群。去掉平凡表示的剩余秩四，若四个非平凡特征标按复共轭结对，则阶向量仍可能为 $(0,2,2,0)$、$(1,1,1,1)$ 或 $(2,0,0,2)$。三种总阶均四。

## 22.2 角色级比较

**外部输入（原稿 VIII Theorem Artin twists，标签 th:artin）。** 对任意有限维复表示 $\tau$，在原稿的有限 Euler 因子规范下声称
$$
\operatorname{ord}_{s=1}L(A/K,\tau,s)=
\dim_\mathbb C\operatorname{Hom}_G(\tau,A(F)\otimes\mathbb C).
$$
原稿还允许在 $\operatorname{End}^0_K(A)\otimes\mathbb C$ 中选幂等元 $e$，以对应分量代替右端；像的同源与扭曲局部因子必须跟踪相同分量。它声称复行列式给出先导系数绝对值，并对部分角色给出相位计算，但一般相位的算术公式及整的等变 Tamagawa 数猜想明确未解决。

对置换表示 $\mathbb C[G/D]$，Frobenius reciprocity 给右端维数等于 $D$ 不变子空间维数；其 $L$ 因子是中间域 $F^D$ 上未扭曲的函数。若一个有理值虚角色由置换角色有理线性组合给出，原稿以 Artin induction 和每个中间域的 BSD 量计算首项；有理指数使用正实数的实对数定义。

以二次 $F/K$、非平凡角色 $\chi$ 为例，虚角色 $\chi-1$ 的函数等于 $L(A/F,s)/L(A/K,s)^2$。若秩为 $5,3$，其中心 Laurent 阶为 $5-2\cdot3=-1$，是极点而非零。若对应首项为 $20,2$，比值的先导系数为 $5$。这里先导系数可能属于 Laurent 级数，切不可把虚表示的负阶当作普通表示的负维数。

## 22.3 证明工程的范围

原稿 VIII 还声称指定有限 $p$ 群的 Sha 主部可实现、部分扭曲非零性与 Kato 方式的长度公式。公开 Lean 指南（family 387）明确区分扭曲秩的 Comparator 陈述与完整的扭曲先导系数；其 Kato 比较到原始 zeta 类还使用 Lean 之外的结果。这里保留这一限制。本书所做的完整有限模型推导不能替代原论文全部推导，也不能凭存在 Lean 入口就宣称整套理论已在本书形式化。

## 练习

<div data-mb-exercise="sac-22-01">

**练习 22.1。** 设 $G$ 有一个一维及一个二位不可约表示，其重数分别 $3,2$（其他重数零），求总维数。

</div>

<div data-mb-exercise="sac-22-02">

**练习 22.2。** 若 $r_F=4,r_K=1$，二次扩张的非平凡角色秩按扭曲公式为何？

</div>

<div data-mb-exercise="sac-22-03">

**练习 22.3。** 知道两个复数的积模为六，能否恢复各自相位？举例。

</div>

<div data-mb-exercise="sac-22-04">

**练习 22.4。** 若某虚表示的 Laurent 阶为负二，如何解释？

</div>
