# 第一百四十八章　CR 超曲面、Levi 形式与接触分布

在拟凸域的边界理论中，Levi 形式最初表现为定义函数的复 Hessian 在复切向量上的限制。从边界本身出发，同一个量又可以理解为复切向量场的 Lie 括号越出复切分布的程度。这个视角使我们能够讨论不依赖具体边界定义函数的 CR 几何，并解释严格拟凸边界为何具有接触结构。

## 148.1　实超曲面的复切分布

设 $M=\{r=0\}$ 为 $\mathbb C^n$（$n\ge2$）中的光滑实超曲面，其中 $r$ 实值、$dr\ne0$ 于 $M$。令 $J$ 为环境标准复结构。实切空间 $T_pM=\ker dr_p$ 的最大 $J$ 不变子空间为
$$
                         H_pM=T_pM\cap J(T_pM).
$$
它也等于 $\{v:dr(v)=dr(Jv)=0\}$。因为 $dr$、$dr\circ J$ 在实切空间上线性无关：若 $dr\circ J=c\,dr$ 对实常数 $c$ 成立，则再复合 $J$ 得 $-dr=c^2dr$，矛盾。因此 $H_p$ 实维 $2n-2$，比 $T_pM$ 少一个实方向。

复化的 $H$ 分解为 $T^{1,0}M\oplus T^{0,1}M$，
$$
           T^{1,0}_pM=\left\{\sum_{j=1}^n a_j\partial_{z_j}:
                                                \sum_j r_{z_j}a_j=0\right\},
                  \qquad T^{0,1}M=\overline{T^{1,0}M}.
\tag{148.1}
$$
这些子丛分别描述沿环境复切的两种型别。$T^{1,0}M$ 的局部截面在 Lie 括号下闭合：将它们光滑延拓为环境 $(1,0)$ 场，括号仍为 $(1,0)$ 型；在 $M$ 上切向场对沿 $M$ 恒为零的函数的微分为零，故 $[L,K]r=L(Kr)-K(Lr)=0$。这里可任选光滑切向延拓，括号在 $M$ 上与切向场固有括号一致。共轭分布亦如此。这类满足形式可积性的复切子丛连同其实底空间称为 CR 结构。在实超曲面上，复切分布的复维为 $n-1$，不能像真正复流形那样覆盖全部实切空间。

## 148.2　Levi 形式的内在括号表达

在 $M$ 上考虑实一形式
$$
            \theta=\left.\frac i2(\bar\partial r-\partial r)\right|_M .
\tag{148.2}
$$
在实向量上，$\theta(v)=-\tfrac12 dr(Jv)$（例如 $r=x$ 时 $\theta=dy/2$）。因此 $\ker\theta=H$；$\theta$ 作为 $M$ 的一形式处处非零，否则 $dr\circ J$ 会在 $\ker dr$ 上为零、从而与 $dr$ 成比例。外微分给
$$
                        d\theta=i\,\partial\bar\partial r\big|_M .
\tag{148.3}
$$
对 $L,K\in T^{1,0}M$，本章的 Levi sesquilinear 形式定义为
$$
          \mathcal L_\theta(L,\bar K)=-i\,d\theta(L,\bar K)
                                 =\sum_{j,k}r_{z_j\bar z_k}L^j\overline{K^k}.
\tag{148.4}
$$
这正是前面边界几何采用的 Levi 形式。由外微分公式，
$$
                    d\theta(L,\bar K)
                       =L(\theta(\bar K))-\bar K(\theta(L))
                                          -\theta([L,\bar K])
                       =-\theta([L,\bar K]).
$$
故 $\mathcal L_\theta=i\theta([L,\bar K])$；也就是混合型别括号在商丛 $TM/H$ 方向上的分量，经 $\theta$ 识别后得到这个 Hermitian 型。相比之下，同型别括号仍在相应复切子丛，其 Levi 测试为零。可见 Levi 形式只需 CR 分布和选定的横切一形式就能定义，无须重建环境 Hessian。

## 148.3　定义函数改变时的相容性与接触条件

另一局部定义函数 $r'=a r$，其中 $a$ 光滑、在边界非零。此表示由局部取 $r$ 为横坐标并对 $r'$ 沿横坐标积分求得。若两个函数均以负值定义同一侧，则 $a>0$ 于 $M$。因为在 $M$ 上 $r=0$，由 (148.2) 得 $\theta'=a\theta$，因此
$$
                 d\theta'=da\wedge\theta+a\,d\theta,\qquad
                 \mathcal L_{\theta'}=a\mathcal L_\theta .
\tag{148.5}
$$
第二式利用在复切方向上 $\theta$ 消失。这证明 Levi 的秩与惯性指标（指定侧的情况下）不依赖具体定义函数；若改为反侧定义，则正负互换。因此严格拟凸的条件（按 $r<0$ 取定义侧）为 $\mathcal L_\theta$ 在复切空间上严格正，并非环境各实方向的 Hessian 都严格正。

一形式 $\theta$ 在实 $(2n-1)$ 维流形上称为接触形式，若
$$
                               \theta\wedge(d\theta)^{n-1}\ne0
\tag{148.6}
$$
处处成立。因 $\theta$ 是 $TM/H$ 上的非零形式，这等价于 $d\theta$ 在实 $H$ 上为非退化交错形式。在 $H_{\mathbb C}$ 上，$d\theta$ 只有混合型别，$(1,0)$ 与 $(0,1)$ 的配对矩阵由 (148.4) 给出 $i\mathcal L_\theta$。所以该交错形式在实 $H$ 上非退化当且仅当 Levi 形式非退化：矩阵在两个同型别对角块为零，两个反向块互为负转置，其核消失正好等价于混合配对矩阵可逆。因此 Levi 非退化的实超曲面有接触分布，严格拟凸是其中一个特别的正性情形。

当 $\theta$ 为接触形式，存在唯一实 Reeb 场 $T$ 满足 $\theta(T)=1,d\theta(T,\cdot)=0$：先任选满足 $\theta(T_0)=1$ 的横向场，在 $H$ 上利用 $d\theta|_H$ 非退化，唯一求 $V\in H$ 使 $d\theta(T_0+V,\cdot)|_H=0$；再由交错性可得对 $T_0+V$ 方向也为零。所以 $T=T_0+V$ 满足条件。Reeb 场通常依赖横切一形式，而接触分布 $H$ 则不依赖其非零缩放。

## 148.4　两个相反的例子

单位球边界 $S^{2n-1}$ 上取 $r(z)=\|z\|^2-1$。则
$$
              T^{1,0}_zM=\{L:\sum_j\bar z_j L^j=0\},\qquad
                   \mathcal L_\theta(L,\bar L)=\sum_j|L^j|^2.
$$
故球面 Levi 严格正，并由 (148.6) 有接触结构。具体地 $\theta=(i/2)\sum_j(z_j d\bar z_j-\bar z_j dz_j)$。在球面上取实场 $T(z)=iz$（用实向量与其复坐标位移识别），$\theta(T)=1$；$d\theta(T,V)=i\sum_j(iz_j\overline{V^j}+i\bar z_j V^j)=-2\operatorname{Re}\sum_j\bar z_j V^j=0$ 对切向 $V$ 成立。因此 $T$ 为 Reeb 场，其流为 $z\mapsto e^{it}z$。

另一例是平坦实超平面 $M=\{\operatorname{Im} z_n=0\}$，取 $r=-\operatorname{Im}z_n$。因为 $r$ 为实线性函数，所有复 Hessian 系数为零，故 Levi 全零，$\theta$ 闭，不满足接触条件（$n\ge2$）。在此情形 $H$ 可积为复超平面叶片 $z_n=\text{实常数}$，混合型别括号也不产生缺失的横向方向。这和球面的严格拟凸情形形成鲜明对照。

## 习题

<div data-mb-exercise="ch148-ex01">

**练习 148.1。** 若 $M=\{r=0\}$ 为光滑实超曲面，证明实共向量 $dr$ 与 $dr\circ J$ 线性无关，并核对 $H_p$ 的实维与其 $(1,0)$ 部分的复维。

</div>

<div data-mb-exercise="ch148-ex02">

**练习 148.2。** 在 $M$ 邻域另取 $r'=e^\phi r$，$\phi$ 为实光滑函数。求 $\theta'$、$d\theta'$，说明 Levi 正性不变而 Reeb 场不一定只作常数比例缩放。

</div>

<div data-mb-exercise="ch148-ex03">

**练习 148.3。** 对 $\mathbb C^3$ 中的超曲面 $r=|z_1|^2-|z_2|^2-\operatorname{Im}z_3=0$，在原点求 $T^{1,0}M$ 与 Levi 形式的签名，判断 $\theta$ 是否接触。

</div>

<div data-mb-exercise="ch148-ex04">

**练习 148.4。** 验证第 148.4 节单位球面的 Reeb 场 $T$ 的流，并算出该流在每点的最小正周期。

</div>

<div data-mb-exercise="ch148-ex05">

**练习 148.5。** 假设 Levi 形式非退化，证明在每一点实 $H$ 中可以找到两个局部实切向场 $U,V$，其 Lie 括号在 $TM/H$ 上非零；解释平坦超平面的例子为什么不能这样做。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十八章)
