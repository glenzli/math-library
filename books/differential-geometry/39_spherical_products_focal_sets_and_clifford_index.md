# 第三十九章　球面乘积的焦集、极小成员及面积指标

上一章得到单位球面中具有两个不同常主曲率的超曲面的局部分类。本章研究球面乘积的法向平行族及其焦集，确定其中的极小成员，并利用变幅度法向面积二阶变分及乘积 Laplace 谱计算其指标和零度。

## 39.1　球面乘积的法向平行族与焦集

固定整数 $p,q\ge1$，令 $n=p+q$。将两个半径参数化为 $r=\cos\alpha,s=\sin\alpha$，$0<\alpha<\pi/2$。乘积的位置和法向写为

$$
x=(\cos\alpha\,u,\ \sin\alpha\,v),\qquad
\nu=(\sin\alpha\,u,\ -\cos\alpha\,v),
$$

其中 $u\in S^p(1),v\in S^q(1)$。球面沿单位法向的指数映射是 $x_t=\cos t\,x+\sin t\,\nu$，直接合并三角函数给

$$
\boxed{x_t=(\cos(\alpha-t)\,u,\ \sin(\alpha-t)\,v).}
\tag{39.1}
$$

当 $\alpha-\pi/2<t<\alpha$ 时，两个系数均为正，故得到正交球面乘积的光滑嵌入。微分在两因子上的长度倍率分别为 $\cos(\alpha-t)/\cos\alpha$、$\sin(\alpha-t)/\sin\alpha$。这与[常曲率法向 Jacobi 场公式](36_space_form_parallel_jacobi_and_surface_tubes.md)中的 $h_\kappa(t)=\cos t-\kappa\sin t$ 一致，因为初始主曲率为 $-\tan\alpha,\cot\alpha$。

当 $t=\alpha$ 时，第二因子退化为零，映射像是第一环境子空间内的单位 $p$ 球，微分核的维数为 $q$；当 $t=\alpha-\pi/2$ 时，第一因子退化为零，像为单位 $q$ 球，核维数为 $p$。二者是该正半径平行族的焦集边界，不再是原维数的正则平行超曲面，因此不能对它们直接使用非退化的面积密度公式。

## 39.2　面积驻点与极小乘积的半径

本章令 $\omega_k=\operatorname{Area}(S^k(1))$（单位 $k$ 维球面的面积，不是第37章记作 $\omega_k$ 的 $k$ 维单位球体积），乘积面积为

$$
\mathcal A(\alpha)=\omega_p\omega_q
(\cos\alpha)^p(\sin\alpha)^q .
$$

对数一阶导数为

$$
(\log\mathcal A)'=-p\tan\alpha+q\cot\alpha,
$$

该式正是第 39.1 节所选法向下的主曲率和。由于法向平行参数 $t$ 对应 $\alpha$ 递减，有 $\frac d{dt}\log\mathcal A(\alpha-t)|_{t=0}=-\operatorname{tr}S$，与第一变分公式的符号一致。这里主曲率和在每一成员上恒定，故面积对该平行参数的驻点等价于逐点主曲率和为零，即为极小超曲面。唯一驻点满足

$$
\tan^2\alpha_0=q/p,\qquad
\boxed{r_0^2=p/n,\quad s_0^2=q/n.}
\tag{39.2}
$$

由对数面积二阶导数 $-p\sec^2\alpha-q\csc^2\alpha<0$ 及面积在区间两端趋于零，知极小成员是该一参数平行族中的唯一面积最大者。在驻点处，二阶导数具体为

$$
(\log\mathcal A)''(\alpha_0)=-2n,\qquad
\mathcal A''(\alpha_0)=-2n\,\mathcal A(\alpha_0).
\tag{39.3}
$$

因此常数幅度的法向变形即给出面积的负二阶变分方向。极小超曲面是面积泛函的一阶临界点，但未必二阶稳定。式 (39.3) 给出的仅是一个常数法向变分方向，以下将考察一般法向变分。

![球面乘积的半径约束、焦集边界与归一化面积](figures/39_clifford_product_area_and_focal_sets.svg)

以 $p=2,q=3$ 为例，半径参数 $(r,s)=(\cos\alpha,\sin\alpha)$ 在单位四分之一圆上变化；面积除以其最大值后的表达式为 $\cos^2\alpha\sin^3\alpha/[(2/5)(3/5)^{3/2}]$。图中空心端点为两个焦集对应的退化参数，实点为极小成员 $\tan^2\alpha_0=3/2$。可见该成员在给定平行族中具有最大面积，二阶面积变分为负。

## 39.3　法向面积二阶变分的 Jacobi 型

对闭合极小成员，取任意光滑实函数 $f$ 作为法向速度，取显式变分

$$
X_t=\cos(tf)x+\sin(tf)\nu.
$$

对切向量求导，

$$
dX_t(Z)=
(\cos(tf)I-\sin(tf)S)Z+
t\,df(Z)(-\sin(tf)x+\cos(tf)\nu).
$$

两项互相正交，后一向量的环境长度为 $|t\,df(Z)|$。紧性及 $f$ 有界保证对一致小的 $|t|$，该变分位于法向单射区间，并且其切向因子 $\cos(tf)I-\sin(tf)S$ 一致可逆；故 $X_t$ 确为光滑浸入。因此以原度量的正交基记其度量矩阵，有展开

$$
g_t=I-2tfS+
t^2\big(f^2(S^2-I)+df\otimes df\big)+O(t^3).
$$

对于对称矩阵展开 $g_t=I+tA+t^2B+O(t^3)$，由 $\log\det g_t=\operatorname{tr}\log g_t$ 及矩阵对数在单位阵附近的幂级数，得
$$
\sqrt{\det g_t}
=1+\frac t2\operatorname{tr}A+
t^2\left[\frac12\operatorname{tr}B-\frac14\operatorname{tr}(A^2)+\frac18(\operatorname{tr}A)^2\right]+O(t^3).
$$
代入 $A=-2fS$、$B=f^2(S^2-I)+df\otimes df$，利用迹计算得到面积密度

$$
1-t f\operatorname{tr}S
+\frac{t^2}{2}
\left(
|\nabla f|^2+f^2[(\operatorname{tr}S)^2-|S|^2-n]
\right)+O(t^3).
$$

极小性使 $\operatorname{tr}S=0$。紧性与变分对参数光滑保证可在积分号下求导，故积分并取二阶导数即得法向面积二次型。该二次型计算可用任何同一法向初速度的光滑变分：在图坐标中，面积密度为浸入及其一阶空间导数的光滑函数，两个变分若初速度相同，二阶面积导数之差为第一变分作用于两者二阶速度之差（其差为球面切向量）。极小成员的第一变分对所有光滑变分均为零，其中切向速度产生的散度项因闭合性积分为零，故二阶导数只依赖法向初速度。因此可写为

$$
Q(f)=\int_M\left(|\nabla f|^2-(|S|^2+n)f^2\right)\,d\mu.
\tag{39.4}
$$

在极小乘积 (39.2) 上，$|S|^2=p(s_0^2/r_0^2)+q(r_0^2/s_0^2)=p+q=n$，因此二次型为 $Q(f)=\int(|\nabla f|^2-2nf^2)$。在 $f=1$ 时，得到 (39.3) 中的 $-2n\mathcal A$，两种计算一致。

定义法向面积指标为该二次型严格负定子空间的最大维数，零度为 Jacobi 算子 $\Delta+2n$ 的核维数（此处采用 $\Delta=\operatorname{div}\nabla$ 的非正谱号）。本章超曲面紧且无边界，不涉及边界条件或无穷远处的可积性条件。

## 39.4　乘积 Laplace 谱、指标与零度

在半径 $r$ 的 $p$ 球上，$-\Delta$ 的本征值为 $\ell(\ell+p-1)/r^2$，$\ell=0,1,\ldots$。这是球谐函数的基本谱公式：环境齐次调和多项式写为 $\rho^\ell Y_\ell(u)$，代入极坐标 Laplace 公式给对应特征值；齐次多项式可拆成调和齐次多项式乘以半径的偶次幂：在环境维数 $p+1$ 中，对于次数为 $k$ 的调和齐次多项式 $H_k$，直接求导得 $\Delta(\rho^{2j}H_k)=2j(2k+p+2j-1)\rho^{2j-2}H_k$。对次数 $L$ 的齐次多项式 $P$ 作归纳，先将 $\Delta P$ 分解为次数 $L-2$ 的这些项；每一项 $\rho^{2j}H_k$ 都可由非零系数的 $\Delta(\rho^{2j+2}H_k)$ 得到，故可减去相应原像，使剩余次数 $L$ 的多项式调和。由归纳即得分解。多项式限制在球面上构成分离点且含常数的实代数，由 Stone–Weierstrass 定理在连续函数中一致稠密，从而在 $L^2$ 中稠密；各不同次数的谱值严格递增，由 Laplace 算子的积分自伴性彼此正交。故在各有限维球谐空间选正交基即得完备本征函数系。零阶空间是一维常值，一阶为 $p+1$ 个坐标函数。在乘积上，Laplace 算子为两因子的和，两个完备球谐基的张量积给完整谱。

对极小半径 (39.2)，

$$
\Lambda_{\ell,k}=
\frac{n}{p}\ell(\ell+p-1)+
\frac{n}{q}k(k+q-1),\qquad \ell,k\ge0 .
\tag{39.5}
$$

所以 $Q$ 的符号由 $\Lambda_{\ell,k}-2n$ 决定。对 $(\ell,k)$ 逐级核对：

- $(0,0)$ 的特征值零，对应一维负方向。
- $(1,0)$ 和 $(0,1)$ 的特征值都是 $n$，分别贡献 $p+1$ 与 $q+1$ 维负空间。
- $(1,1)$ 的特征值恰为 $2n$，贡献 $(p+1)(q+1)$ 维核。
- 若 $\ell\ge2$，第一项至少 $2n(p+1)/p>2n$，若 $k\ge2$ 同理；这些方向都严格正。

为验证该列举确给出全体光滑法向函数上的指标，令 $\{e_i\}$ 为归一化乘积本征函数基，对任意光滑 $f$ 写 $a_i=\langle f,e_i\rangle_{L^2}$。由分部积分及谱基完备性，
$$
Q(f)=\langle(-\Delta-2n)f,f\rangle_{L^2}=\sum_i(\Lambda_i-2n)|a_i|^2.
$$
这里级数绝对收敛，因为 $f$ 和 $(-\Delta-2n)f$ 均属于 $L^2$，由 Parseval 与 Cauchy–Schwarz 不等式控制。若负定子空间的维数超过上述有限负本征空间维数，其向该负空间的线性投影有非零核；该核元素的二次型非负，矛盾。因此负空间的实际维数即为指标。同理，Jacobi 核的函数系数仅可支持于 $\Lambda_i=2n$ 的模，而所有这些模确实属于核。于是

$$
\boxed{\operatorname{ind}(M)=n+3,\qquad
\operatorname{nul}(M)=(p+1)(q+1).}
\tag{39.6}
$$

核中的双一次坐标函数还可以通过环境旋转构造：对任意 $(p+1)\times(q+1)$ 实矩阵 $B$，混合两个固定子空间的无穷小旋转在 $(ru,sv)$ 处的速度为 $(sBv,-rB^{\mathsf T}u)$，其与法向 $\nu=(su,-rv)$ 的内积为 $u^{\mathsf T}Bv$。这些函数恰张成上述两个一阶球谐空间的张量积，维数与零度相同。因此环境刚性旋转产生的是零方向，而非面积的负二阶变分方向。对于 $p=q=1$ 的 Clifford 环面，$n=2$，指标为五、零度为四。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 取 $p=1,q=3$、$\alpha=\pi/6$ 的球面乘积，求正负方向最近的焦参数与两焦集维数。初始乘积是否已经极小？

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 对 $p=2,q=3$，求极小成员的两半径、两主曲率及其平方和 $|S|^2$，并计算常数法向速度的二阶面积变分与原面积之比。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 对极小 $S^2(r)\times S^3(s)$，用 (39.5) 明确计算 $\Lambda_{1,0},\Lambda_{0,1},\Lambda_{1,1},\Lambda_{2,0},\Lambda_{0,2}$，求面积指标及零度。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 若在 (39.4) 中取第一因子的一个坐标函数 $f=u_1$，证明 $Q(f)=-n\int f^2$。若改为 $f=u_1v_1$，则 $Q(f)$ 如何变化？

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 对任意 $p,q\ge1$ 的极小乘积，证明 (39.6) 的零度也可由所有跨两个环境因子平面的无穷小旋转得到。为什么同一个环境子空间内部的旋转不给新的法向核方向？

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
