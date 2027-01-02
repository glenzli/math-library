# 第一百零八章　Julia 边界测度的全局对数位势与分布 Green 测度

第105章已建立连通填充 Julia 集的边界测度在逃逸域及填充集内部的对数位势公式。当固定点属于 Julia 边界时，对数核具有奇点，因而不能直接使用此前的支配收敛论证。本章首先确定外等势线测度的几乎处处位势，再证明弱测度收敛所对应的分布位势收敛，最后通过圆盘平均将几乎处处等式提升为逐点等式。该方法无须假设 Julia 边界具有零面积或连续参数化。

## 108.1 外等势线测度的整体位势

仍令 $p$ 是首一次数 $d\ge2$ 的多项式，填充 Julia 集 $K$ 连通，$J=\partial K$，逃逸域 $A_\infty=\mathbb C\setminus K$。采用第104、105章的归一化全局 Böttcher 坐标 $\Phi$ 及逆函数 $\Psi$，使得 $\Phi(z)\sim z$ 于无穷远。定义全局连续的逃逸 Green 函数 $G=G_p$，在 $K$ 上为零，在外域上等于 $\log|\Phi(z)|$。

对 $r>1$，令 $\mu_r$ 为 $t\mapsto\Psi(re^{it})$ 下归一化圆周 Lebesgue 测度的像。由第105章，$\mu_r\rightharpoonup\mu$ 当 $r\downarrow1$，$\mu$ 支撑于 $J$，且靠近一的等势线支撑有共同紧上界。记任意紧支撑有限正测度的对数位势为

$$
U_\nu(z)=\int\log|z-w|\,d\nu(w).
$$

对有限正测度及固定 $z$，对数核关于积分变量的正部分在紧支撑上有界，因此该积分允许取值 $-\infty$，而不产生两个无穷量相减的不定形式。

令 $R=1/r<1$，并定义单位圆盘解析函数 $L_z(\zeta)=\zeta(z-\Psi(1/\zeta))$，在 $\zeta=0$ 处值为 $-1$。若 $z\in K$，则它在圆盘内无零点；若 $z\in A_\infty$，则唯一零点为 $\zeta_z=1/\Phi(z)$，是单零点。且

$$
U_{\mu_r}(z)=\frac1{2\pi}\int_0^{2\pi}\log|L_z(Re^{it})|dt-\log R.
$$

当 $z$ 不在等势线 $G(z)=\log r$ 上时，Jensen 公式适用而圆周不含零点：

- 若 $z\in K$，或 $z\in A_\infty$ 且 $|\Phi(z)|<r$，圆盘 $|\zeta|<R$ 不含零点，故位势为 $\log r$。
- 若 $|\Phi(z)|>r$，圆盘含唯一零点，圆周平均为 $\log(R/|\zeta_z|)$，因而移去 $\log R$ 后位势为 $\log|\Phi(z)|$。

由此在等势线之外得到

$$
U_{\mu_r}(z)=\max(G(z),\log r).
$$

由于等势线为全纯映射 $\Psi$ 下紧圆周的光滑像，故其长度有限且二维 Lebesgue 测度为零（可用总面积任意小的小圆盘覆盖）。因此上述等式至少在面积测度意义下几乎处处成立；这已经足以进行后续的分布论证，无须先证明位势在该等势线上的逐点连续性。

## 108.2 测度弱收敛与位势的分布收敛

令 $dA$ 为平面 Lebesgue 面积测度。对紧支撑正有限测度 $\nu$，$U_\nu$ 局部可积：在任一有界的 Lebesgue 可测集合 $B$ 内，限制 $w$ 位于给定的紧支撑时，

$$
\int_B|\log|z-w||\,dA(z)
$$

具有独立于 $w$ 的有限上界。距离不小于一的部分由统一常数控制，而距离小于一的部分的绝对积分不超过 $2\pi\int_0^1(-\log t)t\,dt<\infty$。由 Tonelli 定理即得位势的局部可积性。

对任意光滑紧支撑函数 $\varphi$，定义

$$
H_\varphi(w)=\int_{\mathbb C}\log|z-w|\varphi(z)\,dA(z).
$$

该函数在整个复平面连续。固定 $w$，取 $0<3\delta<1$ 并令 $|w-w'|<\delta$。在区域 $|z-w|<2\delta$ 或 $|z-w'|<2\delta$ 的并集中，到两个中心的距离均小于 $3\delta$，故两个近奇点积分之差的绝对值不超过 $2\|\varphi\|_\infty\int_{|v|<3\delta}|\log|v||\,dA(v)$，随 $\delta\downarrow0$ 趋零。在其余区域两距离至少为 $2\delta$，由实对数函数在这一区间上的 Lipschitz 界，有 $|\log|z-w'|-\log|z-w||\le|w-w'|/(2\delta)$；乘以 $|\varphi|$ 并积分，先令 $w'\to w$ 再令 $\delta\downarrow0$，即得连续性。

由 Fubini 与测度弱收敛，

$$
\begin{aligned}
\int U_{\mu_r}(z)\varphi(z)dA(z)
&=\int H_\varphi(w)d\mu_r(w)\\
&\longrightarrow\int H_\varphi(w)d\mu(w)
=\int U_\mu(z)\varphi(z)dA(z).
\end{aligned}
$$

尽管 $H_\varphi$ 在整个平面上未必有界，仍可乘以一个在共同紧支撑上恒为一的连续紧支撑截断函数，而不改变有关积分，从而满足弱收敛中有界连续测试函数的条件。另一方面，$\max(G,\log r)$ 与 $G$ 之差在全平面不超过 $\log r$。由上节的几乎处处等式，左端整体趋于 $\int G\varphi\,dA$，故

$$
U_\mu=G\qquad\text{作为局部可积函数几乎处处成立。}
$$

以上论证不要求 Julia 集具有零面积，但所得等式目前仍是面积测度意义下的几乎处处等式。

## 108.3 圆盘平均与对数位势的逐点等式

对任意 $z,w\in\mathbb C$，记 $D=|z-w|$，计算对数核在以 $z$ 为中心、半径 $\epsilon>0$ 的圆盘上的平均。圆周平均公式（Jensen 公式或对 $\log|\,\cdot-w|$ 的调和平均性质）给半径 $t\ne D$ 时的平均为 $\log\max(t,D)$。利用极坐标积分，得到

$$
M_\epsilon(D)=\frac{2}{\epsilon^2}\int_0^\epsilon t\log\max(t,D)\,dt
=\begin{cases}
\log D,&D\ge\epsilon,\\
\log\epsilon-\tfrac12+\dfrac{D^2}{2\epsilon^2},&0\le D<\epsilon.
\end{cases}
$$

单个半径 $t=D$ 不影响圆盘积分。固定 $D>0$，当 $\epsilon$ 从大值减小时，第二段表达式的导数 $1/\epsilon-D^2/\epsilon^3$ 非负，故 $M_\epsilon(D)$ 随 $\epsilon\downarrow0$ 单调减少并趋于 $\log D$。当 $D=0$ 时，该函数同样单调减少至 $-\infty=\log0$。

由局部可积性与 Fubini，

$$
\frac1{\pi\epsilon^2}\int_{|v-z|<\epsilon}U_\mu(v)dA(v)
=\int M_\epsilon(|z-w|)\,d\mu(w).
$$

固定 $z$，当 $0<\epsilon\le1$ 时，紧支撑给被积函数公共有限上界 $C_z$；对非负且随 $\epsilon\downarrow0$ 单调递增的 $C_z-M_\epsilon(|z-w|)$ 应用单调收敛，得右侧趋至 $U_\mu(z)$（允许 $-\infty$）。而 $U_\mu=G$ 几乎处处，所以左边等于 $G$ 的圆盘平均。连续性使它趋于 $G(z)$。因此最终获得逐点等式

$$
\boxed{U_\mu(z)=G(z)\quad(z\in\mathbb C).}
$$

特别地，$\int\log|z-w|\,d\mu(w)=0$ 对每个 $z\in K$ 成立，且位势在整个平面上连续并取有限值。由此知 $\mu$ 无原子：若 $\mu(\{z\})>0$，则对数核在 $w=z$ 处取值 $-\infty$，从而迫使 $U_\mu(z)=-\infty$，矛盾。

## 108.4 分布 Laplace 算子及 Green 边界测度

平面对数核满足 $\Delta_z\log|z-w|=2\pi\delta_w$（分布意义），可由第39章的局部 Riesz 分解所用的基本解恒等式获得，也可在去掉以 $w$ 为中心的小圆盘后用 Green 公式计算边界通量 $2\pi$。结合局部可积性和 Fubini，

$$
\int G(z)\Delta\varphi(z)dA(z)
=\int U_\mu(z)\Delta\varphi(z)dA(z)
=2\pi\int\varphi(w)d\mu(w).
$$

即

$$
\boxed{\mu=\frac1{2\pi}\Delta G_p.}
$$

该公式建立了 Böttcher 坐标的径向边界测度与 Green 函数的分布 Laplace 之间的精确关系，其归一化系数由单个对数核的基本解恒等式确定。因此在 $J$ 缺少光滑边界或经典法向导数时，边界测度仍具有严格定义。

此外，$\operatorname{supp}\mu=J$。已知 $\mu$ 支撑于 $J$。若存在 $z\in J$ 不在其支撑内，可取包含 $z$ 的小闭圆盘与支撑保持正距离。对该圆盘内部的点，$U_\mu$ 是调和函数：各对数核在其中调和，且距离支撑为正，使得可在紧子圆盘上交换圆周平均与积分。故 $G=U_\mu$ 在这一邻域调和。由 $G\ge0$、$G(z)=0$ 及最小值原理，它在该邻域恒为零；但任一 Julia 边界点的邻域含有逃逸点，而 $G$ 在逃逸点严格为正，矛盾。因此 $J$ 的每一点均属于测度支撑。

## 108.5 习题

<div data-mb-exercise="ch108-ex01">

用第105章的 $L_z$ 及 Jensen 公式证明 $U_{\mu_r}=\max(G,\log r)$ 面测度几乎处处成立；解释为什么等势线面积零已足够。

</div>

<div data-mb-exercise="ch108-ex02">

证明紧支撑有限正测度的对数位势局部可积，并证明对紧支撑平滑测试函数的对数卷积 $H_\varphi$ 连续。

</div>

<div data-mb-exercise="ch108-ex03">

利用测度弱收敛以及上一题的连续性证明 $U_\mu=G$ 几乎处处成立；说明如何处理 $H_\varphi$ 全局可能无界的问题。

</div>

<div data-mb-exercise="ch108-ex04">

计算对数核的圆盘平均 $M_\epsilon(D)$ 并证明其向 $\log D$ 单调收敛，用此证明 $U_\mu=G$ 处处成立以及 $\mu$ 无原子。

</div>

<div data-mb-exercise="ch108-ex05">

由分布 Laplace 推导 $\mu=(2\pi)^{-1}\Delta G_p$；在 $p(z)=z^d$ 的情形直接计算圆周均匀测度的对数位势，核对该结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百零八章)
