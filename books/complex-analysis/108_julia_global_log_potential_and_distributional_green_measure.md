# 第一百零八章　Julia 集边界上的全局对数位势与 Green 测度

第105章证明连通填充 Julia 集的外部径向测度在逃逸域上的对数位势等于逃逸 Green 函数，在填充集内部则为零。当固定点正好属于 Julia 边界时，对数核在该点具有奇性，不能直接沿径向使用支配收敛。本章先在等势线层次整体计算位势，再把测度弱收敛转化为位势的分布收敛，最后以圆盘平均恢复每一点的值。这避免了要求 Julia 边界有零面积或具有连续参数化的限制。

## 108.1 外等势线测度的整体位势

仍令 $p$ 是首一次数 $d\ge2$ 的多项式，填充 Julia 集 $K$ 连通，$J=\partial K$，逃逸域 $A_\infty=\mathbb C\setminus K$。采用第104、105章的归一化全局 Böttcher 坐标 $\Phi$ 及逆函数 $\Psi$，使得 $\Phi(z)\sim z$ 于无穷远。定义全局连续的逃逸 Green 函数 $G=G_p$，在 $K$ 上为零，在外域上等于 $\log|\Phi(z)|$。

对 $r>1$，令 $\mu_r$ 为 $t\mapsto\Psi(re^{it})$ 下归一化圆周 Lebesgue 测度的像。由第105章，$\mu_r\rightharpoonup\mu$ 当 $r\downarrow1$，$\mu$ 支撑于 $J$，且靠近一的等势线支撑有共同紧上界。记任意紧支撑正测度的对数位势为

$$
U_\nu(z)=\int\log|z-w|\,d\nu(w).
$$

对于有限正测度，固定 $z$ 时正部分有界，因此允许值为 $-\infty$，没有不定的两无限之差。

令 $R=1/r<1$，并定义单位圆盘解析函数 $L_z(\zeta)=\zeta(z-\Psi(1/\zeta))$，在 $\zeta=0$ 处值为 $-1$。若 $z\in K$，则它在圆盘内无零点；若 $z\in A_\infty$，则唯一零点为 $\zeta_z=1/\Phi(z)$，是单零点。且

$$
U_{\mu_r}(z)=\frac1{2\pi}\int_0^{2\pi}\log|L_z(Re^{it})|dt-\log R.
$$

当 $z$ 不在等势线 $G(z)=\log r$ 上时，Jensen 公式适用而圆周不含零点：

- 若 $z\in K$，或 $z\in A_\infty$ 且 $|\Phi(z)|<r$，圆盘 $|\zeta|<R$ 不含零点，故位势为 $\log r$。
- 若 $|\Phi(z)|>r$，圆盘含唯一零点，圆周平均为 $\log(R/|\zeta_z|)$，因而移去 $\log R$ 后位势为 $\log|\Phi(z)|$。

因此离开等势线有

$$
U_{\mu_r}(z)=\max(G(z),\log r).
$$

等势线是解析函数 $\Psi$ 作用于紧圆周的光滑曲线，具有二维 Lebesgue 面积零（有限长度曲线可用小圆盘覆盖并令面积趋零）。所以该公式至少在面测度几乎处处成立，这已足够完成下一步。这里甚至不需要证明位势在该曲线上逐点连续。

## 108.2 弱收敛到分布位势

令 $dA$ 为平面 Lebesgue 面积测度。对紧支撑正有限测度 $\nu$，$U_\nu$ 局部可积：在任一有界集合 $B$ 内，对于 $w$ 位于共同紧支撑，

$$
\int_B|\log|z-w||\,dA(z)
$$

有独立于 $w$ 的有限上界。因为距离大于一的部分有统一上界，而距离小于一处的绝对积分可用 $2\pi\int_0^1(-\log t)t\,dt<\infty$ 控制。Tonelli 即给局部可积性。

对任意光滑紧支撑函数 $\varphi$，定义

$$
H_\varphi(w)=\int_{\mathbb C}\log|z-w|\varphi(z)\,dA(z).
$$

它在共同紧支撑邻域连续。证明：给定小 $\delta>0$，当 $w'$ 接近 $w$ 时，去除 $z$ 到二者任一距离小于 $\delta$ 的区域，其近奇点贡献可由 $\|\varphi\|_\infty\int_{|v|<3\delta}|\log|v||dA(v)$ 控制，随 $\delta\downarrow0$ 趋零；其余区域距离都有正下界，且 $\varphi$ 的支撑紧，故对数核随 $w'\to w$ 一致连续。

由 Fubini 与测度弱收敛，

$$
\begin{aligned}
\int U_{\mu_r}(z)\varphi(z)dA(z)
&=\int H_\varphi(w)d\mu_r(w)\\
&\longrightarrow\int H_\varphi(w)d\mu(w)
=\int U_\mu(z)\varphi(z)dA(z).
\end{aligned}
$$

虽然 $H_\varphi$ 在整个平面未必有界，但可在共同紧支撑外乘一个连续紧支撑截断，不改变任何积分，因此真正适用有界连续测试的弱收敛定义。另一方面 $\max(G,\log r)$ 与 $G$ 的差在全平面不超过 $\log r$。由上一节的几乎处处等式，左侧整体趋于 $\int G\varphi\,dA$，故

$$
U_\mu=G\qquad\text{作为局部可积函数几乎处处成立。}
$$

这一步已处理可能具有正面积的 Julia 集，但还没有得到每一点上的位势值。

## 108.3 圆盘平均恢复处处位势

对任意 $z,w\in\mathbb C$，记 $D=|z-w|$，计算对数核在以 $z$ 为中心、半径 $\epsilon>0$ 的圆盘上的平均。圆周平均公式（Jensen 公式或对 $\log|\,\cdot-w|$ 的调和平均性质）给半径 $t\ne D$ 时的平均为 $\log\max(t,D)$。利用极坐标积分，得到

$$
M_\epsilon(D)=\frac{2}{\epsilon^2}\int_0^\epsilon t\log\max(t,D)\,dt
=\begin{cases}
\log D,&D\ge\epsilon,\\
\log\epsilon-\tfrac12+\dfrac{D^2}{2\epsilon^2},&0\le D<\epsilon.
\end{cases}
$$

中间单个半径 $t=D$ 不影响圆盘积分。对固定 $D>0$，当 $\epsilon$ 从大值减小时，第二段中的导数 $1/\epsilon-D^2/\epsilon^3$ 非负，因此 $M_\epsilon(D)$ 随 $\epsilon\downarrow0$ 单调减少至 $\log D$。当 $D=0$，同样单调减少至 $-\infty=\log0$。

由局部可积性与 Fubini，

$$
\frac1{\pi\epsilon^2}\int_{|v-z|<\epsilon}U_\mu(v)dA(v)
=\int M_\epsilon(|z-w|)\,d\mu(w).
$$

固定 $z$，当 $0<\epsilon\le1$ 时，紧支撑给被积函数统一有限上界；故对减函数可在减去该上界后应用单调收敛，得右侧随 $\epsilon\downarrow0$ 趋至 $U_\mu(z)$（允许 $-\infty$）。而 $U_\mu=G$ 几乎处处，所以左边等于 $G$ 的圆盘平均。连续性使它趋于 $G(z)$。因此最终获得逐点等式

$$
\boxed{U_\mu(z)=G(z)\quad(z\in\mathbb C).}
$$

尤其 $\int\log|z-w|\,d\mu(w)=0$ 对每个 $z\in K$ 成立，且位势在整个平面连续有限。于是 $\mu$ 无原子：若 $\mu(\{z\})>0$，对数核在 $w=z$ 的值 $-\infty$ 将迫使 $U_\mu(z)=-\infty$。

## 108.4 分布 Laplace 与边界测度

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

由此把 Böttcher 坐标中的径向测度与 Green 函数的分布 Laplace 精确联系起来。归一化系数由单个对数核的通量决定。这个公式也说明在 $J$ 上即使缺少光滑边界或法向导数，测度仍有良定义。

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
