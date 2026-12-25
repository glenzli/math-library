# 第五十二章　在一只不圆的范数球上，为什么 Laplace 方程通常变成非线性方程

Finsler 几何的长度由切向范数控制，而函数的微分是余切向量。要使最小能量原则和几何尺度相容，衡量函数变化时应使用余切范数，而不是把微分直接当成普通欧氏梯度。本章先研究平移不变的 Minkowski 空间；即使没有位置依赖和曲率，所得到的自然 Laplace 算子仍可能非线性。

## 52.1 余切能量及通量的精确定义

令 $F$ 是 $\mathbb R^n$ 上可逆、在非零向量处光滑的强凸 Minkowski 范数。其单位球为 $B_F$，对偶范数

$$
 H(\xi)=F^*(\xi)=\sup_{F(v)\le1}\xi(v).
$$

第二、四章的对偶性保证 $H$ 也是可逆、光滑强凸的范数（原点除外）。取 $1<p<\infty$，有界 Lipschitz 域 $\Omega\subset\mathbb R^n$，固定标准 Lebesgue 测度。对 $u\in W^{1,p}(\Omega)$，定义

$$
 {\cal E}_p(u)=\int_\Omega \Phi_p(du)\,dx,\qquad
 \Phi_p(\xi)=\frac{H(\xi)^p}{p}.
 \tag{52.1}
$$

固定体积密度的 Minkowski 平移模型中，BH 或 HT 体积只是标准 Lebesgue 测度的常数倍；此常数不改变无约束变分方程，但改变能量的数值。以下所有能量数值均以标准 Lebesgue 测度为准。

函数 $\Phi_p$ 在全空间为严格凸且连续可微，导数在 $\xi=0$ 为零。定义切向通量

$$
 A_p(\xi)=\begin{cases}
 H(\xi)^{p-1}\,dH_\xi,&\xi\ne0,\\
 0,&\xi=0.
 \end{cases}
 \tag{52.2}
$$

这里 $dH_\xi$ 是对余切坐标求导得到的切向量，不能在未指定额外内积时随意和 $\xi$ 同型。Euler 齐次恒等式及支撑极值给

$$
 \xi(A_p(\xi))=H(\xi)^p,\qquad
 F(A_p(\xi))=H(\xi)^{p-1}.
 \tag{52.3}
$$

后一式来自非零 $\xi$ 处 $dH_\xi$ 是唯一实现支撑极值的 $F$ 单位向量。对 $p=2$，$A_2$ 恰是由 $F^2/2$ 的 Legendre 变换所定义的逆 Legendre 映射；所以 $A_2(du)$ 是 Finsler 梯度，而不只是把偏导写成列向量。

## 52.2 第一变分与弱解

固定边界迹，由 $u+t\eta$ 作变分，其中 $\eta\in W_0^{1,p}(\Omega)$。因为有限维范数等价，存在常数 $c,C>0$ 使 $c|\xi|\le H(\xi)\le C|\xi|$，也有 $|A_p(\xi)|\le C_1|\xi|^{p-1}$。于是可用 Hölder 不等式和积分下求导获得

$$
 \frac{d}{dt}{\cal E}_p(u+t\eta)\bigg|_{t=0}
 =\int_\Omega d\eta(A_p(du))\,dx.
 \tag{52.4}
$$

例如小 $|t|\le1$ 时导数被常数倍的 $(|du|^{p-1}+|d\eta|^{p-1})|d\eta|$ 控制，后者可积。由此定义 Minkowski $p$-Laplace 算子为分布

$$
 \Delta_{F,p}u=\operatorname{div} A_p(du),\qquad
 \langle\Delta_{F,p}u,\eta\rangle=-\int_\Omega d\eta(A_p(du))\,dx.
 \tag{52.5}
$$

弱 $p$-调和定义为对每个测试 $\eta\in W_0^{1,p}$ 上式为零。标准凸函数的一阶支撑不等式

$$
 \Phi_p(\xi+\zeta)\ge\Phi_p(\xi)+\zeta(A_p(\xi))
 \tag{52.6}
$$

说明弱 $p$-调和函数恰是其边界迹类里的能量极小函数：一方面极小值的第一变分零；另一方面弱方程使 (52.6) 的积分线性项消失，所有同迹竞争函数均有不小于原来的能量。

## 52.3 Dirichlet 问题的唯一性和比较原理

给任意 $g\in W^{1,p}(\Omega)$，考虑迹类 $g+W_0^{1,p}(\Omega)$。能量非负且 $g$ 可行；取一条极小序列 $u_k$，借助 $H(\xi)\ge c|\xi|$ 得 $\|du_k\|_p$ 有界，而 $u_k-g\in W_0^{1,p}$，Poincaré 不等式给整个 $W^{1,p}$ 范数有界。由于 $1<p<\infty$，该 Banach 空间自反，可取弱收敛子列；同迹类为闭仿射子空间，弱极限仍可行。凸积分泛函弱下半连续（例如其强连续性和凸性使其下水平集弱闭），从而达到最小值。

**定理 52.1（弱比较原理）。** 设 $u,v\in W^{1,p}(\Omega)$，且 $(u-v)_+\in W_0^{1,p}(\Omega)$。若在分布意义下

$$
 \Delta_{F,p}u\ge\Delta_{F,p}v,
$$

则 $u\le v$ 几乎处处成立。

**证明。** 严格凸可微的 $\Phi_p$ 满足

$$
 (\xi-\zeta)(A_p(\xi)-A_p(\zeta))>0\quad(\xi\ne\zeta).
 \tag{52.7}
$$

它由两个方向的严格支撑不等式相加得到。在分布序关系中用非负的 $\eta=(u-v)_+$ 测试（通过非负光滑逼近延拓到该 Sobolev 零迹函数），有

$$
 \int_\Omega d\eta(A_p(du)-A_p(dv))\,dx\le0.
$$

由于 $d\eta=1_{\{u>v\}}(du-dv)$ 几乎处处，(52.7) 使积分非负，故在 $\{u>v\}$ 上几乎处处 $du=dv$。因此 $d\eta=0$ 几乎处处，由零迹和 Poincaré 得 $\eta=0$。证毕。

两个同迹弱解分别充当 $u,v$，正反使用比较原理即得相等。这与严格凸极小的唯一性一致。比较原理只依赖凸通量的单调性，而非线性叠加。

## 52.4 为什么二次能量之外通常没有线性叠加

对于 $p=2$，$\Phi_2$ 虽然具有二次齐次性，但未必是二次型。若 $H(\xi)^2=\xi^TQ\xi$（$Q$ 为某固定实对称正定矩阵），则 $A_2(\xi)=Q\xi$，从而

$$
 \Delta_{F,2}u=\sum_{i,j}Q_{ij}\partial_{ij}u.
 \tag{52.8}
$$

反过来，若 $\Delta_{F,2}$ 在光滑函数上作为分布算子满足线性叠加，则 $H^2$ 必为二次型。为证此事，在某点局部取任意非零 $\xi$ 与任意实对称 $P$，令

$$
 u(x)=\xi\cdot x+\tfrac12 x^TPx.
$$

在原点附近微分非零，所以

$$
 \Delta_{F,2}u(0)=\operatorname{tr}\bigl(D^2\Phi_2(\xi)P\bigr).
 \tag{52.9}
$$

取另一非零 $\zeta$，把 $u$ 加上仿射函数 $(\zeta-\xi)\cdot x$；后者的通量为常量，Laplace 为零。线性假设故要求 (52.9) 在 $\xi,\zeta$ 处相同。所有对称 $P$ 可独立选取，因而 Hessian 在每个非零余切方向均为同一个矩阵 $Q$。二次齐次性给 $2\Phi_2(\xi)=\xi^TD^2\Phi_2(\xi)\xi=\xi^TQ\xi$，从而结论成立。强凸性保证 $Q$ 正定。

所谓 Finsler Laplace 方程的非线性，即便在平坦、平移不变的 Minkowski 空间，也不是普通 Laplace 方程作一个固定线性坐标变换就能普遍消除的性质。

## 52.5 一个可完全计算的椭球例子

取 $F(v)=\sqrt{v^TGv}$，其中 $G$ 为常正定对称矩阵。最大化 $\xi(v)$ 并用 $G$ 内积的 Cauchy–Schwarz，得到

$$
 H(\xi)=\sqrt{\xi^TG^{-1}\xi},\qquad
 A_p(\xi)=(\xi^TG^{-1}\xi)^{(p-2)/2}G^{-1}\xi.
 \tag{52.10}
$$

$p=2$ 时这就是线性各向异性算子 (52.8)；其它 $p$ 时即便原始范数源自内积，也一般是非线性的 $p$ 次能量。下一章将说明更特殊的函数 $u=g(F(x))$ 怎样利用齐次性显著简化通量散度，得到 Wulff 环域上可精确计算的容量公式。

## 习题

<div data-mb-exercise="ch52-ex01">

**练习 52.1。** 取 $G=\operatorname{diag}(4,1)$ 的椭球范数，$p=2$，求余切范数、通量及 Laplace 算子，对 $u=x_1^2+3x_2^2$ 计算算子值。

</div>

<div data-mb-exercise="ch52-ex02">

**练习 52.2。** 对欧氏范数、$p=4$，求 $\xi=(1,2)$ 时 $A_4(\xi)$，并核对 (52.3) 两个式子。

</div>

<div data-mb-exercise="ch52-ex03">

**练习 52.3。** 证明两个相同边界迹的极小函数必相同（直接使用严格凸性，比使用比较原理更短）。

</div>

<div data-mb-exercise="ch52-ex04">

**练习 52.4。** 对欧氏范数的 $p=4$，在 $\mathbb R^2$ 取 $u=x_1^2/2$ 与 $v=x_1$，比较 $\Delta_{F,4}(u+v)$ 和 $\Delta_{F,4}u+\Delta_{F,4}v$，展示非线性。

</div>

<div data-mb-exercise="ch52-ex05">

**练习 52.5。** 在任意可逆强凸 Minkowski 范数下，给 $\Omega$ 的边界设定仿射迹 $g(x)=\xi(x)+b$，证明同一个仿射函数就是唯一的弱 $p$-调和延拓。

</div>

[查看本章题解](SOLUTIONS.md#第五十二章)
