# 第三十四章　解析 Dirichlet 空间与 Douglas 边界能量公式

Hardy 空间由函数本身在圆周附近的平方均值刻画，而解析 Dirichlet 空间进一步要求圆盘内的导数平方可积。相应的边界刻画涉及两点函数值之差的平方除以两点距离的平方，构成半阶 Sobolev 正则性条件。本章利用 Fourier 正交性和有限几何级数建立上述面积能量与边界能量的恒等式。

## 34.1 Dirichlet 能量的系数与边界表征

用 $\mathrm dA=\mathrm dx\,\mathrm dy/\pi$、$\mathrm dm=\mathrm d\theta/(2\pi)$ 分别归一圆盘面积和圆周长度。定义解析 Dirichlet 空间 $\mathcal D$ 为满足
$$
 \|f\|_{\mathcal D}^2=|f(0)|^2+\mathcal E(f)<\infty,\qquad
 \mathcal E(f)=\int_{\mathbb D}|f'(z)|^2\,\mathrm dA(z)
 \tag{34.1}
$$
的全纯函数组成。其中 $|f(0)|^2$ 保证范数的正定性；半范数 $\mathcal E^{1/2}$ 在常数函数上为零。对 $f(z)=\sum_{n\ge0}a_nz^n$，由圆周正交性与径向积分得到
$$
 \mathcal E(f)=\sum_{n\ge1} n|a_n|^2 .
 \tag{34.2}
$$
事实上，在半径 $r$ 的圆盘上的积分等于 $\sum n r^{2n}|a_n|^2$，令 $r\uparrow1$ 即得。因此 $\mathcal D$ 为完备的加权系数 Hilbert 空间：由 Cauchy–Schwarz 不等式知，每个有限范数系数序列均在盘内定义全纯函数，且有限截断构成稠密子集。由于权重 $n\ge1$，$\mathcal D$ 包含于[第二十章的 $H^2$](20_hardy_space_and_l2_boundary_values.md)，因此具有 $L^2$ 圆周边界迹 $F$。

**定理 34.1（Douglas 边界能量恒等式）。** 对 $f\in H^2$ 及其圆周迹 $F$，
$$
 \int_{\mathbb T}\int_{\mathbb T}
 \frac{|F(\zeta)-F(\eta)|^2}{|\zeta-\eta|^2}\,
       \mathrm dm(\zeta)\,\mathrm dm(\eta)
       =\mathcal E(f).
 \tag{34.3}
$$
允许等式两侧都为无穷。对角线 $\zeta=\eta$ 在乘积测度下为零测集，在那里把被积函数取为零。因而有限的成对边界振荡恰好刻画 $\mathcal D$，积分不依赖在零测集上怎样选迹。

**证明。** 写 $\zeta=e^{i(\theta+\tau)}$、$\eta=e^{i\theta}$。对固定 $\tau$ 使用圆周 Parseval，沿 $\theta$ 的差平方积分为 $\sum_{n\ge1}|a_n|^2|e^{in\tau}-1|^2$。除以 $|e^{i\tau}-1|^2$ 后，各项非负，可以用 Tonelli 交换和与 $\tau$ 的积分。另一方面
$$
 \frac{e^{in\tau}-1}{e^{i\tau}-1}
      =1+e^{i\tau}+\cdots+e^{i(n-1)\tau},
 \qquad \int_{\mathbb T}|1+\xi+\cdots+\xi^{n-1}|^2\,\mathrm dm(\xi)=n.
$$
故左侧为 (34.2)。$\square$

在边界 Fourier 表示下，$H^2$ 的权重为一，而式 (34.3) 的权重为 $n$，因此后者为解析圆周迹的半阶 Sobolev 半范数的平方，并非通常的一阶导数平方积分。该证法也适用于含负频率的一般 $L^2$ 圆周函数，只须将权重 $n$ 替换为 $|n|$。

## 34.2 再生核与点值泛函

取内积对第一个变量线性。由权重系数直接得再生核
$$
 K_w(z)=1+\sum_{n\ge1}\frac{(\bar w z)^n}{n}
       =1+\log\frac1{1-\bar w z}.
 \tag{34.4}
$$
这里对数取在 $z=0$ 为零的幂级数支。确有 $\langle f,K_w\rangle=f(w)$，且点值泛函的范数为
$$
 \|K_w\|_{\mathcal D}
 =\left(1+\log\frac1{1-|w|^2}\right)^{1/2}.
 \tag{34.5}
$$
上界由 Cauchy–Schwarz 不等式得到，且由归一化的 $K_w$ 达到。式 (34.5) 表明点值泛函的范数不可能对全部 $w$ 一致有界。若要建立单个函数无界的例子，可取 $a_n=1/[n\log(n+1)]$（$n\ge2$）；此时 $\sum n|a_n|^2$ 收敛，但实半径上 $f(r)\uparrow\infty$，因为系数之和发散。

## 34.3 求导及圆盘自同构下的等距变换

首先考察求导算子。在满足 $f(0)=0$ 的子空间上，$f\mapsto f'$ 是到[平方 Bergman 空间](32_bergman_projection_weighted_schur_and_lp_duality.md) $A^2(\mathbb D)$ 的等距满射；对任意 $g\in A^2$，取在原点取值为零的全纯原函数，即得逆映射。利用这一等距同构，可将[下一章](35_dirichlet_composition_and_bergman_counting_measures.md)的复合算子问题转化为关于面积测度的嵌入判据。

其次考察盘内的 Möbius 自同构 $\varphi$。由链式法则与面积换元公式，
$$
 \mathcal E(f\circ\varphi)
     =\int_{\mathbb D}|f'(\varphi(z))|^2|\varphi'(z)|^2\,\mathrm dA(z)
     =\mathcal E(f).
 \tag{34.6}
$$
一般而言，此变换只保持半范数，未必保持原点取值 $f(0)$。若规定 $f(0)=0$，则 $f\mapsto f\circ\varphi-f(\varphi(0))$ 是满的等距算子，其逆由 $\varphi^{-1}$ 的同类归一化变换给出。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　点值泛函的最优范数。** 由系数表示证明 (34.4)–(34.5)，再构造一个范数一的函数，使其在给定 $w$ 的点值达到 (34.5) 所给的上界。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　Dirichlet 空间内的无界函数。** 用积分比较法检验 $a_n=1/[n\log(n+1)]$ 的 Dirichlet 能量，并严格证明 $r\uparrow1$ 时相应幂级数在实半径上的值趋于无穷。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　含正负频率的边界能量。** 对一般圆周函数 $F(e^{i\theta})=a e^{-2i\theta}+b+c e^{3i\theta}$，计算 (34.3) 的左端，并说明不同频率之间的交叉项是否为零。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　径向压缩的范数收敛。** 对 $f\in\mathcal D$，定义 $f_r(z)=f(rz)$，$0<r<1$。证明 $\|f_r-f\|_{\mathcal D}\to0$，并利用 (34.3) 证明两者边界迹之差的成对积分也趋于零。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　圆盘自同构下的等距变换。** 验证归一化变换 $f\mapsto f\circ\varphi-f(\varphi(0))$ 在 $\{f\in\mathcal D:f(0)=0\}$ 上的逆由 $\varphi^{-1}$ 给出。若 $\varphi(0)\ne0$，用 $f(z)=z$ 判断未经归一化的复合算子 $C_\varphi$ 是否保持全范数。

</div>
