# 第一百一十八章 多项式 Green 函数的 Hölder 正则性及平衡测度的球质量估计

多项式的逃逸 Green 函数连续且次调和，其分布 Laplace 算子给出平衡概率测度。本章首先利用 Green 函数的动力缩放和有界区域内迭代映射的 Lipschitz 估计，建立 Green 函数的局部 Hölder 正则性。继而由对数位势的圆盘平均公式导出平衡测度的球质量上界，并据此证明 Julia 集的正 Hausdorff 维数下界及一定阶数的 Riesz 能量有限。

## 118.1 迭代轨道比较与 Green 函数的边界增长

设 $p(z)=a_dz^d+\cdots+a_0$，$d\ge2$，填充 Julia 集为 $K$，Julia 集 $J=\partial K$，Green 函数为 $G$。取 $R>0$ 使 $K\subset\{|z|\le R\}$，并选择

$$
L\ge\max\left(d,\ \max_{|z|\le R+1}|p'(z)|\right),\qquad
\alpha=\frac{\log d}{\log L}\in(0,1].
$$

函数在闭圆盘 $|z|\le R+1$ 上是 $L$-Lipschitz（沿圆盘内线段积分导数）。给定 $w$ 与 $K$ 的距离 $h=\operatorname{dist}(w,K)\in(0,1]$，选 $x\in K$ 达到这一距离，并令 $n=\lfloor\log(1/h)/\log L\rfloor$。对 $0\le j\le n$，归纳得到

$$
|p^{\circ j}(w)-p^{\circ j}(x)|\le L^j h\le1.
$$

由于 $x$ 的正向轨道始终位于 $K$，归纳步骤中参与比较的两点均在导数有界的圆盘上，故上述局部 Lipschitz 估计适用。

令 $C=\max_{|z|\le R+1}G(z)$。迭代 Green 关系得到

$$
G(w)=d^{-n}G(p^{\circ n}(w))\le Cd^{-n}\le Cd\,h^\alpha.
$$

在 $h=0$ 时，$G(w)=0$，因此

$$
G(w)\le C_1\operatorname{dist}(w,K)^\alpha,\qquad \operatorname{dist}(w,K)\le1.
$$

指数 $\alpha$ 来自上述 Lipschitz 常数的选取，未必为最佳 Hölder 指数，但对任意给定多项式均为严格正数。

## 118.2 局部 Hölder 连续性

先建立逃逸域上的梯度估计。令 $w\notin K$，$\delta=\operatorname{dist}(w,K)\in(0,1/2]$。圆盘 $B(w,\delta/2)$ 包含于逃逸域，故 $G$ 在其中调和。任一点 $v$ 在该盘内均满足 $\operatorname{dist}(v,K)\le3\delta/2\le1$。由调和函数的内部梯度估计（可由圆盘 Poisson 公式在中心微分得到，常数与圆盘尺度无关），

$$
|\nabla G(w)|\le C_2\delta^{-1}\sup_{B(w,\delta/2)}G
\le C_3\delta^{\alpha-1}.
$$

现在取任意固定有界闭圆盘上的两点 $z,w$，令 $h=|z-w|$。仅需证明充分小的 $h$ 情形，否则可由该圆盘上的有界性增大常数。若两点中至少有一点到 $K$ 的距离至多 $2h$，则由距离函数的 1-Lipschitz 性，两点到 $K$ 的距离都不超过 $3h$，于是 $|G(z)-G(w)|\le C_4 h^\alpha$。若两个距离都大于 $2h$，两点间线段到 $K$ 的距离至少 $h$。在线段的近 $K$ 部分用梯度估计及 $\alpha\le1$ 得 $|\nabla G|\le C_3 h^{\alpha-1}$；远离 $K$ 的部分，梯度在相关紧集有界。沿线段积分得同样的 $C_5h^\alpha$ 界。因此 $G$ 在整个平面局部一致 Hölder 连续，指数 $\alpha$ 可固定为前节的正数。

该估计是边界邻域内统一成立的 Hölder 正则性下界。在与 $K$ 不相交的任意紧区域内，$G$ 调和，因而光滑。

## 118.3 平衡测度的球质量上界

由第110章，Green 平衡概率测度 $\mu=(2\pi)^{-1}\Delta G$ 满足逐点对数位势公式 $U(z)=\int\log|z-v|d\mu(v)=G(z)-c$，其中 $c=\log|a_d|/(d-1)$。又该章的圆盘平均关系给

$$
\frac1{\pi r^2}\int_{B(z,r)}G(w)dA(w)-G(z)=
\int [M_r(|z-v|)-\log|z-v|]\,d\mu(v),
$$

其中

$$
M_r(D)=
\begin{cases}
\log D,&D\ge r,\\
\log r-\frac12+\frac{D^2}{2r^2},&0\le D<r.
\end{cases}
$$

在 $D>0$ 时差核非负，因为 $s\mapsto-\log s-1/2+s^2/2$ 在 $0<s\le1$ 非负且在 $s=1$ 处为零。当 $D=0$ 时差核为正无穷，但 $\mu$ 无原子，不影响上述积分恒等式。并且当 $D\le r/2$ 时至少为 $\log2-1/2>0$。因此在以 Julia 点 $z$ 为中心的充分小圆盘上，由前节 Hölder 界，

$$
(\log2-\tfrac12)\mu(B(z,r/2))
\le\frac1{\pi r^2}\int_{B(z,r)}G(w)dA(w)-G(z)
\le C_6 r^\alpha.
$$

其中 $G(z)=0$，且常数在 $J$ 的紧邻域上一致。将半径重新命名得 $\mu(B(z,r))\le C_7r^\alpha$ 对 $z\in J$、足够小的 $r>0$ 成立。若圆盘中心不在 $J$，但圆盘与 $J$ 相交，则选择交点 $z'\in J$，原圆盘内的测度质量由 $B(z',2r)$ 覆盖，故只需增大常数。若不相交，质量为零。对于超出上述小半径范围但不超过一的半径，用 $\mu(B(z,r))\le1$ 增大常数即可。因此

$$
\boxed{\mu(B(z,r))\le C_8r^\alpha\quad\text{对所有 }z\in\mathbb C,\ 0<r\le1.}
$$

此外 $\operatorname{supp}\mu=J$。此前已知支撑含于 $J$；若某个以 Julia 点 $z$ 为中心的开圆盘测度为零，则 $\Delta G=0$ 在盘内，由 Weyl 引理和连续性，$G$ 调和。它在盘中心取最小值零且处处非负，强最小值原理给盘内恒零。但 Julia 点是 $K$ 的边界，盘内必存在逃逸点 $G>0$，矛盾。

## 118.4 Hausdorff 维数下界与 Riesz 能量有限性

对于任意 Borel 集 $E$ 且 $\mu(E)>0$，取直径至多 $\delta\le1/2$ 的任意可数集合族 $(E_i)$ 覆盖它。每个非空覆盖集包含于以它任一点为中心、半径不超过其直径的闭球；可用略放大的开球并利用质量界控制其外测度。因此

$$
\mu(E)\le C_9\sum_i(\operatorname{diam}E_i)^\alpha.
$$

零直径覆盖集是单点，因 $\mu$ 无原子不贡献质量。对全部允许的可数覆盖取直径幂和的下确界，再令最大允许直径 $\delta\downarrow0$，得到 $E$ 的 $\alpha$ 阶 Hausdorff 测度正，故 $\dim_H E\ge\alpha$；尤其 $\dim_H J\ge\alpha>0$。这是质量分布原理的一种直接证明。

进一步取 $0<s<\alpha$，定义正核的 Riesz 能量（区别于第109章的对数能量）：

$$
I_s(\mu)=\iint |z-w|^{-s}\,d\mu(z)d\mu(w).
$$

对任意 $z$，将距离大于一的部分用一控制，并用层积分公式，

$$
\int|z-w|^{-s}d\mu(w)
\le1+s\int_0^1r^{-s-1}\mu(B(z,r))dr
\le1+\frac{sC_8}{\alpha-s}.
$$

球取开球或闭球的差异不影响上述半径积分。于是 $I_s(\mu)<\infty$。所得 $\alpha$ 是整个支撑上统一的球质量衰减指数下界，并非某一点或典型点的精确局部维数。下一章将研究排斥周期点处的局部维数。

## 118.5 习题

<div data-mb-exercise="ch118-ex01">

证明在 $p$ 的轨道比较中，$n=\lfloor\log(1/h)/\log L\rfloor$ 的选择保证所有比较点处在共同圆盘内，并核对 $d^{-n}\le d h^\alpha$。

</div>

<div data-mb-exercise="ch118-ex02">

对 $p(z)=z^d$，直接求其 Green 函数，证明该函数在全平面上 Lipschitz 连续，并比较实际正则性与取较大 Lipschitz 常数 $L$ 所得的指数。

</div>

<div data-mb-exercise="ch118-ex03">

从圆盘平均核的表达证明关于 $D\le r/2$ 的正下界，并推导球质量上界。说明为什么 $\mu$ 不可能在 Julia 点的任意开邻域上为零。

</div>

<div data-mb-exercise="ch118-ex04">

严格证明对 $\mu(E)>0$ 的 Borel 集 $E$，其 Hausdorff 维数至少为 $\alpha$，包括直径为零的覆盖集的处理。

</div>

<div data-mb-exercise="ch118-ex05">

利用非负层积分公式证明 Riesz 势的上界 $1+sC_8/(\alpha-s)$。说明若 $s\ge\alpha$，上述方法为何不再保证能量有限，以及为何不能据此直接断言实际能量发散。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十八章)
