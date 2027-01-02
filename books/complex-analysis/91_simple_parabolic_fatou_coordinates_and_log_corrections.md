# 第九十一章　简单抛物不动点的 Fatou 坐标与对数修正

上一章利用无穷远坐标将乘子为一的不动点附近的迭代表示为平移的渐近扰动，并确定了轨道的幂次衰减。对于简单抛物不动点，首个修正项可能产生量级为 $1/n$ 的迭代误差，累积后导致对数项。本章通过对数修正消去该首项，再对可求和的余项构造级数，从而得到将迭代精确共轭到平移的全纯坐标。

## 91.1 无穷远坐标的首项误差及对数修正

设

$$
f(z)=z-z^2+bz^3+O(z^4),\qquad c=1-b.
$$

根据[第九十章](90_parabolic_petals_and_polynomial_orbit_decay.md)，在充分靠右的半平面 $H_R$ 上引入坐标 $w=1/z$，得

$$
F(w)=\frac1{f(1/w)}=w+1+\frac c w+O(|w|^{-2}).
$$

将因子 $(1-w^{-1}+bw^{-2}+O(w^{-3}))^{-1}$ 展开后乘以 $w$，即得该式。增大 $R$ 可使 $F(H_R)\subset H_R$，且 $\operatorname{Re}F(w)\ge\operatorname{Re}w+1/2$。若直接沿轨道累加增量 $F(w)-w-1$，其中的 $c/w$ 项一般只具有调和级数阶的上界，不能直接保证级数收敛。

在 $H_R$ 取右半平面的对数分支，定义

$$
H(w)=w-c\operatorname{Log}w.
$$

令 $\Delta=F(w)-w=1+O(1/|w|)$。因连接两点的线段 $w+s\Delta$ 位于半平面内，故

$$
\operatorname{Log}F(w)-\operatorname{Log}w
=\int_0^1\frac{\Delta}{w+s\Delta}\,ds
=\frac1w+O(|w|^{-2}).
$$

由此

$$
E(w)=H(F(w))-H(w)-1=O(|w|^{-2}).
$$

上述对数修正消去了 $c/w$ 项，而所得二阶倒数型余项可沿轨道绝对求和。

## 91.2 全纯 Abel 方程的级数解

定义

$$
\Phi(w)=H(w)+\sum_{n=0}^\infty E(F^{\circ n}(w)).
$$

由实部的增长，对 $w\in H_R$ 有

$$
|E(F^{\circ n}(w))|\le\frac{C}{(\operatorname{Re}w+n/2)^2}.
$$

因此级数在紧子集上一致收敛，定义全纯函数，且由积分比较

$$
\Phi(w)=w-c\operatorname{Log}w+O(1/\operatorname{Re}w).
$$

渐近式余项中的常数可在整个 $H_R$ 上统一选取。对增量作有限望远镜求和，得

$$
\Phi(w)=\lim_{n\to\infty}\bigl(H(F^{\circ n}(w))-n\bigr).
$$

将自变量 $w$ 替换为 $F(w)$ 并移换求和指标，即得 Abel 方程

$$
\Phi(F(w))=\Phi(w)+1.
$$

所得全纯函数是 Abel 方程的解；若在适当吸引花瓣内具有单射性，则称为 Fatou 坐标。在原坐标的吸引花瓣内，函数 $z\mapsto\Phi(1/z)$ 满足相应的 Abel 方程。下一节验证坐标的单射性。

## 91.3 Fatou 坐标的单叶性及归一化唯一性

下面证明该函数在适当缩小的邻域内具有单射性。记 $G(w)=\Phi(w)-H(w)$，由上节有 $|G|\le C/(\operatorname{Re}w)$。若 $\operatorname{Re}w>2R$，以该点为中心、半径为 $\operatorname{Re}w/2$ 的圆周位于 $H_R$ 内。Cauchy 导数估计给出 $|G'(w)|\le C'/(\operatorname{Re}w)^2$，因而

$$
\Phi'(w)=1-\frac c w+O((\operatorname{Re}w)^{-2}).
$$

取 $R'>2R$ 足够大，使 $|\Phi'(w)-1|\le1/2$ 在 $H_{R'}$ 成立。利用该半平面凸，对任意 $w,v\in H_{R'}$ 沿直线积分，得到

$$
|\Phi(w)-\Phi(v)-(w-v)|\le\frac12|w-v|.
$$

故 $\Phi$ 单叶，并且差的模在 $|w-v|/2$ 与 $3|w-v|/2$ 之间。由于 $F(H_{R'})\subset H_{R'}$，其像域 $V=\Phi(H_{R'})$ 满足 $V+1\subset V$。由单叶性，$\Phi$ 的逆在 $V$ 上全纯，故 $F$ 在该半平面上与 $V$ 上的平移映射 $u\mapsto u+1$ 共轭；这里不声称 $V$ 等于整个复平面或平移在 $V$ 上满射。

设另一全纯解 $\Psi$ 满足 $\Psi(F(w))=\Psi(w)+1$，且 $\Psi(w)-H(w)\to0$ 当 $\operatorname{Re}w\to\infty$。则两解之差沿迭代保持不变，而轨道趋于无穷远时该差趋于零。因此 $\Psi=\Phi$。若未施加上述渐近归一化条件，则唯一性一般不成立，例如可在任一解上加一个常数。

## 91.4 抛物轨道的二阶渐近展开

固定 $w_0\in H_{R'}$，记 $w_n=F^{\circ n}(w_0)$。由上一章已证的 $w_n/n\to1$，知 $\operatorname{Log}w_n-\log n\to0$。又由 Abel 方程有 $\Phi(w_n)=\Phi(w_0)+n$。代入坐标的渐近展开式，得

$$
w_n=n+c\log n+\Phi(w_0)+o(1).
$$

所以在原坐标 $z_n=1/w_n$ 中进一步有

$$
z_n=\frac1n-\frac{c\log n+\Phi(w_0)}{n^2}+o(n^{-2}).
$$

上述分母修正项为 $O(\log n)$，取倒数后所得二阶余项为 $O((\log n)^2/n^3)=o(n^{-2})$。当 $f(z)=z/(1+z)$ 时，$b=1,c=0$，且 $F(w)=w+1$，级数构造给 $\Phi(w)=w$；此时渐近公式即精确平移模型的倒数展开。

## 91.5 习题

<div data-mb-exercise="ch91-ex01">

从 $f(z)=z-z^2+bz^3+O(z^4)$ 独立推导 $F(w)$ 的展开。证明若试用 $H_\alpha(w)=w-\alpha\operatorname{Log}w$，其一次平移偏差的 $1/w$ 系数为 $c-\alpha$。

</div>

<div data-mb-exercise="ch91-ex02">

证明 $\sum_{n\ge0}(a+n/2)^{-2}\le a^{-2}+2/a$ 对 $a>0$ 成立，用它推出 $\Phi-H=O(1/\operatorname{Re}w)$。

</div>

<div data-mb-exercise="ch91-ex03">

由望远镜恒等式证明 Abel 方程；再证明在 $\Psi-H\to0$ 的同一渐近规范下解唯一。

</div>

<div data-mb-exercise="ch91-ex04">

针对 91.3 的余项估计给出一个明确的 Cauchy 导数界，并从导数界推出较小半平面上的双边距离比较。

</div>

<div data-mb-exercise="ch91-ex05">

对于 $f(z)=z/(1+z)$，写出 $\Phi$ 及轨道的精确公式，并直接展开到 $n^{-2}$，核对一般结果。

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
