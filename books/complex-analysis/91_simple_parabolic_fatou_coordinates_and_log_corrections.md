# 第九十一章　简单抛物点的 Fatou 坐标与对数修正

上章把乘子为一的不动点附近的迭代变成无穷远处近似平移，并由此算出轨道的幂次衰减。对于简单抛物点，更细的项会导致每一步的偏差约等于 $1/n$，累积后形成对数漂移，无法直接把这种漂移当作有限误差。本章先消去该首项，再对剩余可和误差取极限，从而构造真正将迭代化为平移的全纯坐标。

## 91.1 无穷远处的第一项偏差

设

$$
f(z)=z-z^2+bz^3+O(z^4),\qquad c=1-b.
$$

由 [第九十章](90_parabolic_petals_and_polynomial_orbit_decay.md)，在充分靠右的半平面 $H_R$ 上，用 $w=1/z$ 得

$$
F(w)=\frac1{f(1/w)}=w+1+\frac c w+O(|w|^{-2}).
$$

这是展开倒数 $(1-w^{-1}+bw^{-2}+O(w^{-3}))^{-1}$ 后乘以 $w$ 的结果。增大 $R$，可保证 $F(H_R)\subset H_R$ 且 $\operatorname{Re}F(w)\ge\operatorname{Re}w+1/2$。如果沿轨道直接累加 $F(w)-w-1$，其 $c/w$ 项只能给调和级数级别的估计，未必收敛。

在 $H_R$ 取右半平面的对数分支，定义

$$
H(w)=w-c\operatorname{Log}w.
$$

写 $\Delta=F(w)-w=1+O(1/|w|)$。直线段 $w+s\Delta$ 位于半平面内，因此

$$
\operatorname{Log}F(w)-\operatorname{Log}w
=\int_0^1\frac{\Delta}{w+s\Delta}\,ds
=\frac1w+O(|w|^{-2}).
$$

由此

$$
E(w)=H(F(w))-H(w)-1=O(|w|^{-2}).
$$

这一步消去了 $c/w$ 的主导误差，而保留的平方反比尾项可累加。

## 91.2 构造全纯 Abel 方程的解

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

尾项常数在整个 $H_R$ 统一可选。有限和望远镜消去给

$$
\Phi(w)=\lim_{n\to\infty}\bigl(H(F^{\circ n}(w))-n\bigr).
$$

把 $w$ 换成 $F(w)$ 并令指标移一，得到精确的 Abel 方程

$$
\Phi(F(w))=\Phi(w)+1.
$$

这种将抛物迭代变成平移的函数称为 Fatou 坐标。回到原坐标，在吸引花瓣内 $z\mapsto\Phi(1/z)$ 满足同样的函数方程。

## 91.3 在较小花瓣上它确实是坐标

还需要证明局部函数不把两个不同的点识别起来。写 $G(w)=\Phi(w)-H(w)$，上节给 $|G|\le C/(\operatorname{Re}w)$。当 $\operatorname{Re}w>2R$ 时，半径 $\operatorname{Re}w/2$ 的圆周位于 $H_R$ 内；Cauchy 导数估计给 $|G'(w)|\le C'/(\operatorname{Re}w)^2$。于是

$$
\Phi'(w)=1-\frac c w+O((\operatorname{Re}w)^{-2}).
$$

取 $R'>2R$ 足够大，使 $|\Phi'(w)-1|\le1/2$ 在 $H_{R'}$ 成立。利用该半平面凸，对任意 $w,v\in H_{R'}$ 沿直线积分，得到

$$
|\Phi(w)-\Phi(v)-(w-v)|\le\frac12|w-v|.
$$

故 $\Phi$ 单叶，并且差的模在 $|w-v|/2$ 与 $3|w-v|/2$ 之间。由于 $F(H_{R'})\subset H_{R'}$，它在这片更小的花瓣上真正共轭到平移。

若另一个全纯解 $\Psi$ 满足 $\Psi(F(w))=\Psi(w)+1$，并且 $\Psi(w)-H(w)\to0$ 当 $\operatorname{Re}w\to\infty$，则两者的差沿迭代不变，且在轨道趋于无穷远时趋零。因此 $\Psi=\Phi$。没有这一渐近规范化时不能直接声称唯一，例如可给任意解加一个常数。

## 91.4 对数漂移在原变量中的第二项

固定 $w_0\in H_{R'}$，记 $w_n=F^{\circ n}(w_0)$。上一章已证 $w_n/n\to1$，故 $\operatorname{Log}w_n-\log n\to0$。同时 $\Phi(w_n)=\Phi(w_0)+n$。代入渐近展开得

$$
w_n=n+c\log n+\Phi(w_0)+o(1).
$$

所以在原坐标 $z_n=1/w_n$ 中进一步有

$$
z_n=\frac1n-\frac{c\log n+\Phi(w_0)}{n^2}+o(n^{-2}).
$$

事实上，分母中的修正量为 $O(\log n)$，取倒数后剩余二次误差为 $O((\log n)^2/n^3)=o(n^{-2})$。若 $f(z)=z/(1+z)$，则 $b=1,c=0$，且 $F(w)=w+1$，构造给 $\Phi(w)=w$；这时公式退化为精确平移所产生的普通倒数展开。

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
