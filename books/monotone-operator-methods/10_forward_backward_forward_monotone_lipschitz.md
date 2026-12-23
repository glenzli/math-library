# 第十章　显式映射会把点转开，如何加一次校正

面对强凸光滑函数时，梯度不只是单调，还具有比单调更强的方向控制。换成平面九十度旋转，内积形式的单调性仍完全成立，但显式一步反而把点推得更远。第五章的前向后向法不能只凭「单调且 Lipschitz」就沿用原证明。在一次隐式步之后，再比较两次显式算子的读数，可以用一个小修正恢复距离下降，而不把旋转误当作不稳定的凸梯度。

## 10.1　先试探，再校正

设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 极大单调，$B:H\to H$ 单值、单调且 $L$-Lipschitz，$L>0$。假定零点集 $Z=\{z:0\in Az+Bz\}$ 非空。给定 $0<\gamma<1/L$，记
$$
y=J_{\gamma A}(x-\gamma Bx),\qquad
x^+=y+\gamma(Bx-By),\qquad
J_{\gamma A}=(I+\gamma A)^{-1}.
\tag{10.1}
$$
$J_{\gamma A}$ 由第四章的满射与非扩张性可在全空间使用。前向地读 $Bx$、后向做一次预解，再前向地读 $By$，这就是前向–后向–前向分裂，参见 [Tseng 的原论文](https://epubs.siam.org/doi/10.1137/S0363012998338806)。

**定理 10.1（一次下降）。** 对任意 $z\in Z$，有
$$
\|x^+-z\|^2
\le\|x-z\|^2-(1-\gamma^2L^2)\|x-y\|^2 .
\tag{10.2}
$$
同时
$$
r=\frac{x-y}{\gamma}+By-Bx\in(A+B)y,\qquad
\|r\|\le(\gamma^{-1}+L)\|x-y\|.
\tag{10.3}
$$

**证明。** 预解式给 $(x-y)/\gamma-Bx\in Ay$，从而得到 (10.3)。对这个 $Ay$ 中的点与 $-Bz\in Az$ 用单调性，得 $\langle y-z,x-y\rangle\ge\gamma\langle y-z,Bx-Bz\rangle$。$B$ 的单调性使 $\langle y-z,By-Bz\rangle\ge0$，故
$$
2\gamma\langle y-z,Bx-By\rangle\le2\langle y-z,x-y\rangle .
$$
展开 $\|x^+-z\|^2$；交叉项用此式，最后的平方项至多 $\gamma^2L^2\|x-y\|^2$。再用恒等式 $\|y-z\|^2+2\langle y-z,x-y\rangle=\|x-z\|^2-\|x-y\|^2$，就得到 (10.2)。证毕。

预解点 $y$ 属于 $A$ 的定义域，校正点 $x^+$ 一般未必还在其中；(10.3) 的可检残量因此附在 $y$，不能随手改写成附在 $x^+$。

## 10.2　距离下降也能给出弱收敛

**定理 10.2（固定步长迭代）。** 按 (10.1) 从任意 $x_0$ 迭代得 $x_n,y_n$。则两列弱收敛到同一零点，且
$$
\min_{0\le n<N}\|r_n\|
\le (\gamma^{-1}+L)\frac{\operatorname{dist}(x_0,Z)}{\sqrt{N(1-\gamma^2L^2)}} .
\tag{10.4}
$$
在有限维，两列强收敛。

**证明。** 对任意 $z\in Z$，逐步相加 (10.2) 得 $\sum_n(1-\gamma^2L^2)\|x_n-y_n\|^2\le\|x_0-z\|^2$。这给和界与取最小后的 (10.4)，并使 $x_n-y_n\to0$、$r_n\to0$。每个 $z$ 的距离 $\|x_n-z\|$ 单调而有界，故 $x_n$ 有界。

先核对 $A+B$ 的极大性。给任意 $w\in H$，映射 $q\mapsto J_{\gamma A}(w-\gamma Bq)$ 的 Lipschitz 常数至多 $\gamma L<1$；其 Banach 不动点恰解 $w\in q+\gamma(A+B)q$。所以 $I+\gamma(A+B)$ 满射，而 $A+B$ 单调，由 Minty 定理得极大单调。对任一弱收敛子列 $x_{n_j}\rightharpoonup\bar x$，也有 $y_{n_j}\rightharpoonup\bar x$。对 $A+B$ 图上的任意 $(v,w)$，极限传递不等式 $\langle y_{n_j}-v,r_{n_j}-w\rangle\ge0$，得到 $(\bar x,0)$ 与图单调相容；极大性给 $\bar x\in Z$。

若有两个弱聚点 $z_1,z_2\in Z$，差 $\|x_n-z_1\|^2-\|x_n-z_2\|^2$ 有极限，又是 $x_n$ 的一个仿射线性泛函。沿两个子列分别取极限，它应同时等于 $-\|z_1-z_2\|^2$ 与 $+\|z_1-z_2\|^2$，只可能 $z_1=z_2$。有界 Hilbert 序列的任意子列有弱收敛子列，因而全列弱收敛到该唯一聚点；有限维下弱收敛就是强收敛。证毕。

## 10.3　拿平面旋转检验一下步长端点

**例 10.3（没有梯度也能靠近零）。** 取 $A=0$，$Bx=Jx$，其中 $J(x_1,x_2)=(-x_2,x_1)$。直接显式法 $(I-\gamma J)x$ 的范数因数 $\sqrt{1+\gamma^2}$ 大于 $1$。修正式 (10.1) 则是
$$
x^+=(1-\gamma^2)x-\gamma Jx,
\qquad
\frac{\|x^+\|}{\|x\|}=\sqrt{1-\gamma^2+\gamma^4}.
$$
因此 $0<\gamma<1$ 时能收缩，$\gamma=1$ 时只是旋转，非零初值不趋近零。不能把定理中的严格步长界换成包含右端点的闭区间。

## 习题

<div data-mb-exercise="ch10-ex01">

**10.1** 复算平面旋转的校正式，并在 $\gamma=1/2$ 时求精确欧氏范数因数。

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 若 $B$ 还 $\mu$ 强单调，证明 (10.2) 右侧可再减 $2\gamma\mu\|y-z\|^2$，并由此得一个显式线性收敛界。

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 令 $C=[-1,1]\times\{0\}$，$A=N_C$ 为法锥，$Bx=Jx+(1,0)$。取 $x=(0,0),\gamma=1/2$，求 $y,x^+$，检查校正点是否仍在 $C$。

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 用 (10.2) 和 (10.3) 得到 (10.4)。若 $L=2,\gamma=1/4,\operatorname{dist}(x_0,Z)=1$，多少步可以保证至少一个残量不超过 $1/10$？

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 对 $A=\alpha I,\alpha\ge0,B=J$，显式求解 $w=x+\gamma(A+B)x$，并判断该解对正步长是否唯一。

</div>

[习题解答](SOLUTIONS.md#第十章)
