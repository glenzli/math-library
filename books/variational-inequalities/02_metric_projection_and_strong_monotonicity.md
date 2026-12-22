# 第二章　把不等式变成投影的不动点

第一章的两个滑块各有一道下限。要更新它们，先按算出的力移动，再把越过挡板的位置拉回可行域，是很自然的做法。但只看单次更新，无法判断后续移动会不会重新离开平衡。如果作用在两个方向上的力并不是由同一个能量函数求导得到的，第一章的最小化证明也不能直接照搬。本章先把「拉回可行域」解释成最近点投影，再给出一种保证每次更新都离解更近的条件。

## 2.1 最近可行点的两种刻画

**定义 2.1（可行集和度量投影）。** 设 $H$ 是实 Hilbert 空间，内积为 $\langle\cdot,\cdot\rangle$，范数为 $\|\cdot\|$，$K\subset H$ 是非空闭凸集。对 $z\in H$，若 $p\in K$ 使得
$$
\|z-p\|=\inf_{v\in K}\|z-v\|,
$$
就称 $p$ 是 $z$ 在 $K$ 中的最近点。下一个定理说明它存在且唯一，记作 $P_K z$。

**定理 2.2（投影存在且具有内积刻画）。** 对每个 $z\in H$，最近点 $P_K z$ 存在且唯一。对任意 $p\in K$，
$$
p=P_K z\quad\Longleftrightarrow\quad
\langle z-p,v-p\rangle\le0\quad\text{对每个 }v\in K.
\tag{2.1}
$$

**证明。** 令 $d=\inf_{v\in K}\|z-v\|$，取 $p_j\in K$ 使 $\|z-p_j\|\to d$。由凸性，中点 $(p_i+p_j)/2$ 仍在 $K$ 中。平行四边形恒等式给出
$$
\|p_i-p_j\|^2
=2\|z-p_i\|^2+2\|z-p_j\|^2-4\left\|z-\frac{p_i+p_j}{2}\right\|^2
\le 2\|z-p_i\|^2+2\|z-p_j\|^2-4d^2.
$$
右侧随 $i,j\to\infty$ 趋于零，故 $(p_j)$ 是 Cauchy 列。由完备性和 $K$ 的闭性，它收敛到 $K$ 中某个 $p$，且 $\|z-p\|=d$。若两点同时达到 $d$，将同一恒等式用于这两点，得到两点之间距离为零，故唯一。

若 $p=P_Kz$，对任意 $v\in K$ 及 $0<t\le1$，$p+t(v-p)$ 可行。由最小性，
$$
0\le \|z-p-t(v-p)\|^2-\|z-p\|^2
=-2t\langle z-p,v-p\rangle+t^2\|v-p\|^2.
$$
除以 $t$ 并令 $t\downarrow0$，得到式 (2.1) 右端。反之，若该内积不等式成立，把上面的展开取 $t=1$，即知任何 $v\in K$ 都不比 $p$ 更近。因此 $p=P_K z$。

**推论 2.3（投影不放大距离）。** 对任意 $z,w\in H$，
$$
\|P_K z-P_K w\|^2\le\langle P_K z-P_K w,z-w\rangle,\qquad
\|P_K z-P_K w\|\le\|z-w\|.
$$

**证明。** 写 $p=P_K z$、$q=P_K w$。分别在式 (2.1) 中对第一个投影取 $v=q$、对第二个取 $v=p$，得到 $\langle z-p,p-q\rangle\ge0$、$\langle w-q,p-q\rangle\le0$。相减并整理即得第一式。Cauchy–Schwarz 不等式与 $p=q$ 的平凡情形一起给出第二式。

**例题 2.4（第一章的挡板怎样投影）。** 对 $K=\{v\in\mathbb R^n:v_i\ge \ell_i\}$，欧氏距离平方是 $\sum_i(z_i-v_i)^2$；每个坐标的限制相互独立，所以离 $z_i$ 最近的可行坐标是 $\max(z_i,\ell_i)$。因此 $(P_K z)_i=\max(z_i,\ell_i)$。若可行条件把坐标耦合在同一个不等式里，就不能直接用这个逐坐标公式。

## 2.2 无须先找到能量函数

**定义 2.5（一般变分不等式）。** 给定映射 $F:K\to H$，变分不等式 $\operatorname{VI}(K,F)$ 要求找到 $u\in K$，使
$$
\langle F(u),v-u\rangle\ge0\quad\text{对每个 }v\in K .
\tag{2.2}
$$
取 $F(u)=Au-f$、$K=\{v_i\ge\ell_i\}$ 时，它正是第一章的条件。下述证明不要求 $F$ 是某个函数的梯度。

**命题 2.6（解等价于投影的不动点）。** 对每个 $\tau>0$，$u$ 解式 (2.2) 当且仅当
$$
u=P_K\bigl(u-\tau F(u)\bigr).
$$

**证明。** 对 $z=u-\tau F(u)$、$p=u$ 使用式 (2.1)，得到 $\langle-\tau F(u),v-u\rangle\le0$ 对所有 $v\in K$ 成立。因为 $\tau>0$，这正是式 (2.2)。于是同一个解是所有正步长下的不动点；但改变步长可能改变迭代是否收敛。

**定义 2.7（强单调与 Lipschitz 界）。** 若存在 $\mu>0$ 使
$$
\langle F(x)-F(y),x-y\rangle\ge\mu\|x-y\|^2\quad(x,y\in K),
$$
则称 $F$ 为 $\mu$-强单调。若存在 $L>0$ 使 $\|F(x)-F(y)\|\le L\|x-y\|$ 对每一对 $x,y\in K$ 成立，则称 $F$ 为 $L$-Lipschitz。这里强单调控制算子差沿位移方向的分量，Lipschitz 界控制整个差的长度；两者约束的是不同的量。

## 2.3 从压缩得到解和可检查的停机量

**定理 2.8（强单调时的投影迭代）。** 设 $F:K\to H$ 为 $\mu$-强单调且 $L$-Lipschitz，其中 $0<\mu\le L$。取
$$
0<\tau<\frac{2\mu}{L^2},\qquad q_\tau=\sqrt{1-2\tau\mu+\tau^2L^2}.
$$
则 $q_\tau<1$，方程 $\operatorname{VI}(K,F)$ 有唯一解 $u$。对任意 $x_0\in K$，迭代 $x_{k+1}=P_K(x_k-\tau F(x_k))$ 满足
$$
\|x_k-u\|\le q_\tau^k\|x_0-u\|,\qquad
\|x_k-u\|\le \frac{\|x_{k+1}-x_k\|}{1-q_\tau}.
$$

**证明。** 记 $T_\tau(x)=P_K(x-\tau F(x))$。由推论 2.3，
$$
\begin{aligned}
\|T_\tau x-T_\tau y\|^2
&\le\|(x-y)-\tau(F(x)-F(y))\|^2\\
&=\|x-y\|^2-2\tau\langle F(x)-F(y),x-y\rangle+\tau^2\|F(x)-F(y)\|^2\\
&\le(1-2\tau\mu+\tau^2L^2)\|x-y\|^2 .
\end{aligned}
$$
因为 $\mu\le L$，括号非负；所选步长使它小于 $1$。$T_\tau$ 把 $K$ 映到 $K$，且 $K$ 是完备度量空间，故压缩映射定理给出唯一不动点，命题 2.6 识别它为唯一变分不等式解。反复使用 $\|T_\tau x-T_\tau u\|\le q_\tau\|x-u\|$ 得首个误差界。再由
$$
\|x-u\|\le\|x-T_\tau x\|+\|T_\tau x-T_\tau u\|
\le \|x-T_\tau x\|+q_\tau\|x-u\|
$$
移项可得第二个误差界。它不需要预先知道 $u$，只用本次投影更新的位移来估计离解的距离。

**例题 2.9（有旋转分量的算子也能求解）。** 令 $J(x_1,x_2)=(-x_2,x_1)$，取 $K=\mathbb R_+^2$ 和
$$
F(x)=(I+J)x-(1,-1)^\top .
$$
对于任意向量 $d$，$\langle Jd,d\rangle=0$、$\|Jd\|=\|d\|$，所以 $\mu=1$、$L=\sqrt2$ 可用。$F$ 不是 $K$ 内部上的梯度场：其两个交叉偏导分别为 $-1$ 与 $1$，而若 $F$ 是梯度，$F$ 的光滑性会让势函数有相等的混合二阶偏导。尽管如此，$u=(1,0)$ 满足 $F(u)=(0,2)$，于是对所有 $v\in K$ 有 $\langle F(u),v-u\rangle=2v_2\ge0$，确为解。

取 $\tau=1/2$，从 $x_0=(0,0)$ 开始，由例题 2.4 的投影公式算出 $x_1=(1/2,0)$、$x_2=(3/4,0)$。事实上若 $x_k=(a_k,0)$ 且 $0\le a_k<1$，则投影前是 $((1+a_k)/2,-(1+a_k)/2)$，投影后第二分量为零，因此 $a_k=1-2^{-k}$。在这条轨迹上误差每次减半；定理给出的通用上界只保证至多缩成原来的 $1/\sqrt2$。两者不同，因为定理的界同时覆盖所有初值和所有满足同样常数的算子。

如果只知道 $\langle F(x)-F(y),x-y\rangle\ge0$，上一节的估计失去能压过 $\tau^2L^2$ 的负项。下一章将构造一个只有旋转、完全没有强单调性的例子，并解释为何多取一次算子值能修正单步投影的失败。

## 继续阅读

- Heinz H. Bauschke、Patrick L. Combettes，[Convex Analysis and Monotone Operator Theory in Hilbert Spaces](https://link.springer.com/book/10.1007/978-3-319-48311-5)，可继续读投影算子、法锥与单调算子分解。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（半空间投影）。** 给定非零 $a\in H$ 和 $b\in\mathbb R$，令 $K=\{x:\langle a,x\rangle\le b\}$。用式 (2.1) 推导 $P_Kz$ 的显式公式，再求 $F(x)=x-w$ 的变分不等式解，其中 $w\in H$ 已知。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（从一个不动点读出互补条件）。** 对 $K=\{v_i\ge\ell_i\}$ 和一般映射 $F:K\to\mathbb R^n$，把命题 2.6 的投影不动点逐坐标写开。证明它等价于 $u_i-\ell_i\ge0$、$F_i(u)\ge0$、$(u_i-\ell_i)F_i(u)=0$ 对每个 $i$ 成立。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（步长上界确有反例）。** 取 $K=\mathbb R^2$，$F(x)=\mu x+\sqrt{L^2-\mu^2}\,Jx$，其中 $J$ 如例题 2.9、$0<\mu\le L$。证明定理 2.8 的 $\mu,L$ 界都可取等，并算出单步线性更新的精确范数比。说明为何不能用相同的两项假设统一放宽步长上界 $2\mu/L^2$。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（算子改一点，解改多少）。** 设 $u$ 解 $\operatorname{VI}(K,F)$、$v$ 解 $\operatorname{VI}(K,G)$，其中 $F$ 为 $\mu$-强单调。不要求 $G$ 强单调。证明
$$
\|u-v\|\le\frac{\|F(v)-G(v)\|}{\mu}.
$$
再对常向量扰动 $G(x)=F(x)-d$ 说明右侧的系数 $1/\mu$ 可以取到。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（对称线性算子的步长可以更大）。** 设 $F(x)=Ax-b$，$A$ 为实对称正定矩阵，其最小和最大特征值为 $\mu,L$，$K$ 为任意非空闭凸集。证明投影迭代的 Lipschitz 常数至多为 $\max\{|1-\tau\mu|,|1-\tau L|\}$，并求使该上界最小的正步长。与定理 2.8 的充分上界比较。

</div>
