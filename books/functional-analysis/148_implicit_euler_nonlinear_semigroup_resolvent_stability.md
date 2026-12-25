# 第一百四十八章 隐式 Euler 指数公式、非线性半群稳定性与能量耗散

上一章以 Yosida 常微分方程构造了极大单调演化的收缩半群。实际计算更常采用直接求预解的隐式 Euler 时间离散。本章通过图上的单调性证明离散插值与连续解的误差，并从强预解收敛推出半群在紧时间区间上的稳定性。对于凸次微分，还能保留离散能量下降及连续演化的不等式结构。

## 148.1 隐式时间步与统一离散速度

仍设 $A$ 为实 Hilbert 空间上的极大单调关系，$J_h=(I+hA)^{-1}$。固定步长 $h>0$、初值 $x\in D(A)$，令
$$
x_0=x,\quad x_{k+1}=J_h x_k,\quad
a_{k+1}=(x_k-x_{k+1})/h\in A x_{k+1}.
$$
虽然演化有时被称为近端运动，但这一定义只用极大单调预解，无需假定 $A$ 是次微分。取 $a_0\in A x$，令 $M=\|a_0\|$。对相邻图元素 $(x_{k+1},a_{k+1})$、$(x_k,a_k)$ 使用单调性，
$$
0\le\langle x_{k+1}-x_k,a_{k+1}-a_k\rangle
=-h\langle a_{k+1},a_{k+1}-a_k\rangle .
$$
因此 $\|a_{k+1}\|^2\le\langle a_{k+1},a_k\rangle\le\|a_{k+1}\|\|a_k\|$；若 $\|a_{k+1}\|=0$ 也自动。于是 $\|a_{k+1}\|\le\|a_k\|\le M$，与连续流的速度不增相呼应。

定义分段线性插值 $U_h$ 使 $U_h(kh)=x_k$，在 $t\in[kh,(k+1)h]$ 上
$$
U_h(t)=x_k-(t-kh)a_{k+1}.
$$
记分段常值图插值 $\overline U_h(t)=x_{k+1}$，$P_h(t)=a_{k+1}$（网格点的选择不影响几乎处处关系）。则 $U_h'=-P_h$ 几乎处处、$P_h\in A\overline U_h$，且
$$
\|U_h-\overline U_h\|\le hM,\qquad \|P_h\|\le M .
$$
所以 $U_h$ 是 $M$-Lipschitz 轨道，而真正图上的关系使用右端 $\overline U_h$ 而非线性插值本身。这个区别对误差估计是必要的。

## 148.2 连续解与离散指数公式

令 $u(t)=S(t)x$ 为第147章的强解、$p(t)=-u'(t)\in A u(t)$ 几乎处处。其速度 $\|p(t)\|\le M$。由于绝对连续性，
$$
\begin{aligned}
\frac12\frac d{dt}\|U_h-u\|^2
&=-\langle U_h-u,P_h-p\rangle\\
&=-\langle\overline U_h-u,P_h-p\rangle
-\langle U_h-\overline U_h,P_h-p\rangle\\
&\le2hM^2 .
\end{aligned}
$$
第一项由单调性非正，第二项由误差 $hM$ 和速度和 $2M$ 控制。初点相同，积分得到
$$
\boxed{\|U_h(t)-S(t)x\|\le2M\sqrt{ht}\quad(t\ge0).}
$$
在 $t=nh$ 即为预解迭代误差。特别给定 $t>0$、取 $h=t/n$，
$$
\|(J_{t/n})^n x-S(t)x\|\le2Mt/\sqrt n.
$$
故得到非线性指数公式
$$
\boxed{S(t)x=\lim_{n\to\infty}(I+(t/n)A)^{-n}x.}
$$
这里的负幂意为同一预解连续复合 $n$ 次，绝非把一个线性算子的幂取标量意义。公式在定义域初点上对于 $t\in[0,T]$ 一致成立，零时刻约定为恒等。

对一般 $x\in X=\overline{D(A)}$，取 $x_m\in D(A)$ 逼近。预解 $J_h$ 与连续半群均收缩，因此
$$
\|(J_{t/n})^nx-S(t)x\|
\le2\|x-x_m\|+\|(J_{t/n})^n x_m-S(t)x_m\|.
$$
先令 $m$ 足够大、再令 $n$ 足够大，得同样的紧时间一致极限。在一般初值下，这一证明不再给出依赖有限 $\|Ax\|$ 的数值 $n^{-1/2}$ 常数。固定 $h$ 的线性插值也可按相同方式扩展误差收敛性：插值是相邻两个收缩迭代值的凸组合，对初值仍收缩。

## 148.3 强预解收敛蕴涵半群稳定性

设 $A_j,A$ 都为同一实 Hilbert 空间上的极大单调关系，$J_h^j=(I+h A_j)^{-1}$、$J_h=(I+hA)^{-1}$。假设对每个 $h>0,z\in H$，
$$
J_h^j z\longrightarrow J_h z\quad\text{强收敛}.
$$
第145章已说明某个固定 $h$ 的强预解收敛可以推广至全部 $h$；本节直接以全部 $h$ 作为输入。设 $X_j=\overline{D(A_j)},X=\overline{D(A)}$，有 $x_j\in X_j,x\in X$ 且 $x_j\to x$。我们证明
$$
\boxed{\sup_{0\le t\le T}\|S_j(t)x_j-S(t)x\|\to0.}
$$
关键是对变化的算子选择具有统一速度的图恢复初点，而不是假定原给定初点都处于定义域内且导数范数有界。

首先设 $x\in D(A)$ 并取 $a\in Ax$。令 $y_j=J_1^j(x+a),\,b_j=x+a-y_j$。由 $J_1(x+a)=x$ 及强预解收敛，$y_j\to x,b_j\to a$，并且 $b_j\in A_j y_j$。故所有 $S_j(t)y_j$ 及对应 Euler 插值都有统一速度界 $M_0$，可取 $M_0\ge\|a\|,\sup_j\|b_j\|$。

固定任意步长 $h>0$，每个有限次数 $k$ 有
$$
(J_h^j)^k y_j\to J_h^k x .
$$
这是归纳使用预解收缩性和对固定输入的强收敛：若 $z_j\to z$，则 $\|J_h^j z_j-J_hz\|\le\|z_j-z\|+\|J_h^jz-J_hz\|\to0$。因此在 $[0,T]$ 上所需的有限个网格节点均强收敛，它们的分段线性插值 $U_h^j$ 到 $U_h$ 一致强收敛。由第2节统一误差界，
$$
\sup_{t\le T}\|S_j(t)y_j-S(t)x\|
\le 4M_0\sqrt{hT}+\sup_{t\le T}\|U_h^j(t)-U_h(t)\|.
$$
先令 $j\to\infty$，再令 $h\downarrow0$，右侧趋零。给定的初点 $x_j$ 可用 $y_j$ 比较，$\sup_t\|S_j(t)x_j-S_j(t)y_j\|\le\|x_j-y_j\|\to0$。

对任意 $x\in X$，取 $z_m\in D(A)$ 逼近 $x$，并从任一 $a_m\in Az_m$ 构造 $y_j^{(m)}=J_1^j(z_m+a_m)$，其趋向 $z_m$。对固定 $m$，已证明 $S_j(t)y_j^{(m)}\to S(t)z_m$ 一致于 $[0,T]$。由两半群收缩，
$$
\limsup_j\sup_{t\le T}\|S_j(t)x_j-S(t)x\|
\le2\|x-z_m\|\to0 .
$$
所以稳定性成立。此结果允许不同算子具有不同定义域闭包，但要求原始初点确实属于其各自半群的定义域。对于第146章 Mosco 收敛的凸函数族，次微分的强预解收敛已经建立，故此处给相应非线性梯度流的紧时间稳定性。

## 148.4 凸次微分情形的离散与连续耗散

特设 $A=\partial\phi$，$\phi:H\to(-\infty,+\infty]$ 为正常、下半连续、凸函数。对于 $x\in D(\partial\phi)$，由第141章，$J_hx$ 正是 $\phi(v)+\|v-x\|^2/(2h)$ 的唯一极小点。因 $a_{k+1}\in\partial\phi(x_{k+1})$，对任意有限 $\phi(v)$ 的比较点，次梯度不等式给
$$
\phi(x_{k+1})-\phi(v)\le\langle a_{k+1},x_{k+1}-v\rangle .
$$
乘 $h$，以 $ha_{k+1}=x_k-x_{k+1}$ 并展开平方，得离散演化变分不等式
$$
\frac12\|x_{k+1}-v\|^2-\frac12\|x_k-v\|^2
+\frac12\|x_{k+1}-x_k\|^2+h(\phi(x_{k+1})-\phi(v))\le0.
$$
专取 $v=x_k$，有更直接的耗散界
$$
\phi(x_{k+1})+h\|a_{k+1}\|^2\le\phi(x_k).
$$
累加到第 $n$ 步，
$$
\phi(x_n)+h\sum_{k=1}^n\|a_k\|^2\le\phi(x).
$$

对于连续强解 $u(t)=S(t)x$，$p(t)=-u'(t)\in\partial\phi(u(t))$ 几乎处处，故同一次梯度不等式使
$$
\boxed{\frac12\frac d{dt}\|u(t)-v\|^2+\phi(u(t))\le\phi(v)\quad\text{a.e. }t>0.}
$$
此即演化变分不等式。连续能量耗散也可直接由隐式步收敛证明：固定 $T>0$，取 $h=T/n$，$x_n\to u(T)$，线性插值 $U_h$ 在 $[0,T]$ 一致收敛。其速度 $-P_h$ 在 $L^2(0,T;H)$ 统一有界，每个弱收敛子列的极限由分布求导必为 $u'$。故取适当子列及使用范数的弱下半连续性，有
$$
\int_0^T\|u'(t)\|^2dt\le\liminf_{n\to\infty}h\sum_{k=1}^n\|a_k\|^2 .
$$
同时 $\phi(u(T))\le\liminf\phi(x_n)$；$\phi(x_n)$ 在有界紧收敛序列上不会向 $-\infty$ 逃逸（下半连续性和正常性），所以联合取下极限得
$$
\boxed{\phi(u(T))+\int_0^T\|u'(t)\|^2dt\le\phi(x).}
$$
这首先是精确的耗散不等式；若要建立处处可微或真实等号，可进一步证明凸函数沿绝对连续轨道的链式法则，此处不需要该附加结论。

例如 $A$ 为 $\mathbb R^d$ 上的单值对称正半定矩阵 $B$，$J_h=(I+hB)^{-1}$，连续流为 $e^{-tB}x$。沿任一本征值 $\beta\ge0$，指数公式化为 $(1+t\beta/n)^{-n}\to e^{-t\beta}$。但是上述论证完全未使用线性谱分解，因而也适用于上一章的非光滑多值关系以及变化的凸能量。

## 习题

<div data-mb-exercise="ch148-ex01">

证明隐式 Euler 步的离散速度不增，以及分段线性插值到实际图插值的误差界。

</div>
<div data-mb-exercise="ch148-ex02">

利用单调性证明隐式时间离散误差 $2M\sqrt{ht}$ 及指数公式，并推广至定义域闭包初值。

</div>
<div data-mb-exercise="ch148-ex03">

证明强预解收敛蕴涵相应收缩半群的紧时间一致收敛，明确恢复图初值的作用。

</div>
<div data-mb-exercise="ch148-ex04">

对凸次微分证明离散 EVI 与连续 EVI，并严格从离散耗散推出连续能量耗散不等式。

</div>
<div data-mb-exercise="ch148-ex05">

对 $A=\partial|x|$ 和对有限维对称正半定矩阵的线性情形，分别直接计算隐式迭代的指数公式，比较一般误差上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十八章)
