# 第一百五十四章 弱单调关系的全隐式预解与非线性指数公式

上一章对 $B$ 采用显式离散，各步仅需计算 $A$ 的预解。若也对 $B$ 采用隐式离散，则需研究和关系 $C=A+B$。由于 $B$ 可能非单调，$C$ 未必为极大单调关系，但适当的线性平移可使其成为极大单调关系。由此建立全隐式预解的稳定性以及与扰动半群相联系的非线性指数公式。

## 154.1 弱单调性与平移关系的极大单调性

沿用此前设定：$A$ 极大单调、$X=\overline{D(A)}$、$B:X\to H$ 为 $L$-Lipschitz 映射。定义关系 $C=A+B$，当 $x\in D(A)$ 时 $Cx=Ax+B(x)$，其定义域仍为 $D(A)$。对任意 $c\in Cx,d\in Cy$，

$$
\langle c-d,x-y\rangle\ge -L\|x-y\|^2,
$$

由 $A$ 单调及 $\langle B(x)-B(y),x-y\rangle\ge-L\|x-y\|^2$ 得上述不等式。因而对所有图点有 $\langle(c+Lx)-(d+Ly),x-y\rangle\ge0$，即 $C+LI$ 单调。满足此下界的关系通常称为 $L$-弱单调关系（hypomonotone）；本章所用的“拟单调”专指此下界条件，而非变分不等式理论中另有所指的 quasimonotonicity。

**定理（位移后的极大单调性）。** $C+LI$ 是极大单调关系。

**证明。** 对任意 $\lambda>0$、$z\in H$，求解 $z\in y+\lambda(C+LI)y$，等价于

$$
y=J_\gamma^A\left(\frac{z}{1+\lambda L}-\gamma B(y)\right),
\qquad \gamma=\frac{\lambda}{1+\lambda L}.
$$

右端定义了从 $X$ 到 $D(A)\subset X$ 的映射，由 $J_\gamma^A$ 的非扩张性，其 Lipschitz 常数至多 $\gamma L=\lambda L/(1+\lambda L)<1$。由于 $X$ 为闭集，故完备，Banach 不动点定理保证存在唯一的 $y\in X$，由不动点方程知该点属于 $D(A)$。$z$ 任意，故 $I+\lambda(C+LI)$ 满射于 $H$。结合单调性和第139章 Minty 判据，$C+LI$ 极大单调。证毕。

上述论证不要求 $B$ 定义在整个 $H$ 上；不动点迭代仅在预解值域闭包 $X$ 内计算 $B$。若已知 $B$ 单调，则 $C$ 本身单调，由下节的小步长满射性及 Minty 判据可推出 $C$ 本身极大单调。

## 154.2 全隐式预解的适定性与稳定性

对 $h>0$ 且 $hL<1$（若 $L=0$ 则任意 $h>0$），定义

$$
J_h^C z=(I+hC)^{-1}z.
$$

该预解定义于整个 $H$ 且为单值。事实上，由预解方程等价得到 $y=J_h^A(z-hB(y))$；右端映射由 $X$ 取值于 $D(A)\subset X$，且收缩常数不超过 $hL<1$。由 Banach 不动点定理，任意 $z\in H$ 均具有唯一的预解值，且该值属于 $D(A)$。此时不需要假设未平移的关系 $C$ 单调。

若 $y=J_h^C z$、$v=J_h^C w$，则 $(z-y)/h\in Cy$、$(w-v)/h\in Cv$。由拟单调性得

$$
\langle z-w,y-v\rangle\ge(1-hL)\|y-v\|^2 .
$$

所以

$$
\|J_h^C z-J_h^C w\|\le\frac1{1-hL}\|z-w\|.
$$

若 $C$ 本身满足 $\alpha$-强单调不等式（$\alpha>0$；$\alpha=0$ 即普通单调。例如 $B$ 在 $X$ 上满足该不等式），改用 $\langle c-d,y-v\rangle\ge\alpha\|y-v\|^2$，则上述常数改善为 $1/(1+h\alpha)$。此时 $C$ 由单调性与小步长满射已极大单调，因此任意 $h>0$ 都有预解，改善后的界也适用于任意 $h$。

定义全隐式离散格式

$$
x_{j+1}=J_h^C x_j,\qquad (x_j-x_{j+1})/h\in Cx_{j+1}.
$$

若 $0\in Cx_*$，则 $J_h^C x_*=x_*$，反之亦然。特别地，当 $\alpha>0$ 且 $C$ 为 $\alpha$-强单调关系时，上一段证明 $J_h^C$ 为 $H$ 上收缩常数不超过 $(1+h\alpha)^{-1}<1$ 的映射，对任意 $h>0$ 应用 Banach 不动点定理即知存在唯一零点 $x_*\in D(A)$。逐步应用收缩估计得 $\|x_j-x_*\|\le(1+h\alpha)^{-j}\|x_0-x_*\|$。该估计对应固定步长的平衡点迭代，与固定传播时间并令步长趋零的指数公式不同。

## 154.3 全隐式离散速度与连续极限

设 $0<h\le1$、$hL\le1/2$，初值 $x\in D(A)$，取 $c_0\in Cx$。因为 $J_h^C(x+h c_0)=x$，首步位移满足 $\|x_1-x_0\|\le h\|c_0\|/(1-hL)$。逐步应用预解的 Lipschitz 估计，得到

$$
\frac{\|x_{j+1}-x_j\|}{h}\le (1-hL)^{-(j+1)}\|c_0\|.
$$

对 $0\le hL\le1/2$，由 $-\log(1-hL)=\int_0^{hL}(1-s)^{-1}ds\le2hL$，故 $(1-hL)^{-(j+1)}\le e^{2L(j+1)h}$。当 $jh\le T$、$0<h\le1$ 时有 $(j+1)h\le T+1$，因此相应离散速度的统一范数界为

$$
M_T=e^{2L(T+1)}\|c_0\|.
$$

记分段线性插值 $U_h$、精确轨道 $u=P(\cdot)x$。由第152章的强解定理，可写为 $u'=-c(t)$、$c(t)\in Cu(t)$ 几乎处处，$c$ 具有统一本质范数上界 $K_T$。对离散轨道取 $c_{j+1}=(x_j-x_{j+1})/h\in Cx_{j+1}$，其范数不超过 $M_T$。

**定理（全隐式连续逼近）。** 对任意固定 $T>0$ 和定义域初值 $x\in D(A)$，全隐式插值满足

$$
\sup_{0\le t\le T}\|U_h(t)-P(t)x\|\le C_T\sqrt h
$$

其中 $C_T$ 与满足上述步长限制的 $h$ 无关。

**证明。** 记 $e=U_h-u$、$E=\|e\|^2$。在第 $j$ 个子区间，

$$
\tfrac12 E'=-\langle x_{j+1}-u,c_{j+1}-c\rangle-\langle U_h-x_{j+1},c_{j+1}-c\rangle .
$$

第一项由拟单调性知不超过 $L\|x_{j+1}-u\|^2$；第二项不超过 $hM_T(M_T+K_T)$。再利用 $\|x_{j+1}-u\|^2\le2E+2h^2M_T^2$ 得

$$
E'\le4LE+4Lh^2M_T^2+2hM_T(M_T+K_T).
$$

由 $E(0)=0$ 及 Gronwall 不等式得

$$
E(t)\le Te^{4LT}[4Lh^2M_T^2+2hM_T(M_T+K_T)]
\le C_T^2 h.
$$

两端开平方即得误差估计。与上一章的估计相比，此处通过拟单调性统一估计全部关系值，无需单独控制显式 $B$ 的时间离散滞后项。证明不假设 $C$ 极大单调，也不需要把真实流视为未位移的极大单调半群。

## 154.4 一般初值与指数公式

两组全隐式网格初值的距离稳定性由预解界给：令 $0<h\le1$ 且 $hL\le1/2$，在 $0\le jh\le T+1$ 内，

$$
\|x_j-y_j\|\le(1-hL)^{-j}\|x-y\|\le e^{2L(T+1)}\|x-y\|.
$$

若 $t\in[jh,(j+1)h]$，两分段线性插值之差为相邻两节点误差的凸组合，故在 $[0,T]$ 上保持相同的统一界。对任意 $x\in X$、$y\in D(A)$，三角不等式给 $\sup_{0\le t\le T}\|U_h(t;x)-P(t)x\|\le(e^{2L(T+1)}+e^{LT})\|x-y\|+C_T(y)\sqrt h$。固定 $y$ 令 $h\downarrow0$，再令 $y\to x$，得到全部闭包初值下的一致范数收敛。特别地，取 $t>0$、$h=t/n$，令 $n$ 足够大使 $0<h\le1$ 且 $hL\le1/2$，则

$$
\boxed{P(t)x=\lim_{n\to\infty}(J_{t/n}^C)^n x,\qquad x\in X.}
$$

上式在 $t=0$ 时约定迭代复合为恒等映射。进一步，对定义域初值 $x$，令 $n$ 足够大使 $T/n\le1$ 且 $TL/n\le1/2$，由154.3节有 $\sup_{0<t\le T}\|(J_{t/n}^C)^n x-P(t)x\|\le C_T\sqrt{T/n}$；对一般初值再由上述统一稳定性和稠密性推广。因此全隐式非线性指数公式在每个有限时间区间上一致成立，与隐显指数公式和冻结漂移极限均确定同一半群。

作为数值实现，全隐式法每步需解 $y=J_h^A(x-hB(y))$ 的固定点。若从任意 $y_0\in X$ 开始，迭代 $y_{\ell+1}=J_h^A(x-h B(y_\ell))$，令 $q=hL<1$（$q=0$ 时一步即为精确固定点），Banach 估计给

$$
\|y_\ell-y\|\le\frac{q^\ell}{1-q}\|y_1-y_0\|.
$$

因而每步内部误差可单独认证。若只执行有限次内部迭代得到近似 $\tilde x_{j+1}\in X$（从 $X$ 内起步即始终合法），写 $\|\tilde x_{j+1}-J_h^C\tilde x_j\|\le\epsilon_j$，则比较精确全隐式网格给

$$
\|\tilde x_j-x_j\|\le\sum_{i=0}^{j-1}(1-hL)^{-(j-1-i)}\epsilon_i
\le e^{2L(T+1)}\sum_{i<j}\epsilon_i
$$

此处假设相同初值且 $0<h\le1$、$hL\le1/2$、$jh\le T+1$，从而每个因子 $(1-hL)^{-m}$（$m\ge0$、$mh\le T+1$）不超过 $e^{2L(T+1)}$。若希望保持图初值下的 $O(\sqrt h)$ 全局误差阶，只需在 $O(1/h)$ 步中使内部误差之和为 $O(\sqrt h)$；例如 $\epsilon_i\le Dh^{3/2}$。此条件是充分条件，并非每种带符号的误差序列的必要条件。

## 习题

<div data-mb-exercise="ch154-ex01">

由拟单调性证明 $C+LI$ 单调，并推导平移关系的预解不动点方程及其收缩常数。

</div>

<div data-mb-exercise="ch154-ex02">

证明全隐式预解的 Lipschitz 常数的上界为 $(1-hL)^{-1}$；若 $C$ 为强单调关系，常数为 $\alpha>0$，推导上界 $(1+h\alpha)^{-1}$。

</div>

<div data-mb-exercise="ch154-ex03">

对 $A=0,B(x)=-Lx$，在 $hL<1$ 时求出 $J_h^C$，证明其 Lipschitz 上界可以达到，并验证指数公式。

</div>

<div data-mb-exercise="ch154-ex04">

给出第3节平方误差的拟单调性估计和插值误差估计，证明 $E'\le4LE+4Lh^2M_T^2+2hM_T(M_T+K_T)$。

</div>

<div data-mb-exercise="ch154-ex05">

设 $hL\le1/2$，初值相同，每步全隐式内部误差至多 $Dh^{3/2}$。证明在固定时间区间内单步求解误差导致的累积节点偏差为 $O(\sqrt h)$，并说明为什么不能直接采用与步长无关的固定绝对误差界。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十四章)
