# 第八章　同面积下，圆盘为何最大化扭转刚度

同一块边界固定的材料，可以用最低振动频率来比较，也可以先不振动，在每一点施加同样的静态载荷，问总位移有多大。这两个问题都以零边界的梯度能量为出发点，却不是同一个极值：上一章比较谱值，本章比较固定载荷下的整体响应。在响应曲线上圈出高于同一高度的区域，流出该层边界的法向通量可以直接由层的面积算出。把这件事与等周不等式合起来，就能证明圆盘最优，而且不必事先知道非圆区域的精确解。

## 8.1 对同一载荷，比较整块区域的响应

设 $\Omega\subset\mathbb R^2$ 是非空、有界、连通的光滑开域（本章的比较不要求凸）。在实空间 $H_0^1(\Omega)$ 上定义 $u$ 为弱 Dirichlet 问题
$$
-\Delta u=1,\qquad u|_{\partial\Omega}=0
\tag{8.1}
$$
的解，即 $\int_\Omega\nabla u\cdot\nabla v=\int_\Omega v$ 对每个 $v\in H_0^1(\Omega)$ 成立。Poincaré 不等式使梯度范数与该空间的通常范数等价，右端由 Cauchy–Schwarz 有界，所以用 Hilbert 空间 Riesz 表示定理得到唯一解。对光滑边界，由标准的 Dirichlet 正则性，$u$ 可作为光滑至边界的函数使用。它非负（以负部为测试，即 $\int\nabla u\cdot\nabla u^-=-\int|\nabla u^-|^2$），又由 $-\Delta u=1$ 与最小值原理知在域内严格正。

**定义与命题 8.1（扭转刚度）。** 约定本书的量为
$$
\mathcal T(\Omega)=\int_\Omega u\,dx
=\int_\Omega|\nabla u|^2\,dx
=\max_{w\in H_0^1(\Omega)}\left(2\int_\Omega w\,dx-\int_\Omega|\nabla w|^2\,dx\right).
\tag{8.2}
$$
最大者唯一，为 $u$。在平面内，$\mathcal T(r\Omega)=r^4\mathcal T(\Omega)$（$r>0$），且若 $\Omega_1\subseteq\Omega_2$，则 $\mathcal T(\Omega_1)\le\mathcal T(\Omega_2)$。

**证明。** 以 $u$ 自身作测试即得前两个积分相等。对任意 $w$，写成 $u+(w-u)$，在最后一个泛函中展开平方，交叉项抵消，所差恰为 $-\|\nabla(w-u)\|_2^2$，故最大且唯一。缩放时，$u_r(x)=r^2u(x/r)$ 满足缩放后的方程，由唯一性它就是新解；积分换元再贡献 $r^2$。包含关系中，将 $\Omega_1$ 的比较函数零延拓到 $\Omega_2$，仍属于 $H_0^1(\Omega_2)$（由紧支光滑函数的密度），且泛函值不变；取两边最大即得。

有的记号将该量整体乘一个常数；以下所有常数均按式 (8.2) 约定。对于圆盘 $B_R$，直接解得 $u=(R^2-|x|^2)/4$，故 $\mathcal T(B_R)=\pi R^4/8$。注意这里最大化的是单位载荷的响应积分，不是把第六章最小化第一特征值的命题反过来读。

## 8.2 在每个高度都用一次等周不等式

写 $A=|\Omega|$、$U=\max_{\overline\Omega}u$、$m(t)=|\{u>t\}|$。与第六章相同，可以对 $0<t<U$ 的正则高度用余面积公式。这里 $u+|x|^2/4$ 是调和函数，故 $u$ 在域内实解析且非常数；第六章引理 6.2 对临界集和水平集零测性的论证可直接用于它。于是 $m$ 在 $[0,U]$ 上绝对连续，$m(0)=A$，$m(U)=0$，并且对几乎所有这样的 $t$，
$$
-m'(t)=\int_{\{u=t\}}|\nabla u|^{-1}\,ds .
\tag{8.3}
$$
与第一特征函数不同，由式 (8.1) 对 $\{u>t\}$ 积分并用散度定理，正则层还有精确的恒等式
$$
\int_{\{u=t\}}|\nabla u|\,ds=m(t).
\tag{8.4}
$$
符号来自该子域的外法向：从里面出去，$u$ 下降，故外法向导数为 $-|\nabla u|$。若水平集有多条连通分支或围住空洞，所有相应边界都计入两式。

**定理 8.2（平面的 Saint-Venant 不等式）。** 在上述假设下，
$$
\mathcal T(\Omega)\le \frac{A^2}{8\pi}=\mathcal T(B_{\sqrt{A/\pi}}).
\tag{8.5}
$$
等号当且仅当 $\Omega$ 是圆盘（允许平移）。

**证明。** 令 $L(t)$ 为水平边界总长。由第六章使用的等周不等式及 Cauchy–Schwarz，
$$
4\pi m(t)\le L(t)^2
\le\left(\int_{\{u=t\}}|\nabla u|\,ds\right)
   \left(\int_{\{u=t\}}\frac1{|\nabla u|}\,ds\right)
=m(t)(-m'(t)).
$$
对于内部正则高度，$m(t)>0$，故 $-m'(t)\ge4\pi$ 几乎处处。结合绝对连续性有 $m(t)\le A-4\pi t$，从而 $U\le A/(4\pi)$。由层积分和非负性，
$$
\mathcal T(\Omega)=\int_0^U m(t)\,dt
\le\int_0^{A/(4\pi)}(A-4\pi t)\,dt=\frac{A^2}{8\pi}.
$$
等号要求 $U=A/(4\pi)$ 且 $m$ 在整个区间等于直线（连续的非负差积分为零）。于是几乎处处，两级不等式均取等；等周取等判据说明几乎所有正则上层集是开圆盘。取一列这样的高度 $t_j\downarrow0$，圆盘嵌套，半径 $R_j\uparrow\sqrt{A/\pi}$。嵌套给圆心距离 $|c_j-c_k|\le R_k-R_j$（$k>j$），故圆心收敛到 $c$，它们的并为极限圆盘 $B(c,\sqrt{A/\pi})$。由于 $u$ 在整个域内正，该并即 $\Omega$。反过来圆盘的显式解给出等号。

## 8.3 一张椭圆上的显式比较

对椭圆 $\Omega=\{(x,y):x^2/a^2+y^2/b^2<1\}$（$a,b>0$），试取
$$
u=C(1-x^2/a^2-y^2/b^2),\qquad
C=\frac{a^2b^2}{2(a^2+b^2)} .
$$
它在边界为零、且 $-\Delta u=2C(a^{-2}+b^{-2})=1$，故就是扭转函数。用 $x=a\xi,y=b\eta$ 换元，对单位圆盘积分 $1-\xi^2-\eta^2$，得到
$$
\mathcal T(\Omega)=\frac{\pi a^3b^3}{4(a^2+b^2)},\qquad
\frac{\mathcal T(\Omega)}{\mathcal T(B_{\sqrt{ab}})}
=\frac{2ab}{a^2+b^2}.
\tag{8.6}
$$
因此等面积的椭圆越细长，总响应越小。这里不靠形状外观猜结论：椭圆内部的极大值也变小，积分则把整个响应曲线一并计入。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在一维区间 $(0,L)$ 解 $-u''=1$，两端为零。分别积分 $u$ 与 $|u'|^2$，验证两个值相等，并与平面的缩放幂次比较。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 若区域是有限个两两分离的圆盘之并，各自面积为 $A_j>0$，证明 $\mathcal T=\sum_j A_j^2/(8\pi)$。两只等面积圆盘之并的 $\mathcal T$ 是同总面积单个圆盘的几分之几？

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 对两个符合本章条件的区域 $\Omega_1\subset\Omega_2$，若 $\Omega_2\setminus\Omega_1$ 包含一个非空开球，证明 $\mathcal T(\Omega_1)<\mathcal T(\Omega_2)$。利用式 (8.2) 的等号条件，不直接比较两边的解。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 用第六章的 Rayleigh 商和 Cauchy–Schwarz 证明 $\mathcal T(\Omega)<|\Omega|/\lambda_1(\Omega)$。为什么这里是不等号严格成立？

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 对半径 $R$ 的圆盘，直接求 $m(t)$、水平边界长度及 $|\nabla u|$ 在该水平边界上的值，逐项核对式 (8.3)、式 (8.4) 与定理 8.2 的两个不等式是否都取等。

</div>
