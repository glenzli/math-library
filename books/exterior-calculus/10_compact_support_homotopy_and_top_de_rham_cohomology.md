# 第十章　加上紧支集条件以后，为什么只剩一个顶次积分

在实轴上，给任何光滑函数找一个原函数并不难；若要求函数与原函数都在无穷远处消失，积分非零时就做不到。这个障碍在更高维也存在，却只留在顶次：紧支集的顶次形式是否恰当，最终只需检查一个积分。证明从一条坐标轴开始，每次积分时主动减去一份会在另一端留下常数的成分。

## 10.1 沿轴积分前，先减去整条轴的平均

记 $\Omega_c^j(M)$ 为紧支集的光滑 $j$ 形式；外微分不扩大支集，故可取其上同调 $H_c^j(M)$。先在 $\mathbb R^n=\mathbb R^{n-1}\times\mathbb R$ 写
$$
\omega=a(x,t)+\mathrm dt\wedge b(x,t),
$$
其中 $a,b$ 只含 $x$ 方向的微分，次数分别为 $j,j-1$。取 $\rho(t)$ 为紧支集光滑函数，$\int_\mathbb R\rho(t)\,\mathrm dt=1$。定义
$$
\Pi\omega=\int_{\mathbb R} b(x,t)\,\mathrm dt,\qquad
E\beta=\rho(t)\,\mathrm dt\wedge\beta(x),\qquad
K\omega(x,t)=\int_{-\infty}^t
       [b(x,s)-\rho(s)\Pi\omega(x)]\,\mathrm ds .
\tag{10.1}
$$
$\Pi,K$ 都降一次，$E$ 升一次。积分关于系数逐项进行。$K\omega$ 的横向支集被 $\omega$ 支集的横向投影控制；纵向在某个区间外也为零，因为被积式在整轴的积分为零。这一点依赖减去 $\rho\Pi\omega$；只沿半轴求原函数并不能保证紧支集。

**定理 10.1（欧氏空间的紧支集 Poincaré 引理）。** 映射 $\Pi,E$ 在上同调上互逆（次数相差一），且
$$
H_c^j(\mathbb R^n)=
\begin{cases}
\mathbb R,&j=n,\\
0,&j\ne n.
\end{cases}
$$
顶次上同调的同构由积分给出。

**证明。** 用 $d_x$ 记只沿 $x$ 作外微分。因 $d\omega=d_xa+\mathrm dt\wedge(\partial_t a-d_xb)$，而 $a$ 在两端消失，故 $\Pi d=-d_x\Pi$；同样 $dE=-Ed_x$，所以二者都给上同调映射。$\Pi E=1$，只需检查另一边相差一个同伦。由 (10.1) 有
$$
dK\omega=d_x K\omega+\mathrm dt\wedge(b-\rho\Pi\omega),\qquad
Kd\omega=a-d_xK\omega .
$$
第二式由对 $\partial_t a$ 沿轴积分给 $a$，其余项用 $\Pi d=-d_x\Pi$ 得出。因此 $dK+Kd=1-E\Pi$，证明互逆。归纳到 $\mathbb R^0$（一点）即得各次维数。顶次积分消灭所有紧支集的恰当形式（定理 7.5）；它并非零映射，因为可以选定向顶次的紧支集体积元且总积分为一。因此在唯一的一维顶次上给出所述同构。$\square$

## 10.2 把各张图里的单位积分搬到同一张图

**定理 10.2。** 若 $M$ 是连通、定向、无边界的光滑 $n$ 维流形，$n\ge1$，则
$$
H_c^n(M)\xrightarrow{\ [\omega]\mapsto\int_M\omega\ }\mathbb R
\tag{10.2}
$$
为同构。

**证明。** Stokes 定理使该映射良定，某张正定向坐标球中的单位积分紧支集形式表明它满射。为证单射，把紧支集顶次形式 $\omega$ 按第七章的有限配分拆为 $\sum_i\omega_i$，各项紧支撑在一张正定向坐标球 $U_i$。取同一球内的单位积分顶次形式 $\beta_i$。坐标球可辨认为 $\mathbb R^n$，故 $\omega_i-(\int\omega_i)\beta_i$ 由定理 10.1 是紧支集的恰当形式；把原像零延拓，可在整个 $M$ 中使用这条关系。

若两张坐标球相交，可在交集中选一个小正定向球及一个单位积分形式 $\beta$，其支集紧含于交集。$\beta_i-\beta$ 在自己那张球里有积分零，因此和零同类；另一张球上的单位积分形式也一样。任意两张坐标球可沿连接其中两点的路径取一个有限的球链，依次相交（连通流形局部道路连通，路径像紧）。所以所有 $\beta_i$ 与一个预先固定的单位积分形式 $\beta_0$ 代表同一类。于是 $[\omega]=(\sum_i\int\omega_i)[\beta_0]$，当 $\int\omega=0$ 时便为零。$\square$

这样，普通上同调可以不看见非紧空间的顶次体积，而紧支集上同调仍保留标准化的“总量”。下一章会用这个总量定义两张同维定向流形之间映射的次数。

## 练习

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 在 $\mathbb R$ 上给定紧支集一形式 $f(x)\mathrm dx$。不用归纳定理，直接求它有紧支集原函数的充要条件，并写出满足条件时的原函数。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 在 $\mathbb R^2$ 坐标 $(x,t)$ 上，设 $\omega=a(x,t)\mathrm dx+b(x,t)\mathrm dt$ 紧支集且闭。证明 $\Pi\omega=0$，直接写出一个紧支集的光滑函数 $u$ 使 $du=\omega$。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 若 $f(x),g(t)$ 都光滑紧支集，求 $f(x)g(t)\mathrm dx\wedge\mathrm dt$ 成为紧支集恰当形式的充要条件，并在两种积分为零的途径下分别给出原像。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 若 $M$ 是有限个连通定向无边界 $n$ 维流形的不交并，写出 $H_c^n(M)$。当至少有两个分量时，证明只给全部分量积分之和不够断言一个形式恰当。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 对开包含 $i:(0,1)\hookrightarrow\mathbb R$，举例说明 $i^*$ 不一定保紧支集。为什么反过来的零延拓对于 $(0,1)$ 上的紧支集形式却总可定义？

</div>
