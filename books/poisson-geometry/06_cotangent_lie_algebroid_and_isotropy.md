# 第六章　余切 Lie 代数丛与零速度方向

Hamilton 向量场把函数的微分送成速度，但两个不同的一形式可能给出同一个速度；在秩下降处，甚至有很多非零的一形式给出零速度。这些信息在切向量里已经丢失。把括号直接写在一形式上，可以保存这些方向，并且有办法比较：在一点都不给速度的两个方向，做括号以后仍在一点不给速度，但括号本身未必为零。

## 6.1　把 Hamilton 括号扩展到一形式

设 $(M,\pi)$ 为光滑 Poisson 流形，$\pi$ 是由括号给出的双向量场，即 $\pi(df,dg)=\{f,g\}$。记 $\rho=\pi^\sharp:T^*M\to TM$，约定
$$
\beta(\rho\alpha)=\pi(\alpha,\beta).
$$
于是 $\rho(df)=X_f$，仍沿用 $X_f(g)=\{f,g\}$，不改第一输入的符号。本文所有截面和向量场都取光滑的。

**定义 6.1（Lie 代数丛）。** 向量丛 $A\to M$ 配有一个称为锚的丛映射 $\rho:A\to TM$，以及截面空间上的实 Lie 括号 $[\cdot,\cdot]_A$。若对任意截面 $a,b$ 与光滑函数 $h$，
$$
[a,hb]_A=h[a,b]_A+(\rho(a)h)b,\qquad
\rho[a,b]_A=[\rho a,\rho b],
$$
则这些数据构成一个 Lie 代数丛。这里有 Lie 括号的是截面，不预设每个纤维都能独立取括号；锚控制了系数参与微分的方式。

在 $T^*M$ 上定义
$$
[\alpha,\beta]_\pi
=\mathcal L_{\rho\alpha}\beta-\mathcal L_{\rho\beta}\alpha
-d\!\bigl(\pi(\alpha,\beta)\bigr).
\tag{6.1}
$$
$\mathcal L$ 为 Lie 导数。前两项分别沿两份一形式给出的速度求导；最后一项的符号使这个运算在恰当形式上等于原函数括号的微分。

**定理 6.2（余切 Lie 代数丛）。** 式 (6.1) 与锚 $\rho=\pi^\sharp$ 使 $T^*M$ 成为 Lie 代数丛，且
$$
[df,dg]_\pi=d\{f,g\}.
\tag{6.2}
$$
给定锚并要求式 (6.2) 时，这个 Lie 代数丛括号唯一。

**证明。** 式 (6.1) 实双线性且反对称；因 $\mathcal L_{X_f}dg=d(X_f g)$，代入 $df,dg$ 得 $d\{f,g\}-d\{g,f\}-d\{f,g\}=d\{f,g\}$。对一般一形式，由 Lie 导数定义有 $\mathcal L_{hY}\alpha=h\mathcal L_Y\alpha+\alpha(Y)dh$，并有 $\mathcal L_X(h\beta)=h\mathcal L_X\beta+(Xh)\beta$。代入式 (6.1) 后，关于 $dh$ 的多余系数为 $-\alpha(\rho\beta)-\pi(\alpha,\beta)=0$，故
$$
[\alpha,h\beta]_\pi=h[\alpha,\beta]_\pi+(\rho\alpha\,h)\beta .
\tag{6.3}
$$

再检查锚相容性。由式 (6.3) 与向量场括号的乘积法则，差 $\rho[\alpha,\beta]_\pi-[\rho\alpha,\rho\beta]$ 对两个输入都是光滑函数线性的。因此只需在任一坐标图上用 $dx_i$ 逐对检查。更一般地对 $df,dg$，原来函数括号的 Jacobi 恒等式给
$$
[X_f,X_g]h=\{f,\{g,h\}\}-\{g,\{f,h\}\}
=\{\{f,g\},h\}=X_{\{f,g\}}h.
$$
与式 (6.2) 合起来，所需差为零。

最后检验 Jacobi。令 $J_\pi(\alpha,\beta,\gamma)$ 为一形式括号的循环 Jacobiator。将第三个输入换成 $h\gamma$，逐项按式 (6.3) 展开。混合的一次导数项相消，得到
$$
J_\pi(\alpha,\beta,h\gamma)-hJ_\pi(\alpha,\beta,\gamma)
=\bigl(\rho\alpha(\rho\beta\,h)-\rho\beta(\rho\alpha\,h)-\rho[\alpha,\beta]_\pi h\bigr)\gamma.
$$
具体地，第一、二项展开分别出现 $(\rho\alpha\,h)[\beta,\gamma]_\pi$ 与其相反数；另有 $(\rho\beta\,h)[\alpha,\gamma]_\pi$ 与 $(\rho\beta\,h)[\gamma,\alpha]_\pi$。三条未消失的导数恰为上式系数，已由锚相容性知其为零。循环交换给出其他两输入也都是光滑函数线性的。因此仍只需检查坐标微分；在恰当形式 $df,dg,dh$ 上，式 (6.2) 将 Jacobiator 化为原函数 Jacobiator 的微分，故为零。

若另有符合条件的括号，将其与式 (6.1) 作差，Leibniz 法则中的锚项自动抵消，故差对两个输入都是光滑函数线性的，只由坐标微分对上的值决定，而式 (6.2) 将这些值定死。这里可在小坐标图内计算：由 Leibniz 法则，若一个局部截面在一点附近恒为零，它在该点的括号值也为零（用一个在点附近为 $1$ 的截断函数分离该截面）。因而延拓坐标微分来计算不会引入选择。

## 6.2　在一点把零速度方向组成 Lie 代数

记 $\mathfrak g_p=\ker\rho_p\subseteq T_p^*M$。它是 $p$ 处不给速度的一形式方向，称为该点的**稳定 Lie 代数**，也称各向同性 Lie 代数。这个名字的依据是下面的构造。

**命题 6.3（稳定 Lie 括号）。** 对 $u,v\in\mathfrak g_p$，选任意局部一形式延拓 $\alpha,\beta$，定义
$$
[u,v]_p=[\alpha,\beta]_\pi(p).
$$
这个值不依赖延拓，仍在 $\mathfrak g_p$ 内，并满足 Lie 代数公理。若 $\pi(p)=0$，则 $\mathfrak g_p=T_p^*M$，并有
$$
[df(p),dg(p)]_p=d\{f,g\}(p).
\tag{6.4}
$$

**证明。** 若更换 $\alpha$，其差可在局部标架上写成 $\sum_i h_i e_i$，且 $h_i(p)=0$。由反对称性和式 (6.3)，$[h_i e_i,\beta]_\pi=h_i[e_i,\beta]_\pi-(\rho\beta\,h_i)e_i$；两项在 $p$ 都为零，后一项用到 $\rho\beta(p)=0$。同样可更换 $\beta$。两个在 $p$ 同时消失的向量场，其 Lie 括号也在 $p$ 消失（坐标公式中每项都有一个向量场的值乘另一份的一阶导数）。因而锚相容性说明所得括号在锚的核中。反对称性、双线性已显然；算纤维 Jacobiator 时可用 $[\alpha,\beta]_\pi$ 等作为中间括号的延拓，所以全局 Jacobi 直接给出点上的 Jacobi。若 $\pi(p)=0$，任何余向量都在核内，且每个余向量都可由某个函数的微分在点上实现；取这些恰当形式延拓即给式 (6.4)。

在正则开集，$\ker\rho$ 确实是一份向量子丛。由第二章的正则 Darboux–Casimir 坐标，核由横向微分 $dz_a$ 张成，且这些局部基元的括号为零。故这个区域内每个稳定 Lie 代数都是交换的。这不意味着核的所有截面都和任意一形式作括号为零：若把 $dz_a$ 乘上一个沿 Hamilton 方向变化的函数，式 (6.3) 仍会产生系数的导数。秩下降时，$\ker\rho_p$ 的维数可以跳跃，谈每点的 Lie 代数仍有意义，却不能不加条件就把它们拼成向量丛。

**例 6.4（零速度处有非交换括号）。** 在平面上取 $\{x,y\}=x$，即 $\pi=x\partial_x\wedge\partial_y$。这确是 Poisson 括号，因为在二维，Jacobiator 的坐标表达作为交错三导子只能为零。锚为 $\rho(dx)=x\partial_y$、$\rho(dy)=-x\partial_x$。在 $x\ne0$ 处，稳定 Lie 代数为零；在 $x=0$ 的每点，整个余切空间都是核，但
$$
[dx(p),dy(p)]_p=dx(p)\ne0 .
$$
因此参数平面在一整条直线上都给零速度，这并没有让一阶的括号结构一同消失。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 在例 6.4 的平面上，求 $[f\,dx,g\,dy]_\pi$，并在坐标中分别计算该括号的锚和 $[\rho(f\,dx),\rho(g\,dy)]$，核对符号。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 在 $\mathbb R^3$ 上给定 $\{x,y\}=1,\{x,z\}=\{y,z\}=0$。求 $\ker\rho$，计算 $[dx,f\,dz]_\pi$ 和 $[a\,dz,b\,dz]_\pi$。说明「每个稳定 Lie 代数交换」与「每份核截面都处于全体截面的中心」为何不同。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 对第一章三重积的 Poisson 括号，求原点与 $(r,0,0)$（$r\ne0$）处的稳定 Lie 代数。令 $C=|x|^2$，证明 $dC$ 与任意一形式截面的括号为零；这是否能推出原点的稳定 Lie 代数交换？

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 在 $\mathbb R^3$ 用反对称和乘积法则给出 $\{x,y\}=1,\{y,z\}=0,\{z,x\}=x$。这不是 Poisson 括号，但仍可按式 (6.1) 定义一形式上的运算。算出 $\rho[dx,dy]_\pi$ 与 $[\rho(dx),\rho(dy)]$，并用 $dx,dy,z\,dz$ 找一个非零的截面 Jacobiator。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 对第三章的 Lie–Poisson 结构，将一形式看成光滑映射 $a:\mathfrak g^*\to\mathfrak g$。从常值一形式的括号推出两份任意此类映射 $a,b$ 的括号公式，再用它识别 $\mu\in\mathfrak g^*$ 处的稳定 Lie 代数及其括号。

</div>
