# 第一百三十八章　Beltrami 变形中的全纯体积形式

前面的变形构造同时控制 $\mu$ 的可积方程和 $\partial I_\Omega(\mu)=0$ 这一体积形式规范。但这个规范的几何意义是什么？这里将原全纯体积形式按 Beltrami 图像直接改写为新复结构的顶次形式，证明规范恰好保证它在新复结构下全纯。这个计算不仅给出变形后典范丛的非零截面，还将导出下一章的周期映射微分。

## 138.1　新 $(1,0)$ 形式的局部框架

在原全纯坐标 $z_1,\ldots,z_n$ 下，令 $\mu=\sum_{a,j}\mu^a_{\bar j}d\bar z_j\otimes\partial_{z_a}$。设图像分布 $L_\mu$ 与其共轭互补，定义
$$
                         \theta_a=dz_a-\sum_j\mu^a_{\bar j}d\bar z_j .
\tag{138.1}
$$
对 $D_{\bar j}=\partial_{\bar z_j}+\sum_b\mu^b_{\bar j}\partial_{z_b}$，直接有 $\theta_a(D_{\bar j})=0$。同时 $\theta_a(\partial_{z_b})=\delta_{ab}$。由于它们有 $n$ 个线性无关的元素，正好张成 $L_\mu$ 的零化子，也就是新复结构的 $(1,0)$ 余切丛。

这个构造与原全纯坐标选择相容：若 $z'=F(z)$ 为原全纯换图，则 $dz'=(DF)dz$；张量系数和反全纯形式的变换使 $\sum_k\mu'^{a}_{\bar k}d\bar z'_k=\sum_b(DF)_{ab}\sum_j\mu^b_{\bar j}d\bar z_j$，故 $\theta'=(DF)\theta$。所以用旧 $(1,0)$ 形式替换为对应新形式的线性映射可以全局定义，并延拓到其外代数上。

## 138.2　顶次形式的变换及非零性

设原典范丛有全局处处非零全纯截面 $\Omega$；在局部写 $\Omega=\rho(z) dz_1\wedge\cdots\wedge dz_n$，$\rho$ 全纯无零。定义
$$
                       \Omega_\mu=\rho(z)\,\theta_1\wedge\cdots\wedge\theta_n .
\tag{138.2}
$$
由于原换图下 $\rho'=\rho/(\det DF)$，而 $\theta'$ 楔积乘 $\det DF$，(138.2) 是全局定义的光滑（或者具有 $\mu$ 的相应有限正则性）微分 $n$ 形式。在新复结构下为 $(n,0)$ 型，且处处非零：例如在复化切空间的原向量场 $E_a=\partial_{z_a}$ 上的取值为 $\Omega_\mu(E_1,\ldots,E_n)=\rho\ne0$。

形式 (138.2) 也可用收缩算子理解。设
$$
                \iota_\mu=\sum_j d\bar z_j\wedge\iota_{\mu_{\bar j}},
                     \qquad \mu_{\bar j}=\sum_a\mu^a_{\bar j}E_a .
$$
它是总次数为零的外代数导子（因为 $d\bar z_j\wedge$ 与收缩各为奇次，从乘积法则的两个符号相消），使一个全纯方向形式转换一个次数的反全纯成分。它杀死原 $(0,1)$ 形式。因而在任意固定次数上幂零，且
$$
                           \Omega_\mu=e^{-\iota_\mu}\Omega .
\tag{138.3}
$$
验证可以从一形式做起：$e^{-\iota_\mu}dz_a=dz_a-\sum_j\mu^a_{\bar j}d\bar z_j=\theta_a$。零次导子的指数（有限和）保持楔积，这由乘积法则的二项式展开直接得到；它也不作用于函数，所以在顶次形式上得到 (138.2)。

## 138.3　体积形式规范等价于闭性

假设新图像满足 Maurer–Cartan 方程，并且 $\mu$ 正则性至少 $C^1$，于是 $[D_{\bar j},D_{\bar k}]=0$。我们直接计算 $d\Omega_\mu$（本节 $d$ 表示普通外微分）。在每一点 $D_{\bar j},E_a$ 组成复化切空间的基。对于 $n+1$ 个 $E_a$，交错性使 $(n+1)$ 形式的取值为零；若输入至少两个 $D_{\bar j}$，则普通外微分公式中的所有求导项均因剩下一个 $D$ 输入而为零，括号项也为零，因为只有当它正好合并两个 $D$ 时才可能消去两个这样的输入，而 $[D,D]=0$（即便仅落在 $L_\mu$ 内也足够）。故只需测试一个 $D$ 和全部 $n$ 个 $E$。

利用 $\Omega_\mu(D_{\bar j},\cdot,\ldots)=0$，$\Omega_\mu(E_1,\ldots,E_n)=\rho$，以及 $[D_{\bar j},E_a]=-\sum_b(\partial_{z_a}\mu^b_{\bar j})E_b$。外微分公式给
$$
\begin{aligned}
 (d\Omega_\mu)(D_{\bar j},E_1,\ldots,E_n)
 &=D_{\bar j}\rho
   -\sum_a\Omega_\mu(E_1,\ldots,[D_{\bar j},E_a],\ldots,E_n)\\
 &=\sum_a \mu^a_{\bar j}\partial_{z_a}\rho
           +\rho\sum_a\partial_{z_a}\mu^a_{\bar j}\\
 &=\sum_a\partial_{z_a}(\rho\,\mu^a_{\bar j}).
\end{aligned}
\tag{138.4}
$$
第一个等号的负号是将括号移回它所代替的 $E_a$ 槽位后得到的共同符号；第二个等号用 $\bar\partial\rho=0$ 以及不同槽位相同向量场时交错性使其取值为零。由第 135.1 节的公式 (135.2)，(138.4) 对每个 $j$ 为零，正好等价于 $\partial I_\Omega(\mu)=0$。这证明了在可积条件下
$$
                     d\Omega_\mu=0
                              \quad\Longleftrightarrow\quad
                            \partial I_\Omega(\mu)=0 .
\tag{138.5}
$$
既然新复结构可积，$\Omega_\mu$ 已为其 $(n,0)$ 型形式；$\partial_{\mathrm{new}}\Omega_\mu=0$ 仅由顶次型别得到，故 $d\Omega_\mu=0$ 等价于 $\bar\partial_{\mathrm{new}}\Omega_\mu=0$，也就是新全纯结构上的全纯体积形式。

## 138.4　应用于无障碍全纯族

第 137 章构造的实际小变形逐参数满足 $\partial I_\Omega(\mu(h))=0$，因为各阶系数均满足规范而取极限在 Sobolev 空间中连续。于是 (138.5) 提供每个新复结构上的全局全纯非零 $\Omega_{\mu(h)}$，所以典范丛仍全纯平凡。而且 (138.2) 是 $\mu$ 的至多 $n$ 次有限多项式，故随参数 $h$ 全纯依赖于固定底层流形上相应 Sobolev 形式空间。

这个结论也可在全纯族的总空间写成相对全纯顶次形式。使用第 137.4 节的总空间新复结构，(138.1) 杀底空间的新 $(0,1)$ 方向，且因不含参数微分，亦杀 $\partial_{\bar h_j}$，故 (138.2) 是总空间上的 $(n,0)$ 形式。相对全纯顶次形式是模去含全纯参数微分 $dh_j$ 的项之后的顶次形式；要检验其相对 $\bar\partial$ 为零，只需用一个总空间 $(0,1)$ 向量和 $n$ 个垂直方向测试外微分。在底空间反全纯方向，这由 (138.5) 成立；对参数反全纯方向，$[\partial_{\bar h_j},E_a]=0$ 且 $\partial_{\bar h_j}\Omega_\mu(E_1,\ldots,E_n)=0$，故测试值为零。这里使用固定光滑底层流形上的垂直框架 $E_a$；将它们换为新纯型垂直向量只差新 $(0,1)$ 分量，因 $\Omega_\mu$ 为 $(n,0)$ 型且型别可积，其外微分不会含两个 $(0,1)$ 输入的非零项。于是 (138.2) 定义相对全纯顶次形式。注意总空间外微分中含 $dh_j$ 的项一般并不为零（$\mu$ 可能有非零的全纯参数导数），所以不宣称 (138.2) 是总空间全纯绝对 $n$ 形式或总空间闭形式。

特别地，对任意单参数切线方向 $\dot\mu(0)=\alpha$，由 (138.3) 得
$$
                             \dot\Omega_\mu(0)=-I_\Omega(\alpha).
\tag{138.6}
$$
右端是普通 $(n-1,1)$ 型形式，因规范与一阶可积性分别有 $\partial I_\Omega(\alpha)=\bar\partial I_\Omega(\alpha)=0$，故 de Rham 闭。这一简单的一阶公式是周期映射微分的直接来源。

## 习题

<div data-mb-exercise="ch138-ex01">

**练习 138.1。** 对 $n=2$、$\mu^1_{\bar1}=a,\mu^2_{\bar2}=b$，其它系数为零，且 $\Omega=dz_1\wedge dz_2$，完整展开 $\Omega_\mu$ 的各原型别分量。

</div>

<div data-mb-exercise="ch138-ex02">

**练习 138.2。** 在 $\mathbb C^2$ 上取 $\Omega=dz_1\wedge dz_2$，设 $\mu^1_{\bar1}=\varepsilon z_1$，其它系数全零，在小邻域上取 $\varepsilon\ne0$ 小到图像非退化。判断可积性、体积规范是否成立，并直接求 $d\Omega_\mu$。

</div>

<div data-mb-exercise="ch138-ex03">

**练习 138.3。** 同前题但令 $\mu^1_{\bar1}=\varepsilon z_2$，再计算可积性与 $d\Omega_\mu$，比较两个例子的差异。

</div>

<div data-mb-exercise="ch138-ex04">

**练习 138.4。** 在 $g$ 维复环面上取常系数矩阵 $M$，$\Omega=dz_1\wedge\cdots\wedge dz_g$。证明 (138.2) 正好等于新坐标 $w=z-M\bar z$ 的标准顶次形式，并验证它在新格平移下不变。

</div>

<div data-mb-exercise="ch138-ex05">

**练习 138.5。** 设 $\mu(t)=t\alpha+t^2\beta+O(t^3)$，由 (138.3) 求 $\Omega_\mu$ 的一、二次项及其原型别。说明若 $\mu(t)$ 为满足规范的可积族，这些系数为何 de Rham 闭。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十八章)
