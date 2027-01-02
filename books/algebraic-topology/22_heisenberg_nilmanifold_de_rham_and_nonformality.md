# 第二十二章　Heisenberg 幂零流形的 de Rham 上同调与非形式性

Heisenberg 幂零流形可表示为三维实空间关于一个离散群作用的商，并具有以二维环面为底空间的圆纤维束结构。本章从商空间的定义构造全局一形式，利用圆作用平均计算实 de Rham 上同调，证明两个一次类的杯积为零，同时构造不含零的三重 Massey 积，从而判定其非形式性。

## 22.1　Heisenberg 幂零流形及其不变形式

在 $\mathbb R^3$ 的坐标 $(x,y,z)$ 中，取变换
$$
T_{m,n,k}(x,y,z)=(x+m,y+n,z+k+my),
\qquad (m,n,k)\in\mathbb Z^3.
\tag{22.1}
$$
两个变换的复合在第三个参数上增加 $mn'$：
$$
T_{m,n,k}T_{m',n',k'}=T_{m+m',\,n+n',\,k+k'+mn'}.
$$
它们组成一个自由且恰当不连续的群作用。若某变换有固定点，比较前两个坐标即得 $m,n$ 为零，再比较第三个坐标知该变换必为恒等；若一个紧集与其像相交，$m,n$ 只能取有限多个值，因而 $k$ 也只有有限可能。先利用前两个坐标的整数平移将 $x,y$ 分别移入 $[0,1)$，再调整 $k$ 将所得 $z$ 移入 $[0,1)$，由此知闭单位立方体映满商空间，因而商空间紧，且不同的立方体内点互不属于同一轨道。商 $N$ 因此是光滑紧三维流形，称为 **Heisenberg 幂零流形**。

取定向形式 $\mathrm dx\wedge\mathrm dy\wedge\mathrm dz$，该形式在（22.1）下不变，而且在基本立方体的积分为 $1$。投影 $P:N\to\mathbb T^2$ 由 $(x,y)$ 模整数给出。竖直平移 $(x,y,z)\mapsto(x,y,z+s)$ 与所有识别交换，在商里周期为 $1$，且每一纤维恰是这个圆作用的一个轨道。在底空间局部坐标图内选取 $x,y$ 的实数代表，从而得到局部圆纤维坐标。

三个一形式
$$
\alpha=\mathrm dx,\qquad \beta=\mathrm dy,\qquad \eta=x\,\mathrm dy-\mathrm dz
$$
均可下降到 $N$：对于第三项，拉回后 $(x+m)\mathrm dy$ 多了 $m\mathrm dy$，而 $\mathrm d(z+k+my)$ 也增加相同项，故二者之差保持不变。它们满足
$$
\mathrm d\alpha=\mathrm d\beta=0,\qquad
\mathrm d\eta=\alpha\wedge\beta.
\tag{22.2}
$$
因此两个一次上同调类的乘积为零；其楔积并非恒等于零，而是 $\eta$ 的外微分。

## 22.2　圆作用平均与 de Rham 上同调

**引理 22.1（沿圆平均不改上同调）。** 对流形上的光滑周期为 $1$ 的圆作用 $\varphi_s$，圆作用不变微分形式的子复形到 de Rham 复形的包含映射，在上同调上诱导同构。

**证明。** 设生成向量场为 $Z$。Cartan 公式 $\mathcal L_Z=d\iota_Z+\iota_Zd$ 表明
$$
\varphi_s^*\omega-\omega
=d\int_0^s\varphi_u^*(\iota_Z\omega)\,\mathrm du+
\int_0^s\varphi_u^*(\iota_Z d\omega)\,\mathrm du .
$$
再对 $s$ 从 $0$ 到 $1$ 积分，得到平均 $\operatorname{Av}(\omega)=\int_0^1\varphi_s^*\omega\,\mathrm ds$ 与恒等链同伦。周期性说明平均所得形式为圆作用不变形式，所以每个上同调类均有圆作用不变的闭代表。若一个不变形式在全复形中为 $d\theta$，则对其原像作平均后得到 $d\operatorname{Av}(\theta)$，因此在不变子复形中亦为恰当形式。满射性与单射性均得证。$\square$

本例中 $\eta$ 沿圆纤维不变，并在向量场 $-\partial_z$ 上取值 $1$，故每个不变 $k$ 形式可唯一写成
$$
P^*\sigma+\eta\wedge P^*\tau,
\qquad \sigma\in\Omega^k(\mathbb T^2),\quad
\tau\in\Omega^{k-1}(\mathbb T^2).
\tag{22.3}
$$
具体地，对向量场 $-\partial_z$ 作内乘以确定 $\tau$：结果为水平且圆作用不变的形式，在局部纤维坐标中由底空间上的形式拉回。减去 $\eta\wedge P^*\tau$ 后余项同样为水平且圆作用不变的形式，因而是 $P^*\sigma$。记基面上的 $e=\mathrm dx\wedge\mathrm dy$，外微分公式为
$$
d(P^*\sigma+\eta\wedge P^*\tau)
=P^*(d\sigma+e\wedge\tau)-\eta\wedge P^*d\tau.
\tag{22.4}
$$
于是有一列逐次短正合的上链复形
$$
0\longrightarrow \Omega^\bullet(\mathbb T^2)
\xrightarrow{P^*}\Omega^\bullet(N)^{S^1}
\longrightarrow (\Omega^{\bullet-1}(\mathbb T^2),-d)
\longrightarrow0,
$$
其中到末项的映射提取（22.3）的 $\tau$。其连接同态把 $[\tau]$ 送到 $[e\wedge\tau]$：取提升 $\eta\wedge P^*\tau$ 后应用（22.4）。

**命题 22.2（这张流形的上同调）。** 其各次实 de Rham 上同调和生成代表为
$$
\begin{array}{c|c}
k&H^k_{\mathrm{dR}}(N)\text{ 的生成代表}\\
\hline
0&1\\
1&\alpha,\ \beta\\
2&\alpha\wedge\eta,\ \beta\wedge\eta\\
3&\alpha\wedge\beta\wedge\eta .
\end{array}
$$
由三个一阶微分形式 $\alpha,\beta,\eta$ 生成的外代数子复形嵌入 $\Omega^\bullet(N)$ 是 DGA 拟同构。

**证明。** 基面 $\mathbb T^2$ 的平移按两个坐标圆分别平均，由引理 22.1 可用常系数形式算其上同调；即 $1,\mathrm dx,\mathrm dy,e$ 四基元。长正合列在次数零给出常数；相应的连接同态 $H^0(\mathbb T^2)\xrightarrow{[e]\wedge-}H^2(\mathbb T^2)$ 是同构，因为 $[e]$ 生成基面的最高次。于是 $H^1(N)$ 来自底空间的两个一次生成元，而 $H^2(N)$ 经提取 $\tau$ 的映射同构于基面的 $H^1$（右边下一项 $H^3(\mathbb T^2)=0$）。$H^3(N)$ 同理对应基面的 $H^2$。这些类由表中给出的闭形式表示：（22.2）保证其闭性，通过（22.3）提取的系数依次为 $-\mathrm dx,-\mathrm dy,e$，分别构成相应空间的基。子复形则直接按（22.2）算出相同的上同调及代表，故其包含诱导同构。$\square$

上述计算利用圆作用平均和底空间常系数形式的上同调模型。更高维紧幂零流形用不变形式计算的普遍结果，可参看 [Nomizu 的原文](https://doi.org/10.2307/1969716)；这里未在本例中调用该一般定理。

## 22.3　非平凡 Massey 积及非形式性

由（22.2），$\alpha\wedge\alpha=0$ 而 $\alpha\wedge\beta=d\eta$。按前一章的约定，可取 $U=0,V=\eta$，得到
$$
\langle[\alpha],[\alpha],[\beta]\rangle=\{[\alpha\wedge\eta]\}.
$$
右端确为单元素集合，因为 $H^1(N)$ 由 $[\alpha],[\beta]$ 张成，且任意两个一次类相乘都为零，不定性（21.3）恰为零。$\alpha\wedge\eta$ 不是恰当形式：其与闭形式 $\beta$ 的楔积在 $N$ 上的积分为
$$
\int_N\alpha\wedge\eta\wedge\beta
=\int_N\mathrm dx\wedge\mathrm dy\wedge\mathrm dz=1.
$$
若它为恰当形式，则被积形式也是全局恰当形式，积分必由 Stokes 定理为零。故三重积不含零，$N$ 的实 de Rham 代数不形式。相比之下，三维环面的常系数形式构成零微分的 DGA 子复形，且其包含诱导上同调同构，因而三维环面是形式的。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**22.1** 求 $T_{m,n,k}$ 的逆元，验证 $T_{1,0,0}$ 与 $T_{0,1,0}$ 的交换子（按 $ABA^{-1}B^{-1}$）是 $T_{0,0,1}$。再直接核对 $\eta$ 的拉回不变。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2** 说明对任意全局闭一形式，在一条正向竖直纤维上的周期都是零，却有 $\int_{\rm fibre}\eta=-1$。提示：用上一题的交换子与 $\mathbb R^3$ 是普遍覆盖，或用命题 22.2。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3** 用命题 22.2 的基和本文取向，计算一次与二次上同调在顶次积分下的配对矩阵（行按 $\alpha,\beta$，列按 $\alpha\wedge\eta,\beta\wedge\eta$）。

</div>

<div data-mb-exercise="ch22-ex04">

**22.4** 将（22.1）中的 $my$ 改为 $\nu my$，其中 $\nu$ 是固定整数，并用 $\eta_\nu=\nu x\,\mathrm dy-\mathrm dz$。分别判断 $\nu\ne0$ 与 $\nu=0$ 时实 de Rham 代数是否形式。

</div>

<div data-mb-exercise="ch22-ex05">

**22.5** 令 $u=a\alpha+b\beta$、$v=c\alpha+e\beta$，其中 $a,b,c,e$ 为实数。求 $\langle[u],[u],[v]\rangle$，并判断何时它不含零。

</div>
