# 第二十二章　一根拧起来的圆纤维，怎样留下一个非零三重积

把三维空间按三个整数方向作周期识别，最熟悉的结果是三维环面。但如果沿一个方向移一格时，还要按另一个坐标补上一点竖直位移，三个方向就不再是互相独立的周期。这个空间依然是一根圆纤维放在二维环面上，只是不能把每根纤维的相位全局对齐。本章从实际识别规则构造微分，证明这项扭转使两种一次测量的乘积变成边界，而由填法组成的三重积仍能测得到。

## 22.1　三个周期里只增加一种扭转

在 $\mathbb R^3$ 的坐标 $(x,y,z)$ 中，取变换
$$
T_{m,n,k}(x,y,z)=(x+m,y+n,z+k+my),
\qquad (m,n,k)\in\mathbb Z^3.
\tag{22.1}
$$
将两变换复合，第三个参数多加 $mn'$：
$$
T_{m,n,k}T_{m',n',k'}=T_{m+m',\,n+n',\,k+k'+mn'}.
$$
它们组成一个自由且恰当不连续的群作用。自由性由第一、第二个坐标迫使固定点的 $m,n$ 为零后再看第三个坐标得到；若一个紧集与其像相交，$m,n$ 先被范围限制，随后 $k$ 也只有有限可能。先通过这两个整数平移将 $x,y$ 各缩到 $[0,1)$，再调整 $k$ 将新 $z$ 缩到 $[0,1)$，说明商是紧的，且单位立方体内部没有两份同一轨道的点。商 $N$ 因此是光滑紧三维流形，称作 **Heisenberg 幂零流形**。

取向用 $\mathrm dx\wedge\mathrm dy\wedge\mathrm dz$，这个形式在（22.1）下不变，而且在基本立方体的积分为 $1$。投影 $P:N\to\mathbb T^2$ 由 $(x,y)$ 模整数给出。竖直平移 $(x,y,z)\mapsto(x,y,z+s)$ 与所有识别交换，在商里周期为 $1$，且每一纤维恰是这个圆作用的一个轨道。基面小坐标图内可先选定 $x,y$ 的实数代表，从而得到局部圆纤维坐标。

三个一形式
$$
\alpha=\mathrm dx,\qquad \beta=\mathrm dy,\qquad \eta=x\,\mathrm dy-\mathrm dz
$$
均可下降到 $N$：对于第三项，拉回时 $(x+m)\mathrm dy$ 多了 $m\mathrm dy$，而 $\mathrm d(z+k+my)$ 也多出同一项，正好相消。它们满足
$$
\mathrm d\alpha=\mathrm d\beta=0,\qquad
\mathrm d\eta=\alpha\wedge\beta.
\tag{22.2}
$$
所以两条一次测量的积在上同调中消失，并非它们的楔积处处为零，而是因为 $\eta$ 提供了一份原像。

## 22.2　为什么只用这三个形式也算得完

**引理 22.1（沿圆平均不改上同调）。** 对流形上的光滑周期为 $1$ 的圆作用 $\varphi_s$，圆作用不变的微分形式嵌入全部 de Rham 复形，在上同调上诱导同构。

**证明。** 设生成向量场为 $Z$。Cartan 公式 $\mathcal L_Z=d\iota_Z+\iota_Zd$ 表明
$$
\varphi_s^*\omega-\omega
=d\int_0^s\varphi_u^*(\iota_Z\omega)\,\mathrm du+
\int_0^s\varphi_u^*(\iota_Z d\omega)\,\mathrm du .
$$
再对 $s$ 从 $0$ 到 $1$ 积分，得到平均 $\operatorname{Av}(\omega)=\int_0^1\varphi_s^*\omega\,\mathrm ds$ 与恒等链同伦。周期性说明平均后的形式不变，所以每个闭类有不变代表。若某不变形式是全复形中 $d\theta$，则平均后仍等于 $d\operatorname{Av}(\theta)$，因此在不变部分中也恰当。两步给出同构。$\square$

本例中 $\eta$ 沿圆纤维不变，并在向量场 $-\partial_z$ 上取值 $1$，故每份不变 $k$ 形式可唯一写成
$$
P^*\sigma+\eta\wedge P^*\tau,
\qquad \sigma\in\Omega^k(\mathbb T^2),\quad
\tau\in\Omega^{k-1}(\mathbb T^2).
\tag{22.3}
$$
具体地，取与 $-\partial_z$ 的内积先读出 $\tau$：结果既不含竖直分量又沿圆不变，在局部纤维坐标里只依赖基面。减去 $\eta\wedge P^*\tau$ 后余项同样无竖直分量且不变，因而是 $P^*\sigma$。记基面上的 $e=\mathrm dx\wedge\mathrm dy$，微分算式是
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
其中末项箭头取（22.3）的 $\tau$。其连接同态把 $[\tau]$ 送到 $[e\wedge\tau]$：用 $\eta\wedge P^*\tau$ 提升，再施（22.4）。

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
由三形式 $\alpha,\beta,\eta$ 生成的外代数子复形嵌入 $\Omega^\bullet(N)$ 是 DGA 拟同构。

**证明。** 基面 $\mathbb T^2$ 的平移按两个坐标圆分别平均，由引理 22.1 可用常系数形式算其上同调；即 $1,\mathrm dx,\mathrm dy,e$ 四基元。长正合列在次数零给出常数；相邻的连接箭头 $H^0(\mathbb T^2)\xrightarrow{[e]\wedge-}H^2(\mathbb T^2)$ 是同构，因为 $[e]$ 生成基面的最高次。于是 $H^1(N)$ 来自基面的两条一次类，而 $H^2(N)$ 在取 $\tau$ 的箭头下同构到基面的 $H^1$（右边下一项 $H^3(\mathbb T^2)=0$）。$H^3(N)$ 同理对应基面的 $H^2$。这些类可由表中的闭形式实现：（22.2）给其闭性，通过（22.3）提取的系数依次为 $-\mathrm dx,-\mathrm dy,e$，在各对应空间都是基。子复形则直接按（22.2）算出同一份表，故其包含诱导同构。$\square$

这个计算只用了一个圆作用与基面常系数形式。更高维紧幂零流形用不变形式计算的普遍结果，可参看 [Nomizu 的原文](https://doi.org/10.2307/1969716)；这里没有调用一般定理来替代上述检查。

## 22.3　相乘为零，但是不能同时抹去填法

由（22.2），$\alpha\wedge\alpha=0$ 而 $\alpha\wedge\beta=d\eta$。按前一章的约定，可取 $U=0,V=\eta$，得到
$$
\langle[\alpha],[\alpha],[\beta]\rangle=\{[\alpha\wedge\eta]\}.
$$
这个等式确为单元素集合，因为 $H^1(N)$ 由 $[\alpha],[\beta]$ 张成，且任意两个一次类相乘都为零，不定性（21.3）恰为零。$\alpha\wedge\eta$ 并不恰当：它与闭形式 $\beta$ 的楔积在 $N$ 上积分
$$
\int_N\alpha\wedge\eta\wedge\beta
=\int_N\mathrm dx\wedge\mathrm dy\wedge\mathrm dz=1.
$$
如果它恰当，整个被积式是一个全局外微分，积分必由 Stokes 定理为零。故三重积不含零，$N$ 的实 de Rham 代数不形式。这和三维环面不同，后者的常系数形式已经是一个零微分的同上同调代数模型。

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
