# 第二十章　同一份微分形式怎样既能求变化，也能求能量

外微分能告诉我们环流怎样变成通量，但单有外微分并没有规定哪两个方向互相垂直，也还不能问一份场的平方能量有多大。度量补上这层信息后，一个方向的体积元可以换成正交补的体积元。这个换法决定了外微分的伴随，从而可以区分「没有外微分」和「在能量意义下也没有散逸的剩余部分」。

## 20.1　用互补的方向装满一个定向体积元

设 $M$ 是定向 $n$ 维 Riemann 流形，$\theta^1,\ldots,\theta^n$ 是局部正定向的正交单位余标架。对递增多重指标 $I$，记 $\theta^I$ 为相应楔积；同阶这些楔积是内积的正交规范基。体积形式为 $\operatorname{vol}_g=\theta^1\wedge\cdots\wedge\theta^n$。**Hodge 星算子** $\star:\Lambda^k T^*M\to\Lambda^{n-k}T^*M$ 由
$$
\alpha\wedge\star\beta
=\langle\alpha,\beta\rangle_g\operatorname{vol}_g
\qquad(\alpha,\beta\text{ 同为 }k\text{ 阶})
\tag{20.1}
$$
确定。具体地，若 $I^c$ 为按递增次序写出的补指标，$\star\theta^I=\varepsilon(I,I^c)\theta^{I^c}$，其中 $\varepsilon$ 是将 $(I,I^c)$ 排成 $(1,\ldots,n)$ 的置换符号。

**命题 20.1（良定义与星算两次的符号）。** (20.1) 唯一确定光滑的等距算子，且在 $k$ 阶形式上满足 $\star\star=(-1)^{k(n-k)}I$。

**证明。** 上述基元公式直接满足 (20.1)：只能由相同的 $I$ 与其补指数组合填满全部方向，排出的符号被 $\varepsilon(I,I^c)$ 抵消。若某个 $(n-k)$ 阶形式楔乘每个 $k$ 阶形式都为零，取每个补指标的楔积测试，就知它的所有坐标为零；故 (20.1) 唯一确定算子，与标架选择无关。基元公式是带符号的基置换，故等距，在光滑局部正交标架中也显然光滑。第二次作星时交换了两组长度 $k,n-k$ 的方向，所需交换次数为 $k(n-k)$，由此得到平方符号。

## 20.2　分部积分留下的不是第二个外微分

对实光滑形式用 $(\alpha,\beta)_{L^2}=\int_M\langle\alpha,\beta\rangle_g\,\operatorname{vol}_g$。定义 $k$ 阶的**余微分**
$$
\delta\alpha=(-1)^{n(k+1)+1}\star d\star\alpha
\quad(k\ge1),\qquad \delta\alpha=0\quad(k=0).
\tag{20.2}
$$
它降低阶数，与外微分的方向相反。

**命题 20.2（伴随关系与边界项）。** 对紧支撑的光滑 $(k-1)$ 阶 $\beta$ 和 $k$ 阶 $\alpha$，有
$$
(d\beta,\alpha)_{L^2}
=(\beta,\delta\alpha)_{L^2}
+\int_{\partial M}\iota^*(\beta\wedge\star\alpha),
\tag{20.3}
$$
其中 $\iota:\partial M\to M$ 为嵌入，边界采用外法向约定。若没有边界，或测试支撑不交边界，最后一项为零。并且 $\delta^2=0$。

**证明。** [Stokes 定理](07_oriented_integration_and_stokes_theorem.md)应用于 $\beta\wedge\star\alpha$，结合分次乘积法则，给
$$
\int_M d\beta\wedge\star\alpha
=\int_{\partial M}\iota^*(\beta\wedge\star\alpha)+(-1)^k\int_M\beta\wedge d\star\alpha .
$$
由命题 20.1 和 (20.2) 可算 $\star\delta\alpha=(-1)^k d\star\alpha$：星第二次作用的阶数是 $n-k+1$，两个符号的指数之和与 $k$ 同奇偶。代回 (20.1) 就得到 (20.3)。再算 $\delta$ 两次，夹在两个 $d$ 之间的两次星只给常数符号，因 $d^2=0$，所以 $\delta^2=0$；低阶情形也由零约定直接成立。

**推论 20.3（调和形式的能量判据）。** 在紧且无边界的 $M$ 上，令 $\Delta=d\delta+\delta d$。对光滑形式 $\omega$，
$$
(\Delta\omega,\omega)_{L^2}=\|d\omega\|_{L^2}^2+\|\delta\omega\|_{L^2}^2.
\tag{20.4}
$$
所以 $\Delta\omega=0$ 当且仅当 $d\omega=\delta\omega=0$。如果这样的 $\omega$ 还是恰当形式，则 $\omega=0$。

**证明。** 对两项分别使用 (20.3) 且无边界项，就有 (20.4)。若 $\Delta\omega=0$，右端非负且总和为零，两个光滑形式都恒为零；反向由定义。若 $\omega=d\beta$，则 $\|\omega\|^2=(d\beta,\omega)=(\beta,\delta\omega)=0$。它说明一个 de Rham 类中至多有一个调和代表，但尚未证明每个类都有代表。

## 20.3　欧氏坐标里，形式的 Laplace 算子逐系数作用

设 $e_j=\partial_{x_j}$，令 $\varepsilon_j\omega=dx^j\wedge\omega$、$\iota_j\omega=\iota_{e_j}\omega$。在平直欧氏度量下，
$$
d=\sum_j\varepsilon_j\partial_j,\qquad
\delta=-\sum_j\iota_j\partial_j,\qquad
\Delta=-\sum_j\partial_j^2.
\tag{20.5}
$$
第一式是外微分的坐标定义。第二式可用紧支撑测试验证：在标准楔积基中 $\varepsilon_j$ 的伴随是 $\iota_j$（插入或删去一个位置，符号相同），而 $\partial_j$ 的积分伴随是 $-\partial_j$。这给出了与 (20.3) 相同的伴随，故算子相同。最后，由
$$
\iota_i(dx^j\wedge\omega)=\mathbf1_{\{i=j\}}\omega-dx^j\wedge\iota_i\omega
$$
得 $\iota_i\varepsilon_j+\varepsilon_j\iota_i=\mathbf1_{\{i=j\}}I$，在 $d\delta+\delta d$ 中合并交叉项即得最后一式。这个正号能量对应标量的负 Laplacian；在变动度量下，不能把 (20.5) 原样作为所有坐标中的公式。下一章选平直环面，利用恰好保留下来的恒系数结构完成整个分解。

## 习题

<div data-mb-exercise="ch20-ex01">

**习题 20.1。** 在带标准度量和 $dx\wedge dy\wedge dz$ 定向的 $\mathbb R^3$ 中计算 $\star dx$、$\star(dx\wedge dz)$。若反转定向，$\star$ 与 $\delta$ 各如何变化？

</div>

<div data-mb-exercise="ch20-ex02">

**习题 20.2。** 在平面上取度量 $a^2dx^2+b^2dy^2$（$a,b>0$ 固定），取 $dx\wedge dy$ 定向。求 $\star dx,\star dy,\star(dx\wedge dy)$，再计算 $\delta(P\,dx+Q\,dy)$。

</div>

<div data-mb-exercise="ch20-ex03">

**习题 20.3。** 对标准定向区间 $[0,1]$，用 (20.3) 验证零阶函数 $f$ 与一阶形式 $g\,dx$ 的分部积分边界项，说明左端点为何带负号。

</div>

<div data-mb-exercise="ch20-ex04">

**习题 20.4。** 证明紧、连通、无边界 $M$ 的光滑调和零阶形式恰是常数形式。不要用最大值原理。

</div>

<div data-mb-exercise="ch20-ex05">

**习题 20.5。** 在整条实轴上给出一个不为零、却同时恰当且调和的一阶形式。说明它没有否定推论 20.3。

</div>

[本章习题解答](SOLUTIONS.md#第二十章)
