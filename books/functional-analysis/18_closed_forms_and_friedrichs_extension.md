# 第十八章　只知道能量，能否恢复自伴算子

若把一根弦的弯曲代价写成 $\int |u'|^2$，能量只需要一阶弱导数，而直接写成 $-u''$ 就要求二阶导数。先说明哪些状态有有限能量，再问哪些状态的能量变分可由一个 $L^2$ 向量表示，便能把两个定义域分开。这样做不仅能恢复微分算子，还能看清端点条件来自哪里。本章先用 Riesz 表示把一个闭的能量型变成自伴算子的预解，再由此构造初始算子的 Friedrichs 延拓。

## 18.1 一个闭型先给出有界的预解

设 $H$ 为复 Hilbert 空间，内积对第一变量线性。$V\subset H$ 是稠密线性子空间，$q:V\times V\to\mathbb C$ 是 Hermitian 型：对第一变量线性、对第二变量共轭线性，且 $q(u,v)=\overline{q(v,u)}$。本章先设 $q(v,v)\ge0$。赋予 $V$ 内积
$$
(u,v)_V=q(u,v)+\langle u,v\rangle_H .
$$
若 $V$ 在此内积下完备，称 $q$ 为闭型。其范数至少是原 $H$ 范数；闭型不是说 $V$ 本身在 $H$ 中闭，也不要求 $q$ 相对于 $H$ 范数有界。

**定理 18.1（闭型的算子表示）。** 对这样的 $q$，存在唯一非负自伴算子 $A$，其定义域与作用由
$$
D(A)=\{u\in V:\text{存在 }f\in H,\ q(u,v)=\langle f,v\rangle_H
                  \text{ 对所有 }v\in V\},\qquad Au=f
\tag{18.1}
$$
给出。$D(A)$ 在 $V$ 的型范数下稠密。其预解 $R=(A+I)^{-1}$ 由
$$
(Rf,v)_V=\langle f,v\rangle_H\qquad(v\in V)
\tag{18.2}
$$
唯一确定，并满足 $\|Rf\|_V\le\|f\|_H$。

**证明。** 对 $f\in H$，$v\mapsto\langle f,v\rangle_H$ 是 $V$ 上范数至多 $\|f\|_H$ 的连续共轭线性泛函；应用第六章的 Riesz 表示（或对该泛函取共轭），得唯一的 $Rf\in V$ 和所述范数界。由（18.2）和 Hermitian 对称性，
$$
\langle Rf,g\rangle_H=(Rf,Rg)_V=\langle f,Rg\rangle_H .
$$
因此把 $R$ 视作 $H$ 上算子时它有界、自伴且非负。若 $Rf=0$，则 $f$ 垂直于稠密的 $V$，故 $f=0$。于是 $\operatorname{ran}R$ 在 $H$ 中稠密，因为其正交补是 $\ker R^*=\{0\}$。它甚至在 $V$ 中稠密：若 $v\in V$ 对所有 $Rf$ 的型内积为零，式（18.2）给 $\langle f,v\rangle_H=0$ 对所有 $f$ 成立。

定义 $A=R^{-1}-I$ 于 $\operatorname{ran}R$。若 $u=Rh$，则（18.2）给 $q(u,v)=\langle h-u,v\rangle_H=\langle Au,v\rangle_H$。反之若 $u\in V$ 满足（18.1）右侧的表示，则 $(u,v)_V=\langle f+u,v\rangle_H$，故 $u=R(f+u)$。所以（18.1）恰是该算子，不只是某个包含关系；$f$ 的唯一性来自 $V$ 在 $H$ 中稠密。Hermitian 对称性和 $q(u,u)\ge0$ 给 $A$ 对称非负，且 $A+I$ 满。若 $y\in D(A^*)$，由满性取 $x\in D(A)$ 使 $(A+I)x=(A^*+I)y$。差 $y-x$ 属于 $\ker(A^*+I)=\operatorname{ran}(A+I)^\perp=\{0\}$，故 $A=A^*$。最后（18.1）同时确定了定义域和值，故唯一。

一个常见的区分是：$v\in V$ 只意味着测试向量的能量有限；$u\in D(A)$ 还要求 $q(u,\cdot)$ 能作为原空间的 $H$ 内积被表示。它们没有理由相同。

## 18.2 从已有的对称算子得到 Friedrichs 延拓

**定理 18.2（非负对称算子的 Friedrichs 延拓）。** 设 $S$ 是稠定义非负对称算子。先在 $D(S)$ 取型 $q_0(u,v)=\langle Su,v\rangle_H$，用
$$
\|u\|_{q_0}^2=\|u\|_H^2+q_0(u,u)
$$
完成该空间。这个完成可单射地嵌入 $H$，并给出一个延拓 $q_0$ 的闭非负型 $q$。其对应的自伴算子 $S_{\mathrm F}$ 延拓 $S$。

**证明。** 将 $D(S)$ 按型范数完成为 Hilbert 空间 $V_{\mathrm c}$。因该范数支配 $H$ 范数，包含映射连续延拓为 $J:V_{\mathrm c}\to H$。必须检查 $J$ 没有把一个非零的能量对象压成同一个 $H$ 向量：若 $Jw=0$，取 $u_n\in D(S)$ 在型范数下趋于 $w$，则 $u_n\to0$ 在 $H$ 中成立。对每个 $v\in D(S)$，由对称性
$$
(w,v)_{V_{\mathrm c}}
=\lim_n \big(\langle u_n,v\rangle_H+\langle Su_n,v\rangle_H\big)
=\lim_n\langle u_n,(S+I)v\rangle_H=0.
$$
由 $D(S)$ 在完成中的稠密性，$w=0$。故 $J$ 单射。把 $V=J(V_{\mathrm c})$ 按完成的内积看成 Hilbert 空间，令 $q(u,v)=(u,v)_V-\langle u,v\rangle_H$。沿原来的型 Cauchy 列取极限可见它非负并延拓 $q_0$，而完备性使它闭。

对 $u\in D(S)$，先对 $v\in D(S)$ 有 $q(u,v)=\langle Su,v\rangle_H$，再按型范数稠密性推广到 $v\in V$。左侧连续来自型的 Cauchy–Schwarz，右侧连续来自 $V$ 范数支配 $H$ 范数。由定理 18.1，$u\in D(S_{\mathrm F})$ 且 $S_{\mathrm F}u=Su$。这个证明不是说 $S$ 只能有一种自伴延拓；Friedrichs 延拓特指由原型完成得到的那一个。

## 18.3 同一个积分式的两个端点实验

**例题 18.3（Dirichlet 与 Neumann 型域）。** 在 $L^2(0,1)$ 中从 $S=-d^2/dx^2$、$D(S)=C_c^\infty(0,1)$ 出发，积分分部给 $q_0(u,v)=\int u'\bar v'$。按型范数完成 $C_c^\infty(0,1)$，得到 $V=H_0^1(0,1)$。这里取 $H_0^1$ 为紧支撑光滑函数在 $H^1$ 中的闭包；它的两端迹为零，由第十七章的迹估计可见。反过来，零迹 $H^1$ 函数可零延拓到实轴保持弱一阶导数；先把它的支撑稍压进区间内部，再平滑，即可在 $H^1$ 范数下逼近，故这个空间正是零迹的 $H^1$。

由（18.1）先用紧支撑光滑的测试函数，推出 $Au=-u''$ 且该二阶弱导数在 $L^2$，所以 $u\in H^2(0,1)$；这里 $H^2$ 指一阶弱导数也属于 $H^1$。反之 $u\in H^2\cap H_0^1$ 时，由测试向量的零迹，积分分部没有边界项，故 $u$ 在算子域内。因此 Friedrichs 延拓是 Dirichlet 算子，定义域为 $H^2\cap H_0^1$。

若从一开始就把同一个积分式定义在 $V=H^1(0,1)$，它也是闭型。由内部分布论证，算子域中的 $u$ 仍有二阶弱导数，且 $Au=-u''$。此时 $v$ 的两个端点值可以独立全取，积分分部的 $[u'\bar v]_0^1$ 恒为零当且仅当 $u'(0)=u'(1)=0$。这次得到 Neumann 算子。常数函数属于后者的零特征空间，却不属于 Dirichlet 算子的定义域。

经典闭型表示与 Friedrichs 延拓可对照 [Kato，《Perturbation Theory for Linear Operators》第六章](https://doi.org/10.1007/978-3-642-66282-9)。这里仅证明非负对称型的自伴表示，未涉及非对称扇形型。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**18.1** 在 $\ell^2(\mathbb N)$ 上设 $q(u,v)=\sum_{n\ge1}nu_n\bar v_n$，型域为 $\{u:\sum n|u_n|^2<\infty\}$。验证闭性，写出 $D(A)$、$Au$ 和 $Rf$，并构造一个在型域而不在算子域中的向量。

</div>

<div data-mb-exercise="ch18-ex02">

**18.2** 若 $q(v,v)\ge-c\|v\|^2$，且 $q+c\langle\,\cdot\,,\,\cdot\,\rangle$ 是非负闭型，怎样把定理 18.1 推广到这个有下界的情形？对任意 $\beta>c$ 写出 $A+\beta I$ 的预解变分公式和范数界。

</div>

<div data-mb-exercise="ch18-ex03">

**18.3** 分别对例题 18.3 的 Dirichlet、Neumann 算子，求 $(A+I)^{-1}1$。为什么同一个右端与内部微分方程并不能决定答案？

</div>

<div data-mb-exercise="ch18-ex04">

**18.4** 在 $H^1(0,1)$ 上加入端点型 $b(u(0)\bar v(0)+u(1)\bar v(1))$，其中 $b\ge0$。验证新型闭且非负，并求对应算子的定义域与端点条件。

</div>

<div data-mb-exercise="ch18-ex05">

**18.5** 若型域 $V$ 到 $H$ 的包含是紧映射，证明 $(A+I)^{-1}$ 紧。在无限维 $H$ 中利用第十三章求出 $A$ 的特征值与该紧算子特征值的关系，并说明为什么所得特征向量完备。

</div>
