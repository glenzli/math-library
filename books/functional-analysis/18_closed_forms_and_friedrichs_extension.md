# 第十八章　闭二次型与 Friedrichs 延拓

考虑能量积分 $\int |u'|^2$。其有限性只需要一阶弱导数，而算子表达式 $-u''$ 则需要二阶弱导数。因此应区分型域和算子域：在型域的基础上，进一步要求能量型可由某个 $L^2$ 向量通过内积表示。本章利用 Riesz 表示定理，由闭型构造自伴算子的预解，并进一步构造 Friedrichs 延拓。

## 18.1 一个闭型先给出有界的预解

设 $H$ 为复 Hilbert 空间，内积对第一变量线性。$V\subset H$ 是稠密线性子空间，$q:V\times V\to\mathbb C$ 是 Hermitian 型：对第一变量线性、对第二变量共轭线性，且 $q(u,v)=\overline{q(v,u)}$。本章先设 $q(v,v)\ge0$。赋予 $V$ 内积
$$
(u,v)_V=q(u,v)+\langle u,v\rangle_H .
$$
若 $V$ 在此内积下完备，称 $q$ 为闭型。相应的型范数不小于原 $H$ 范数；闭型并不要求 $V$ 为 $H$ 中的闭子空间，也不要求 $q$ 关于 $H$ 范数有界。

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
由（18.2）对第一变量的线性及表示的唯一性，$R$ 是线性算子；由范数估计，它在 $H$ 上有界。前式给出自伴性；取 $g=f$，得 $\langle Rf,f\rangle_H=\|Rf\|_V^2\ge0$。若 $Rf=0$，则 $f$ 垂直于稠密的 $V$，故 $f=0$。于是 $\operatorname{ran}R$ 在 $H$ 中稠密，因为其正交补为 $\ker R^*=\{0\}$。它在 $V$ 的型范数下也稠密：若 $v\in V$ 与所有 $Rf$ 关于型内积正交，式（18.2）给 $\langle f,v\rangle_H=0$ 对所有 $f$ 成立，故 $v=0$。

定义 $A=R^{-1}-I$ 于 $\operatorname{ran}R$。若 $u=Rh$，则（18.2）给 $q(u,v)=\langle h-u,v\rangle_H=\langle Au,v\rangle_H$。反之若 $u\in V$ 满足（18.1）右侧的表示，则 $(u,v)_V=\langle f+u,v\rangle_H$，故 $u=R(f+u)$。所以（18.1）恰是该算子，不只是某个包含关系；$f$ 的唯一性来自 $V$ 在 $H$ 中稠密。Hermitian 对称性和 $q(u,u)\ge0$ 给 $A$ 对称非负，且 $A+I$ 满。若 $y\in D(A^*)$，由满性取 $x\in D(A)$ 使 $(A+I)x=(A^*+I)y$。差 $y-x$ 属于 $\ker(A^*+I)=\operatorname{ran}(A+I)^\perp=\{0\}$，故 $A=A^*$。最后（18.1）同时确定了定义域和值，故唯一。

须区分型域与算子域：$v\in V$ 表明向量具有有限的型能量；$u\in D(A)$ 还要求 $q(u,\cdot)$ 可通过 $H$ 中的内积表示。两者一般不相同。

## 18.2 从已有的对称算子得到 Friedrichs 延拓

**定理 18.2（非负对称算子的 Friedrichs 延拓）。** 设 $S$ 是稠定义非负对称算子。先在 $D(S)$ 取型 $q_0(u,v)=\langle Su,v\rangle_H$，用
$$
\|u\|_{q_0}^2=\|u\|_H^2+q_0(u,u)
$$
完成该空间。这个完成可单射地嵌入 $H$，并给出一个延拓 $q_0$ 的闭非负型 $q$。其对应的自伴算子 $S_{\mathrm F}$ 延拓 $S$。

**证明。** 将 $D(S)$ 依型范数完备化为 Hilbert 空间 $V_{\mathrm c}$。由于型范数不小于 $H$ 范数，原包含映射有连续延拓 $J:V_{\mathrm c}\to H$。以下需验证 $J$ 为到 $H$ 的单射。设 $Jw=0$，取 $u_n\in D(S)$ 在型范数下收敛到 $w$，于是 $u_n\to0$ 在 $H$ 中成立。对每个 $v\in D(S)$，由对称性得
$$
(w,v)_{V_{\mathrm c}}
=\lim_n \big(\langle u_n,v\rangle_H+\langle Su_n,v\rangle_H\big)
=\lim_n\langle u_n,(S+I)v\rangle_H=0.
$$
由 $D(S)$ 在完成中的稠密性，$w=0$。故 $J$ 单射。把 $V=J(V_{\mathrm c})$ 按完成的内积看成 Hilbert 空间，令 $q(u,v)=(u,v)_V-\langle u,v\rangle_H$。沿原来的型 Cauchy 列取极限可见它非负并延拓 $q_0$，而完备性使它闭。

对 $u\in D(S)$，先对 $v\in D(S)$ 有 $q(u,v)=\langle Su,v\rangle_H$，再按型范数稠密性推广到 $v\in V$。左侧连续可由 $q(u,v)=(u,v)_V-\langle u,v\rangle_H$ 及两内积的 Cauchy–Schwarz 得到，右侧连续来自 $V$ 范数支配 $H$ 范数。由定理 18.1，$u\in D(S_{\mathrm F})$ 且 $S_{\mathrm F}u=Su$。这个证明不是说 $S$ 只能有一种自伴延拓；Friedrichs 延拓特指由原型完成得到的那一个。

## 18.3 同一个积分式的两个端点实验

**例题 18.3（Dirichlet 与 Neumann 型域）。** 在 $L^2(0,1)$ 中从 $S=-d^2/dx^2$、$D(S)=C_c^\infty(0,1)$ 出发，积分分部给 $q_0(u,v)=\int u'\bar v'$。按型范数完成 $C_c^\infty(0,1)$，得到 $V=H_0^1(0,1)$。这里 $H^1$ 配备 $\|u\|_{H^1}^2=\|u\|_2^2+\|u'\|_2^2$；它完备，因为 Cauchy 列的函数值和导数各自在 $L^2$ 中收敛，而第十七章的弱导数论证识别极限。取 $H_0^1$ 为紧支撑光滑函数在 $H^1$ 中的闭包；它的两端迹为零，由第十七章的迹估计可见。

反过来，将零迹 $H^1$ 函数 $u$ 在实轴上零延拓为 $w$，积分分部的端点项消失，故其弱一阶导数是 $u'$ 的零延拓。对 $0<\eta<1/2$ 令 $w_\eta(x)=w((x-\eta)/(1-2\eta))$，其支撑包含于 $[\eta,1-\eta]$，弱导数由换元给出 $(1-2\eta)^{-1}w'((x-\eta)/(1-2\eta))$。对任意 $L^2(\mathbb R)$ 函数，这类平移缩放在 $\eta\downarrow0$ 时强趋恒等：先对紧支撑连续函数用一致连续性及共同紧支撑证明，再由它们在 $L^2(\mathbb R)$ 中稠密和变换范数 $\sqrt{1-2\eta}$ 推广。因此 $w_\eta\to w$ 于 $H^1(\mathbb R)$。

固定 $\eta$ 后，用支撑于 $(-\epsilon,\epsilon)$、积分为一的非负光滑磨光核卷积 $w_\eta$，取 $0<\epsilon<\eta$。所得函数紧支撑于 $(0,1)$，其导数为同一核卷积 $w_\eta'$。平方可积函数的平移在 $L^2$ 中强连续（同样先对紧支撑连续函数证明再用稠密性），对核加权平均即知卷积的函数及一阶导数各自按 $L^2$ 范数趋近原值。先缩进再选足够小的平滑尺度便给出所需 $H^1$ 逼近。所以 $H_0^1$ 正是零迹的 $H^1$。

应用（18.1），先取紧支撑光滑测试函数，得 $Au=-u''$，且该二阶弱导数属于 $L^2$。因此 $u\in H^2(0,1)$；这里 $H^2$ 指一阶弱导数也属于 $H^1$ 的 Sobolev 空间。反之，若 $u\in H^2\cap H_0^1$，则对零迹测试向量积分分部不产生边界项，故 $u$ 属于算子域。因此 Friedrichs 延拓为 Dirichlet 算子，其定义域为 $H^2\cap H_0^1$。

若从一开始就把同一个积分式定义在 $V=H^1(0,1)$ 上，它也是闭型。由内部分布论证，算子域中的 $u$ 仍有二阶弱导数，且 $Au=-u''$。此时 $v$ 的两个端点值可以任意独立选取，积分分部所得 $[u'\bar v]_0^1$ 恒为零当且仅当 $u'(0)=u'(1)=0$。这就得到 Neumann 算子。非零常数函数属于 Neumann 算子的零特征空间，却不属于 Dirichlet 算子的定义域。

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
