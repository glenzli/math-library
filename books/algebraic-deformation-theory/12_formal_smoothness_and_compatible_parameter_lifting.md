# 第十二章　从覆盖参数到形式光滑提升

知道每一个 Artin 底上的形变都能用某个参数表示，还没有回答下面的问题：已经在小底环上选定一个参数，现在给出一个大底环上的形变，且它还原后正是那个小形变，能否在不改变旧参数的前提下选出新的参数？普通的逐底满射只分别保证两边能写出参数，不能保证两个参数相容。本章在指定的还原同构下重新选择大底环上的方程，然后保留旧参数，完成提升。

## 12.1　要同时提升什么

记 $\mathsf{Art}_k$ 为带指定剩余域 $k$ 的局部 Artin $k$-代数及保持剩余域的局部同态。固定 $k$-代数 $A$，用 $\operatorname{Def}_A(R)$ 表示带指定特殊纤维标记的平坦交换 $R$-代数形变的同构类。底环态射 $R\to R'$ 经张量给出 $\operatorname{Def}_A(R)\to\operatorname{Def}_A(R')$。对剩余域为 $k$ 的完备局部 $k$-代数 $T$，记
$$
h_T(R)=\operatorname{Hom}_{k,\mathrm{loc},\mathrm{cont}}(T,R).
$$
在目标底环上赋予极大理想进拓扑；因为 $R$ 是 Artin 环，足够高的极大理想幂为零。特别对 $T=k[[t_1,\ldots,t_\mu]]$，一个映射恰由各 $t_\ell$ 在 $\mathfrak m_R$ 中的取值决定，高阶幂最终不参与求值。

**定义 12.1（参数变换的形式光滑性）。** 设 $\alpha:P\to D$ 是从 $\mathsf{Art}_k$ 到集合的两个函子之间的自然变换。如果对每个满射 $R'\to R$，配对映射
$$
P(R')\longrightarrow P(R)\times_{D(R)}D(R')
\tag{12.1}
$$
都是满射，称 $\alpha$ 为形式光滑。右边的一项是一个已选好的 $b\in P(R)$ 以及一个 $D(R')$ 对象（或其同构类）$d'$，要求 $\alpha(b)$ 等于 $d'$ 的还原。所求是**同一个** $b$ 的提升 $b'$，而不是换用 $R$ 上某个碰巧等价的参数。

若 $\alpha:h_T\to\operatorname{Def}_A$ 形式光滑，且在双数 $k[\varepsilon]/(\varepsilon^2)$ 上诱导双射，则称它给出一个**极小完备形变参数底**（hull）。若 $\alpha$ 在每个 Artin 底上都是双射，则称 $\operatorname{Def}_A$ 由 $T$ **形式代表**。两种说法的区别在于：前者要求相容提升及一阶唯一性，后者要求所有层的类都由唯一参数给出。用语见 [Michael Schlessinger, *Functors of Artin Rings*](https://doi.org/10.1090/S0002-9947-1968-0217093-3)；这里只用定义，不调用一般存在判据。

**引理 12.2（只需检查小扩张）。** 在 (12.1) 中只检查核 $I$ 满足 $\mathfrak m_{R'}I=0$ 的满射，已足以得到对任意满射的结论。

**证明。** 任给满射及其核 $I$，用 $I_j=\mathfrak m_{R'}^j I$ 分解核。$I_0=I$，且 $I_d=0$ 对足够大的 $d$ 成立。取一串满射
$$
R'=R'/I_d\longrightarrow R'/I_{d-1}\longrightarrow\cdots
\longrightarrow R'/I_0=R .
$$
从 $R'/I_{j+1}$ 到 $R'/I_j$ 的核是 $I_j/I_{j+1}$，被出发环的极大理想杀死，因此是小扩张。从右端的指定参数开始，每一步把 $d'$ 限制到当前底环，使用小扩张的相容提升，获得下一步参数；最终得到原配对所需的提升。这里允许核是任意有限维 $k$-向量空间，并不要求它只有一个基向量。

## 12.2　抬起坐标，才能固定旧方程

设 $A=S/(f_1,\ldots,f_c)$，$S=k[x_1,\ldots,x_n]$，$f_1,\ldots,f_c$ 是仿射正则序列，假定第十章的 Jacobian 余核 $T^1$ 在 $k$ 上维数有限。记 $g^{(1)},\ldots,g^{(\mu)}\in S^c$ 为第十一章选定的基代表，写 $\mathcal F(b)=f+\sum_\ell b_\ell g^{(\ell)}$。

**定理 12.3（保持旧参数的提升）。** 第十一章的 $\mathcal F$ 给出的自然变换
$$
h_{k[[t_1,\ldots,t_\mu]]}\longrightarrow\operatorname{Def}_A
$$
形式光滑，且是一个 hull。对于小扩张以及给定的带标记还原同构，还可让新呈示还原出该同构。

**证明。** 由引理 12.2 只需做一次小扩张 $R'\twoheadrightarrow R$，记核为 $I$、$\mathfrak m'=\mathfrak m_{R'}$。设 $B'$ 是给定的形变，$\rho:B'/I B'\xrightarrow{\sim}R[x]/(\mathcal F(b))$ 为选定的带标记同构。首先在 $B'$ 中取元素 $X_j'$，使其模 $I$ 的像经 $\rho$ 恰是旧商中的 $x_j$ 类。令 $P'=R'[x_1,\ldots,x_n]$，代入 $x_j\mapsto X_j'$ 得满射 $P'\to B'$：模 $\mathfrak m'$ 满射，故其线性余核等于自身乘 $\mathfrak m'$，迭代幂零性后为零。记核 $K'$。

第十章定理 10.2 说明 $B'$ 作为 $R'$-模自由，因此 $0\to K'\to P'\to B'\to0$ 作为模正合列可劈裂。模 $I$ 后仍正合，且中间到右边的映射与旧商映射按 $\rho$ 识别。所以 $K'/I K'$ 对应旧理想 $(\mathcal F_1(b),\ldots,\mathcal F_c(b))$。逐个抬升这些**指定的**旧方程为 $K'$ 中的方程 $F_i'$。它们生成整个 $K'$：其生成的理想 $L$ 满足 $K'=L+I K'$，而 $I$ 幂零，反复代入得 $K'=L$。这就把“旧形变同构”变成“旧方程逐项相等”，同时指定了还原同构被怎样实现。

选任意参数提升 $\widetilde b_\ell\in\mathfrak m'$。误差
$$
D=F'-\mathcal F(\widetilde b)\in I(P')^c
$$
只位于新的一层。因 $\mathfrak m'I=0$，系数模块 $I$ 是 $k$-向量空间，且 $I P'\cong I\otimes_k S$。先模原关系再模 Jacobian 像，利用 $g^{(\ell)}$ 的基性质，可写出精确分解
$$
D=\sum_{\ell=1}^{\mu}\Delta b_\ell g^{(\ell)}
       +J_f^{\mathrm{poly}}a+C f,\qquad
\Delta b_\ell\in I,\ \ a\in (I P')^n,\ \ C\in M_c(I P').
\tag{12.2}
$$
在 $k$ 上选 $I$ 的基即可逐系数应用第十一章的误差分解。$I^2=0$，所以坐标代换 $x_j\mapsto x_j-a_j$ 有逆 $x_j\mapsto x_j+a_j$，而且从 $F'$ 中恰减去 $J_f^{\mathrm{poly}}a$：含 $\mathfrak m'$ 系数的其他项的变化被 $\mathfrak m'I=0$ 杀掉。再左乘可逆矩阵 $1-C$ 恰减去 $Cf$。于是得到精确的方程 $\mathcal F(\widetilde b+\Delta b)$，其参数仍抬升 $b$。两个操作都模 $I$ 为恒等，因此新呈示到 $B'$ 的同构模 $I$ 正是 $\rho^{-1}$。最后，第十一章已证双数上的参数坐标与 $T^1$ 一一对应，所以所给形式光滑变换是 hull。

这也区分了两个经常混用的结论。$\operatorname{Def}_A$ 本身对所有满射都能抬升对象（逐项抬升方程即可，由第十章，不需有限维 $T^1$）；上面更强的是，当有限维 $T^1$ 给出这族参数以后，即使指定旧参数，也能使一个**给定的**较高阶形变使用与之相容的参数。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 设 $k=\mathbb F_q$、$R=k[\varepsilon]/(\varepsilon^d)$、$d\ge2$。证明 $h_{k[[t_1,\ldots,t_\mu]]}(R)$ 的大小为 $q^{\mu(d-1)}$。说明从 $R$ 截断到 $R/(\varepsilon^{d-1})$ 时，一个指定参数组有几种提升。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 令 $R'=k[s,t]/(s,t)^4$，$R=R'/(s^2,t^3)$。沿引理 12.2 的方法将 $R'\to R$ 分解成小扩张，明确列出两步的核及各自的 $k$-基。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 设 $\operatorname{char}k\ne2$，$A=k[x,y]/(x^2,y^2)$。求 $\mathcal F$ 可选的一阶方向。对 $R'=k[\varepsilon]/(\varepsilon^3)\twoheadrightarrow R=k[\varepsilon]/(\varepsilon^2)$，给定较高阶的方程
$$
x^2+\varepsilon+\varepsilon^2x+\varepsilon^2y,\qquad
y^2+\varepsilon x+\varepsilon^2y .
$$
模 $\varepsilon^2$ 的参数已按上述方向固定，给出保持这些旧参数的显式归一。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 取 $A=k[x]/(x^2)$、$\operatorname{char}k\ne2$，并取 $R',R$ 同练习 12.3。设 $B'=R'[Y]/(Y^2-\varepsilon)$，旧模型取 $X^2=\varepsilon$，给定旧同构 $X\mapsto(1+\varepsilon)Y$。在新模型里要求保留此还原同构，取 $X'\mapsto(1+\varepsilon)Y$ 的具体提升，求相应的参数 $b'$。若换成该旧同构的其他提升，能否使新参数仍等于 $\varepsilon$？

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 设 $\operatorname{char}k\ne2$、$A=k[x,y]/(x^2)$。求其 Jacobian 余核，解释为什么有限个形式参数不能覆盖其全部一阶形变，并说明为何每个 Artin 底上的形变仍可沿满射提升。

</div>
