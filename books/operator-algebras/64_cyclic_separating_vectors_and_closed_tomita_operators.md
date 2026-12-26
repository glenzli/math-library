# 第六十四章　没有有界密度时怎样定义取伴随的模算子

[第六十二章](62_tracial_modular_operators_for_bounded_densities.md)的有界密度模型可以直接把取伴随写成一个遍布全空间的反线性算子。但一般 von Neumann 代数未必有这样的密度。如果只给一个能生成全空间、又能区分代数元素的向量，怎样确保取伴随规则至少可以闭合？本章证明这一点，并构造相应的正自伴算子和反酉对合，明确它们可能带有真正的无界定义域。

## 64.1　循环分离向量的两种作用

设 $M\subseteq\mathcal B(H)$ 为非零 von Neumann 代数，内积对第二变量线性，$\Omega$ 为单位向量。称 $\Omega$ 对 $M$ 循环，若 $\overline{M\Omega}=H$；称它分离，若 $a\Omega=0$（$a\in M$）蕴含 $a=0$。

**命题 64.1（循环与交换子分离对应）。** $\Omega$ 对 $M$ 循环当且仅当它对 $M'$ 分离；对 $M$ 分离当且仅当对 $M'$ 循环。

**证明。** 若 $\Omega$ 对 $M$ 循环，且 $b'\in M'$ 满足 $b'\Omega=0$，则 $b'a\Omega=a b'\Omega=0$ 对所有 $a\in M$ 成立。由稠密性 $b'=0$，因此分离。

反过来，设对 $M'$ 分离，令 $p$ 为到 $\overline{M\Omega}$ 的投影。这个闭子空间对 $M$ 的算子及其伴随保持不变，所以 $p\in M'$。又 $(I-p)\Omega=0$，分离性给 $p=I$，故循环。把 $M'$ 代入第一条等价，再用 $M''=M$，得到第二条。

今后假定 $\Omega$ 对 $M$ 同时循环、分离，故对 $M'$ 也同时具备两种性质。在稠密定义域 $M\Omega$、$M'\Omega$ 上分别定义反线性算子
$$
S_0(a\Omega)=a^*\Omega,\qquad
F_0(b'\Omega)=b'^*\Omega .
$$
分离性保证定义良好，且 $S_0,F_0$ 都在各自定义域上满足平方为恒等。

**命题 64.2（Tomita 算子可闭）。** $S_0,F_0$ 都可闭。令 $S$ 为 $S_0$ 的图闭包，则 $S$ 是稠定义闭反线性算子，并满足 $S^{-1}=S$，这里逆仍以图及真实定义域理解。特别地 $S$ 单射、有稠密值域，但未必定义在全部 $H$。

**证明。** 对 $x=a\Omega$、$y=b'\Omega$，交换关系给
$$
\langle S_0x,y\rangle
=\langle\Omega,a b'\Omega\rangle
=\langle\Omega,b'a\Omega\rangle
=\langle F_0y,x\rangle .
\tag{64.1}
$$
若 $x_j\in M\Omega$、$x_j\to0$ 且 $S_0x_j\to\xi$，对任意 $y\in M'\Omega$ 由 (64.1) 得 $\langle \xi,y\rangle=0$。后一空间稠密，所以 $\xi=0$。这说明图的闭包在第一坐标为零时只能有第二坐标为零，故闭包仍为一个算子的图。交换两套代数，得到 $F_0$ 也可闭。因为交换坐标 $(x,y)\mapsto(y,x)$ 保持 $S_0$ 的图，也就保持其闭包。于是 $(x,Sx)$ 在闭图中当且仅当 $(Sx,x)$ 在其中，这给 $S^{-1}=S$（包括定义域和值域相等）。其定义域包含稠密的 $M\Omega$，故值域也稠密。

## 64.2　怎样给任意闭算子取正因子

先证明一个可用于上述反线性算子的 Hilbert 空间事实。有关一般闭算子、伴随与定义域，沿用《泛函分析》[第十七章](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/17_unbounded_adjoint_and_selfadjointness.md)的语境，本章改用内积对第二变量线性的记号。

**引理 64.3（闭线性算子的正平方）。** 对稠定义闭线性算子 $T$，按照定义域条件形成 $A=T^*T$，则 $A$ 为正自伴算子，且
$$
D(A^{1/2})=D(T),\qquad \|A^{1/2}x\|=\|Tx\|\quad(x\in D(T)).
\tag{64.2}
$$

**证明。** 在 $D(T)$ 上取图内积 $\langle x,y\rangle_T=\langle x,y\rangle+\langle Tx,Ty\rangle$。由于 $T$ 闭，这是 Hilbert 空间。对任意 $f\in H$，泛函 $y\mapsto\langle f,y\rangle$ 在图范数下有界，故有唯一 $x\in D(T)$ 使
$$
\langle x,y\rangle+\langle Tx,Ty\rangle=\langle f,y\rangle
\quad(y\in D(T)).
$$
由伴随定义知 $Tx\in D(T^*)$ 且 $T^*Tx=f-x$，因此 $I+A$ 满射，且由正性为单射。令 $B=(I+A)^{-1}$。以上等式取 $y=x$ 给 $\|Bf\|\le\|f\|$；交换 $f,g$ 并利用 $A$ 的对称性知 $\langle f,Bg\rangle=\langle Bf,g\rangle$。故 $B$ 为有界自伴正收缩（正性同样由取 $y=x$ 的等式得到）。因为 $B$ 单射，其像稠密，因而 $D(A)=BH$ 也稠密。

按《泛函分析》[第二十章](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/20_cyclic_spectral_representation_and_unbounded_multipliers.md)对有界自伴元 $B$ 的循环谱表示，$B$ 对应乘以实变量 $t\in[0,1]$，在 $t=0$ 的谱质量为零（因为它单射）。于是 $A=B^{-1}-I$ 对应乘以 $t^{-1}-1$，其最大平方可积定义域与 $B^{-1}$ 相同，因为二者相差单位算子。这个实值乘法算子在其最大定义域上自伴，且非负，故 $A$ 正自伴。用同一谱表示可定义 $A^{1/2}$，它对应乘以 $(t^{-1}-1)^{1/2}$。

在 $D(A)$ 上，有
$$
\|Tx\|^2=\langle x,Ax\rangle=\|A^{1/2}x\|^2 .
$$
需要确认两边的定义域确实相同。$D(A)$ 在 $D(T)$ 的图范数中稠密：若 $z\in D(T)$ 在图内积下正交于 $D(A)$，则对每个 $y\in D(A)$，
$\langle y,z\rangle_T=\langle (I+A)y,z\rangle=0$。
由 $I+A$ 满射得 $z=0$。同时 $D(A)$ 在 $D(A^{1/2})$ 的图范数中稠密，因可将对应谱坐标截断到 $t\ge1/n$，使输入与平方根后的谱尾同时趋零，而每个截断属于 $D(A)$。两个图范数在公共稠密核心上相同；两算子都闭，所以用同一核心的 Cauchy 逼近可分别证明两个定义域互相包含，得到 (64.2)。

## 64.3　闭模算子的极分解

对稠定义反线性算子 $U$，约定反线性伴随 $U^*$ 由关系 $\langle Ux,y\rangle=\langle U^*y,x\rangle$ 定义，只有右侧能由某个向量表示时，$y$ 才属于其定义域。

**定理 64.4（闭 Tomita 算子的正因子）。** 在 64.1 节假设下，$\Delta=S^*S$ 是单射正自伴算子，并且
$$
S=J\Delta^{1/2},\quad J^2=I,\quad J\Delta J=\Delta^{-1},\quad
\Delta\Omega=\Omega,\quad J\Omega=\Omega ,
\tag{64.3}
$$
其中 $J$ 是反酉算子。$D(S)=D(\Delta^{1/2})$，上述分解及逆公式都包括相应定义域。

**证明。** 先任选一个正交基，得到 $H$ 上按基系数共轭的反酉对合 $J_0$。$T=J_0 S$ 是闭线性算子，且稠定义。依伴随定义有 $T^*=S^*J_0$，故 $T^*T=S^*S=\Delta$，包括定义域。引理 64.3 给自伴正性及平方根的定义域、范数恒等式。因为 $S$ 单射，$\Delta^{1/2}$ 也单射；它自伴，故值域稠密。规定
$$
J(\Delta^{1/2} x)=Sx\qquad(x\in D(S)).
$$
这在稠密值域上良定义且反线性等距，而 $S$ 的值域稠密，故延为反酉算子 $J$。于是得到 $S=J\Delta^{1/2}$。该极分解唯一：任意分解 $S=U C$，其中 $U$ 反酉、$C$ 正自伴且定义域相同，经 $J_0$ 化成线性分解，再取伴随与积便给 $T^*T=C^2$，所以 $C=\Delta^{1/2}$；在它的稠密值域上 $U$ 已由 $S$ 决定。

由命题 64.2，逆算子仍为 $S$。记 $C=\Delta^{1/2}$，则
$$
S^{-1}=C^{-1}J^{-1}
=J^{-1}(J C^{-1}J^{-1}).
$$
因为 $C$ 单射正自伴且值域稠密，其逆是正自伴算子，定义在其真实值域上；共轭以反酉仍保持正自伴。这个逆分解与 $S$ 的唯一极分解比较，给 $J^{-1}=J$、$J C^{-1}J^{-1}=C$，所以 $J\Delta J=\Delta^{-1}$。最后 $S\Omega=\Omega$ 来自 $S_0$，且 (64.1) 取 $y=\Omega$、并经图闭包拓展到 $D(S)$，给 $S^*\Omega=\Omega$。故 $\Omega\in D(\Delta)$ 且 $\Delta\Omega=\Omega$，由谱演算也有 $\Delta^{1/2}\Omega=\Omega$，再代入极分解得 $J\Omega=\Omega$。

这是一般模算子的构造步骤。它保证 $\Delta^{it}$ 可由正自伴函数演算定义为酉算子群：即使零点属于谱，单射性也保证该点无谱质量，因此不影响虚幂；但单凭 (64.3) 尚未证明 $JMJ=M'$ 或 $\Delta^{it}M\Delta^{-it}=M$。后两项是一般 Tomita–Takesaki 理论的额外内容，不能由存在极分解直接当作已证明事实。

## 习题

[查看本章题解](SOLUTIONS.md#第六十四章)

<div data-mb-exercise="ch64-ex01">

**练习 64.1（循环向量不一定分离）。** 设 $H$ 维数至少为二、$M=\mathcal B(H)$。证明任意单位向量对 $M$ 循环却不分离，并求它在交换子代数中的对应性质。

</div>

<div data-mb-exercise="ch64-ex02">

**练习 64.2（矩阵左表示中的选择）。** 在 $H=M_n(\mathbb C)$ 配 Hilbert–Schmidt 内积，令 $M$ 为全矩阵代数的左乘表示。对于非零矩阵 $\Omega$，证明它循环且分离当且仅当它可逆；再求可逆情形的 $S_0(x)$。

</div>

<div data-mb-exercise="ch64-ex03">

**练习 64.3（模算子为单位的判据）。** 在循环分离向量条件下，令 $\omega(a)=\langle\Omega,a\Omega\rangle$。证明 $\omega$ 是迹当且仅当 $S_0$ 保持范数；再证明此时 $\Delta=I$。若只已知 $\|S_0x\|\le\|x\|$，结论还成立吗？

</div>

<div data-mb-exercise="ch64-ex04">

**练习 64.4（对角闭算子的正因子）。** 在 $\ell^2(\mathbb N)$ 上取 $Te_j=je_j$，定义域为 $\{x:\sum_j j^2|x_j|^2<\infty\}$。求 $A=T^*T$、$B=(I+A)^{-1}$ 的逐坐标表达式，验证 $D(A^{1/2})=D(T)$，并说明 $D(A)$ 在 $T$ 的图范数中稠密。

</div>

<div data-mb-exercise="ch64-ex05">

**练习 64.5（分离性就是向量态忠实）。** 对任意单位向量 $\Omega$ 及含幺 von Neumann 代数 $M$，证明其向量态忠实当且仅当 $\Omega$ 对 $M$ 分离。这个等价是否要求 $\Omega$ 循环？

</div>
