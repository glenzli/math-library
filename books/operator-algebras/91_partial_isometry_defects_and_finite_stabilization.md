# 第九十一章　部分等距的两份缺陷怎样刻画指数为零

商中的酉元提升为原模算子后，可能既不等距也不满射。如果提升已经是部分等距，缺失的两个投影分别记录它的初始空间和最终空间，指数可以直接由这两个投影之差写出。一般 Fredholm 提升并不具备这样的形式，我们却可以通过有限增广与正平方归一化，使它在增加有限个自由模坐标之后变成部分等距。本章证明这个构造，并解释指数为零时如何利用两份缺陷的稳定等价，将该部分等距补成真正的酉元。

## 91.1　两份模紧缺陷的直接指数公式

沿用[第九十章](90_corona_unitary_k1_and_module_index_boundary.md)的记号 $L,K,Q$ 与商映射 $q$。用 $H^n$ 或重排后的标准模均可计算指数。

**定理 91.1（部分等距缺陷公式）。** 设 $V\in\mathcal L(H^n)$ 为部分等距，且其两份缺陷投影
$$
p=1-V^*V,\qquad r=1-VV^*
$$
都模紧。则 $V$ 为模 Fredholm 算子，且
$$
\operatorname{ind}_{\mathcal A}(V)=[pH^n]-[rH^n].
$$

**证明。** 商中 $q^{(n)}(V)^*q^{(n)}(V)=q^{(n)}(V)q^{(n)}(V)^*=1$，故 Fredholm。两份投影像由命题 88.3 知有限生成投射，所给的差有意义。

选 $rH^n$ 的有限 Parseval 框架 $(\eta_i)_{i=1}^m$（零模使用空框架），构造 $B:\mathcal A^m\to H^n$，$B(a)=\sum_i\eta_i a_i$。其值域恰为 $rH^n$，因为框架精确重建。又 $BB^*=r$：它在 $rH^n$ 上为单位，在正交补上为零。于是增广 $R=(V,B)$ 满足 $RR^*=VV^*+BB^*=1$，故满射。

$V$ 的值域为 $(1-r)H^n$，$B$ 的值域为 $rH^n$，两者正交。故 $Vx+Ba=0$ 等价于 $Vx=0$ 且 $Ba=0$，即
$$
\ker R=pH^n\oplus\ker B.
$$
这里 $\ker V=pH^n$ 来源于 $\|Vx\|^2=\|\langle x,V^*Vx\rangle\|$ 或部分等距的投影关系。又 $BB^*=r$ 给 $B^*B$ 为投影（因为 $rB=B$）。$\mathcal A^m$ 然后分成 $\ker B$ 与 $B^*rH^n$ 的正交直和，而后者经 $B$ 酉同构于 $rH^n$（由 $BB^*=r$ 和 $B^*B$ 的投影式）。所以 $[\ker B]+[rH^n]=[\mathcal A^m]$。将核类代入第八十九章的指数定义并消去自由增广类，即得所述公式。

正号缺陷是初始空间的缺失，负号缺陷是最终空间的缺失。单边右移的初始缺陷为零、最终缺陷是首坐标投影，因而得到负单位类，符合第九十章的边界映射符号。

## 91.2　一般提升经有限稳定化成为部分等距

设 $T\in\mathcal L(H^n)$ 模 Fredholm。取定理 88.2 的有限增广满射 $R=(T,B):H^n\oplus\mathcal A^m\to H^n$，令 $h=RR^*$，$e=1-R^*h^{-1}R$ 为其模紧核投影。

**命题 91.2（增广归一化）。** 以下算子
$$
W=\begin{pmatrix} h^{-1/2}T& h^{-1/2}B\\0&0\end{pmatrix}
\quad\text{作用在 } H^n\oplus\mathcal A^m
$$
是部分等距，其初始缺陷为 $e$，最终缺陷为 $f=\operatorname{diag}(0,1_{\mathcal A^m})$。若 $q^{(n)}(T)$ 本来为酉，则 $W$ 的左上块与 $T$ 只相差模紧算子。

**证明。** $h$ 为正可逆元，故正逆平方根存在。直接计算
$$
W^*W=R^*h^{-1}R=1-e,\qquad
WW^*=\operatorname{diag}(h^{-1/2}hh^{-1/2},0)=1-f.
$$
两者均投影，所以 $W$ 为部分等距。$e$ 为第八十八章证明的模紧核投影，$f$ 由有限自由模的标准框架显式为有限秩一和。

由于 $BB^*$ 模紧，$q^{(n)}(h)=q^{(n)}(T)q^{(n)}(T)^*$。若 $q^{(n)}(T)$ 为酉，上式等于单位，函数演算相容性给 $q^{(n)}(h^{-1/2})=1$。因此 $q^{(n)}(h^{-1/2}T)=q^{(n)}(T)$，证明所述模紧差。

更一般地，当 $q^{(n)}(T)$ 仅可逆，左上块的商像是它的左极分解酉因子 $(q^{(n)}(T)q^{(n)}(T)^*)^{-1/2}q^{(n)}(T)$，并和原可逆元在可逆群中同伦。故这种归一化也与第九十章的指数一致。注意本命题在增加有限个源和目标坐标之后才构造部分等距，并不要求原来的 $T$ 具有可伴随的核投影。

## 91.3　有限投射类相等时可填补缺陷

对任意非负整数 $r$，标准模 $H^n\oplus\mathcal A^r$ 酉同构于 $H^n$。我们选一个特定重排：将 $\mathcal A^r$ 放进 $H^n$ 的第一个 $H$-分量的前 $r$ 个坐标，原来的这份 $H$ 分量整体向后移 $r$ 次，其余 $H$ 分量不动。记
$$
J_r=\operatorname{diag}(S^r,1_H,\ldots,1_H)\in\mathcal L(H^n)
$$
为这份移位，其中 $S$ 是单边右移；$i_r$ 将有限自由模包含至移位留下的 $r$ 个坐标，则 $U_r(x,a)=J_rx+i_ra$ 是酉模同构。$J_r$ 的缺陷为有限坐标投影，故其商像为酉。

**引理 91.3（重排不改变稳定商类）。** 若 $A\in\mathcal L(H^n\oplus\mathcal A^r)$，左上块为 $A_{00}$，且 $q^{(n)}(A_{00})$ 是酉，则
$$
q^{(n)}(U_rAU_r^*)=
q^{(n)}(J_r)\,q^{(n)}(A_{00})\,q^{(n)}(J_r)^*
$$
并和 $q^{(n)}(A_{00})$ 在 $K_1(Q)$ 中同类。

**证明。** 展开左边的实际算子，$H^n$ 到 $H^n$ 块贡献 $J_r A_{00}J_r^*$。其余三块至少通过一次有限自由模 $\mathcal A^r$，是模紧算子，故在商中消失。因 $q^{(n)}(J_r)$ 为酉，从定理 76.2 的共轭不变性便得稳定类相同。

**定理 91.4（余代数零指数类与酉提升，稳定类意义）。** 设 $q_*:K_1(L)\to K_1(Q)$ 为商映射诱导的群同态，则
$$
\operatorname{im}q_*=\ker\partial_{\mathrm{ind}} .
$$

**证明。** 若类在 $q_*$ 的像中，选矩阵酉提升即可由其指数为零得到包含 $\operatorname{im}q_*\subset\ker\partial_{\mathrm{ind}}$。

反过来，取 $u\in U_n(Q)$ 且 $\partial_{\mathrm{ind}}([u])=0$，选 Fredholm 提升 $T$，应用命题 91.2 得 $W$ 在 $X=H^n\oplus\mathcal A^m$ 上的部分等距，初始缺陷 $e$，最终缺陷 $f=\operatorname{diag}(0,1_{\mathcal A^m})$。指数定义和零指数假设给
$$
[eX]=[\mathcal A^m]\quad\text{于 }K_0(\mathcal A).
$$
由 Grothendieck 群构造，这意味着在投影幺半群 $V(\mathcal A)$ 中存在某个有限投射模 $P$，使 $[eX]+[P]=[\mathcal A^m]+[P]$。可写 $P\cong p\mathcal A^\ell$，并将同一个互补模 $(1_\ell-p)\mathcal A^\ell$ 加在等式两边，从而得到
$$
[eX]+[\mathcal A^\ell]=[\mathcal A^m]+[\mathcal A^\ell]
\quad\text{于 }V(\mathcal A).
$$
按有限投射模的矩形部分等距判据，这给出 $eX\oplus\mathcal A^\ell$ 与 $\mathcal A^{m+\ell}$ 的酉模同构。不能从原先 $K_0$ 中的等式直接消去共同类而忽略这一步额外稳定化。

在扩大后的模 $X'=X\oplus\mathcal A^\ell$ 上令 $W'=W\oplus0$。它的初始缺陷为 $e'=e\oplus1_{\mathcal A^\ell}$，最终缺陷为 $f'=f\oplus1_{\mathcal A^\ell}$。刚才构造的酉同构从 $e'X'$ 到 $f'X'$，通过在其正交补上设为零延拓成部分等距 $Z\in\mathcal L(X')$，满足 $Z^*Z=e'$、$ZZ^*=f'$。由于 $e'$ 模紧且 $Z=Ze'$，$Z$ 模紧。两个部分等距 $W',Z$ 的初始投影互补且最终投影互补，所以交叉项均为零，直接计算得到 $\widehat U=W'+Z$ 是 $X'$ 上的酉算子。

现在 $X'=H^n\oplus\mathcal A^{m+\ell}$。因为 $q^{(n)}(T)=u$ 为酉，命题 91.2 表明 $W'$ 的左上块与 $T$ 的差模紧，而 $Z$ 的所有块都模紧。因此 $\widehat U$ 的左上块的商像仍为 $u$。应用引理 91.3 将 $\widehat U$ 重排为 $H^n$ 上的酉元 $U_{m+\ell}\widehat U U_{m+\ell}^*$，其商类与 $[u]$ 相同。这给出 $[u]\in\operatorname{im}q_*$，完成反向包含。

这个证明得到的是稳定酉元类有酉提升，不是断言每个零指数的具体原矩阵提升都已可逆，或者无需有限稳定化就能对其逐条修复。结合第九十章的满射性，得到这段指数正合关系
$$
K_1(L)\xrightarrow{q_*}K_1(Q)\xrightarrow{\partial_{\mathrm{ind}}}K_0(\mathcal A)\longrightarrow0.
$$
此处正合性由上面的有限增广构造独立证明，而没有把完整的六项正合列当作黑箱使用。

## 习题

[查看本章题解](SOLUTIONS.md#第九十一章)

<div data-mb-exercise="ch91-ex01">

**练习 91.1（右移缺陷的符号）。** 取 $V=S^k$，$k\ge1$。计算初始、最终缺陷投影，并用定理 91.1 求其指数，不使用乘法公式。

</div>

<div data-mb-exercise="ch91-ex02">

**练习 91.2（非零的两侧缺陷）。** 给标准模首坐标投影 $P_1$，令 $V=1-P_1$。证明它为部分等距，初始和最终缺陷均为 $P_1$，求其指数。

</div>

<div data-mb-exercise="ch91-ex03">

**练习 91.3（增广部分等距的具体归一化）。** 取 $\mathcal A=C([0,1])$，沿用练习 88.2 的 $T$ 和练习 88.3 的增广 $R=(T,i_1)$。写出 $h^{-1/2}$ 的对角系数与 $W$ 在无限列加一个自由坐标上的作用，核对两侧缺陷的投影类。

</div>

<div data-mb-exercise="ch91-ex04">

**练习 91.4（互补部分等距的相加）。** 若同一 Hilbert 模上的两个可伴随部分等距 $W,Z$ 满足 $W^*W+Z^*Z=1$、$WW^*+ZZ^*=1$，证明 $W+Z$ 为酉，明确列出交叉项为何消失。

</div>

<div data-mb-exercise="ch91-ex05">

**练习 91.5（有限坐标重排后的商）。** 取 $n=1,r=1$，给 $H\oplus\mathcal A$ 上的块算子 $A=\begin{pmatrix}T&B\\C&D\end{pmatrix}$，使用把额外坐标放在首位的酉重排。证明重排后的算子与 $STS^*$ 只相差模紧算子，并解释若 $q(T)$ 酉则其类为何不变。

</div>
