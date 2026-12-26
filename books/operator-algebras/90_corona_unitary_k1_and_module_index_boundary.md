# 第九十章　余代数的稳定酉类怎样给出模 Fredholm 指数

模 Fredholm 算子的指数只依赖于模紧理想之外的可逆行为，因此应当可以直接读取余代数中的一个稳定酉元类。但是稳定酉类本身只记录商代数中的路径，而原代数里的代表可能有不同的模紧误差，甚至未必存在酉的提升。本章证明无需选取连续的全局提升：借助商范数的一次局部提升就能保持指数，再处理矩阵放大和块直和，便得到余代数的第一 K 群到模投射类的规范指数映射。

## 90.1　矩阵余代数与标准模的直接和

设 $\mathcal A$ 非零含幺，$H=H_\mathcal A$ 是标准无限列模，记
$$
L=\mathcal L(H),\qquad K=\mathcal K(H),\qquad Q=L/K.
$$
由定理 71.2，$L$ 与 $M(K)$ 自然同构，所以 $Q$ 也就是 $K$ 的余代数（corona algebra）。记商映射为 $q:L\to Q$。

对任意 $m\ge1$，有限直和 $H^m$ 的可伴随算子可以准确地写成 $m\times m$ 个 $L$ 元素组成的矩阵：用坐标包含和坐标投影取每个块，反向有限矩阵作用有界可伴随（有限坐标范数界及矩阵伴随式）。因此 $\mathcal L(H^m)\cong M_m(L)$。它的模紧算子恰为 $M_m(K)$：每个 $\theta_{x,y}$ 的 $(i,j)$ 块是 $\theta_{x_i,y_j}$，而任一块模紧算子可嵌到一个指定块，并由有限个秩一框架向量产生的同位置秩一算子逼近。取有限块之和与范数极限得两侧包含。

于是有自然的商同构
$$
\mathcal L(H^m)/\mathcal K(H^m)\cong M_m(Q),
$$
逐块商映射满射且其核恰为模紧矩阵，所以诱导等距星同构。

另一方面，按有限列直和的坐标重排，$H^m\cong H$，因此可直接将第八十八、八十九章的模 Fredholm 定义与指数应用到 $H^m$。这一计算不依赖于选择哪份酉模重排：若 $W:H^m\to H$ 为酉模同构，增广 $(T,B)$ 与 $(WTW^*,WB)$ 的核由源模 $W\oplus1_{\mathcal A^r}$ 酉同构，且自由增广类相同。模紧性也因秩一算子的酉变换保持。因此可把指数记为 $\operatorname{ind}_{\mathcal A}(T)$，不附加坐标选择。

## 90.2　块直和指数的加法

**命题 90.1（直和指数）。** 若 $T\in\mathcal L(H^m)$ 与 $S\in\mathcal L(H^n)$ 模 Fredholm，则它们在 $H^{m+n}$ 上的块直和也模 Fredholm，并且
$$
\operatorname{ind}_{\mathcal A}(T\oplus S)
=\operatorname{ind}_{\mathcal A}(T)+\operatorname{ind}_{\mathcal A}(S).
$$

**证明。** 其商像为两个可逆块的块对角矩阵，对角逆由两个商逆给出，故 Fredholm。取增广满射 $(T,B_T):H^m\oplus\mathcal A^r\to H^m$ 与 $(S,B_S):H^n\oplus\mathcal A^s\to H^n$。当源坐标重排为 $(H^m\oplus H^n)\oplus\mathcal A^{r+s}$ 时，它们的块直和恰是 $T\oplus S$ 的一个有限增广满射。其核酉同构于两增广核的直和，自由增广模对应 $\mathcal A^r\oplus\mathcal A^s$，分别取投影类并相减得到公式。

尤其给 $T$ 补任意个单位标准模算子不改指数，因为可逆恒等算子指数为零。这条结论正好匹配第一 K 群的稳定酉元补单位操作。

## 90.3　商范数的局部提升足以检测路径

取 $u\in U_m(Q)$，选择任意提升 $T\in M_m(L)$，满足 $q^{(m)}(T)=u$。因 $u$ 可逆，$T$ 是 $H^m$ 上的模 Fredholm 算子。定义
$$
I_m(u)=\operatorname{ind}_{\mathcal A}(T).
$$
若换另一个提升，差属于 $M_m(K)$，即模紧扰动；定理 89.2 保证指数不变。因此定义独立于提升。

**引理 90.2（局部升起的指数恒定）。** $I_m$ 在 $U_m(Q)$ 的范数拓扑中局部常值。

**证明。** 固定 $u_0$ 与提升 $T_0$。由定理 89.2，在 $T_0$ 周围存在 $\varepsilon>0$ 的 Fredholm 范数邻域，指数均等于 $T_0$ 的指数。矩阵商的范数是到模紧理想的距离，所以任给 $\|u-u_0\|<\varepsilon/2$ 的酉元 $u$，可选 $A\in M_m(L)$ 使
$$
q^{(m)}(A)=u-u_0,\qquad \|A\|<\varepsilon.
$$
这里不需要把 $A$ 选择成自伴、连续依赖 $u$，或者要求某种酉提升性质；商范数的下确界定义就能给出这个严格上界。于是 $T_0+A$ 是 $u$ 的一个提升，且在指数恒定邻域内，故 $I_m(u)=I_m(u_0)$。

因此任意范数连续酉路径 $u_t$ 的指数恒定，因为局部常值函数在连通区间上不变。这避免了无根据地假设整条酉路径一定可提升为连续酉路径。

同样的论证还适用于商中的可逆元路径，而不局限于酉元；此时提升依旧 Fredholm。因此若 $T$ 仅在商中可逆而非酉，它的指数与任取 $q(T)$ 极分解的酉因子提升之指数相同（第七十六章的极分解路径保持可逆）。

## 90.4　由商 K1 得到的指数映射

**定理 90.3（余代数指数映射）。** 存在良定义的满射群同态
$$
\partial_{\mathrm{ind}}:K_1(Q)\longrightarrow K_0(\mathcal A),\qquad
[u]\longmapsto I_m(u)
$$
其中 $u\in U_m(Q)$ 为任一稳定酉元代表。

**证明。** 先由引理 90.2，固定矩阵大小的酉路径等价不改变指数。再由命题 90.1，增加单位块也不改变指数（只需给提升补同样大小的恒等算子）。因此稳定路径等价不改变指数，所定义的映射良定义。

对于 $u\in U_m(Q),v\in U_n(Q)$，取提升 $T,S$，则 $T\oplus S$ 提升 $\operatorname{diag}(u,v)$，由命题 90.1 得
$$
\partial_{\mathrm{ind}}([u]+[v])
=\operatorname{ind}_{\mathcal A}(T\oplus S)
=\partial_{\mathrm{ind}}([u])+\partial_{\mathrm{ind}}([v]).
$$
单位提升恒等算子，指数为零，故是群同态。

对满射性，命题 89.4 给任意 $K_0(\mathcal A)$ 类 $[p]-[r]$ 作为某个 Fredholm 算子的指数；更具体地取投影控制移位 $T_p^*T_r$，在统一重排的标准模上实现。每个 $T_p$ 在商中为酉（其初始、最终缺陷模紧），所以这个算子的商像本身就是酉，其稳定类由上述映射恰送到 $[p]-[r]$。得满射。

注意这与第二十七章的单边移位边界符号相容：右移 $S$ 的商酉类被送到 $-[1_\mathcal A]$，而不是正号。至此只证明了指数映射的良定义与满射，还不能仅根据这些结论就宣布它是同构；下一章还要检查其核和可提升的酉元之间的关系。

## 习题

[查看本章题解](SOLUTIONS.md#第九十章)

<div data-mb-exercise="ch90-ex01">

**练习 90.1（商中移位的任意整数幂）。** 令 $S$ 为标准模的单边右移，$u=q(S)$。计算任意 $k\in\mathbb Z$ 时 $\partial_{\mathrm{ind}}([u^k])$，说明负指数可如何提升。

</div>

<div data-mb-exercise="ch90-ex02">

**练习 90.2（存在酉提升的后果）。** 若 $u\in U_m(Q)$ 存在 $U\in U_m(L)$ 作为提升，证明 $\partial_{\mathrm{ind}}([u])=0$。如果另外还有非可逆的提升，指数是否改变？

</div>

<div data-mb-exercise="ch90-ex03">

**练习 90.3（补单位为何相容）。** 设 $u\in U_m(Q)$ 有 Fredholm 提升 $T$，$r\ge1$。写出 $\operatorname{diag}(u,1_r)$ 的一个提升，明确说明指数不变的原因。

</div>

<div data-mb-exercise="ch90-ex04">

**练习 90.4（小距离的商酉类）。** 若 $u,v\in U_m(Q)$ 且 $\|u-v\|<2$，不用选取它们之间的连续提升路径，证明 $\partial_{\mathrm{ind}}([u])=\partial_{\mathrm{ind}}([v])$。

</div>

<div data-mb-exercise="ch90-ex05">

**练习 90.5（两个中心分量的商指数）。** 当 $\mathcal A=\mathbb C\oplus\mathbb C$，令 $T_p,T_r$ 为命题 89.4 的投影控制移位，其中 $p=(1,0)$、$r=(0,1)$。求 $u=q(T_p^*T_r)$ 的指数像，并说明它为何检测一个非零稳定酉类。

</div>
