# 第二十九章　两条箭头怎样编码射影直线的相干层

把射影直线上的两条线丛固定下来，从它们分别向一个相干层取 Hom，会得到两个向量空间。两条坐标截面让这两个空间之间有两张映射；箭头的方向须由预复合决定，而不能凭图形猜测。仅取普通 Hom 会漏掉负次数线丛的上同调，所以正确的等价对象是有界导出范畴。本章先把双箭头表示的投射分解写成矩阵，再用上一章的对角三角检查导出伴随的单位和余单位，最后看一个点层和一个移位的线丛各对应什么。

## 29.1　由两个标记的投射模确定箭头方向

令 $E_0=\mathcal O(-1)$、$E_1=\mathcal O$、$T=E_0\oplus E_1$，$A=\operatorname{End}_X(T)$ 的乘法取复合。写 $e_i$ 为标记 $E_i$ 的幂等元。$e_i A e_i=k e_i$，$e_0 A e_1=0$，而
$$
e_1 A e_0=\operatorname{Hom}_X(E_0,E_1)=k\alpha_0\oplus k\alpha_1,
$$
其中 $\alpha_\ell$ 是乘齐次坐标 $X_\ell$（$\ell=0,1$）。因此有限维右 $A$-模 $M$ 由 $M_i=M e_i$ 及两条箭头 $B_\ell:M_1\to M_0$ 给出，$B_\ell(m)=m\alpha_\ell$。反向用这些箭头和两个幂等投影定义右作用，因没有可连续相乘的非恒等箭头，不需要再施加关系。这就是 Kronecker 双箭头表示；本章固定为右模约定，箭头并非由 $0$ 指向 $1$。

**引理 29.1（长度一投射分解）。** 写 $P_i=e_iA$。任意 $M$ 有短正合列
$$
0\longrightarrow (M_1\oplus M_1)\otimes_kP_0
\longrightarrow (M_0\otimes_k P_0)\oplus(M_1\otimes_k P_1)
\longrightarrow M\longrightarrow0 .
\tag{29.1}
$$

**证明。** $P_0$ 在顶点 $0$ 为 $k$，在顶点 $1$ 为零。$P_1$ 在顶点 $1$ 为 $k e_1$、在顶点 $0$ 为由 $\alpha_0,\alpha_1$ 张成的两维空间，两个箭头分别送生成元到这两个基向量。最右映射由各 $m\in M_i$ 送 $e_i$ 到 $m$ 的模态射拼成。它在顶点 $1$ 是恒等，在顶点 $0$ 为 $(v,u_0,u_1)\mapsto v+B_0u_0+B_1u_1$。核只支撑在顶点 $0$，由 $(u_0,u_1)\mapsto(-B_0u_0-B_1u_1,u_0,u_1)$ 给出左边。两个 $P_i$ 是右正则模的幂等直和项，故为投射模。$\square$

## 29.2　用生成对象核查导出伴随

记 $\operatorname{mod}_{\rm fd}A$ 为有限维右模范畴，$D^b$ 表示有界导出范畴。相干层的有界导出范畴可以作成所有 $\mathcal O_X$-模的导出范畴中上同调有界且相干的满子范畴；这里使用 Noetherian 概形的标准比较，见 [Stacks Project, Derived category of coherent modules](https://stacks.math.columbia.edu/tag/08E0)。

**定理 29.2（射影直线与 Kronecker 导出等价）。** 一对互逆等价为
$$
L(M)=M\otimes_A^{\mathbf L}T,\qquad
R(F)=R\operatorname{Hom}_X(T,F).
\tag{29.2}
$$
这里 $T$ 由端同态作用成为左 $A$-模，而 $R(F)$ 的右作用来自预复合。

**证明。** 式 (29.1) 保证每个有限模可以用有限投射模的有界复形表示；对任意有界对象，再用上同调截断逐次取锥。故可用这样的复形来计算 $L$。$R$ 在层一侧可以用内射分解计算，或用 $T$ 局部自由把它算成 $R\Gamma(X,T^\vee\otimes F)$；在每个相干上同调层只有有限维的零次和一次全局上同调，因而输出上同调有界且有限维。若先在所有右模的导出范畴计算，这仍来自有限模的有界导出范畴：每个有限模有 (29.1) 的有限投射分解使该有界导出范畴全忠实嵌入，而截断三角将任意具有有界有限维上同调的对象逐次从有限模造出。

对有界投射复形 $P$ 与层的内射复形 $I$，逐项有
$$
\operatorname{Hom}_X(P\otimes_A T,I)\ \simeq\
\operatorname{Hom}_A(P,\operatorname{Hom}_X(T,I)),
$$
且同微分相容，故导出后 $L$ 左伴随于 $R$。在生成对象 $P_i$ 上，$L(P_i)=E_i$。由第十章的线丛计算，$E_j^\vee\otimes E_i$ 的次数属于 $\{-1,0,1\}$，没有正次上同调，故 $R(E_i)=\operatorname{Hom}(T,E_i)\simeq e_i A=P_i$，集中于零次。这个同构正是伴随单位在 $P_i$ 处的取值：投射元 $e_i$ 对应 $T\to E_i$ 的投影。伴随余单位在 $E_i$ 处也就是评价同构 $P_i\otimes_A T\to E_i$。

单位是同构的对象类对有限直和、移位与取锥封闭；由引理 29.1 和有界截断，它包含全部模侧对象。余单位同样由 $E_0,E_1$ 开始；[第二十八章](28_projective_line_diagonal_and_two_line_bundle_resolution.md)的对角三角已证明这两条线丛生成所有有界相干对象，故余单位处处为同构。由此得证，不必先给双箭头表示分类。$\square$

这个等价不承诺每个层对应一个集中在零次的模。点层的两个 Hom 空间都只有零次，箭头只记录点的齐次坐标比例；而 $\mathcal O(-2)$ 的 $H^1$ 不消失，对应的就是非零移位。下面的练习进一步区分重合点和长度二点层。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 对 $F=\mathcal O(m)$、$m\ge0$，写出 $R(F)$ 的两个向量空间及两条箭头，并说明它为什么集中于零次。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 对 $p=[a:b]\in X(k)$，验证点层的双箭头可取 $(a,b)$。说明两个此类双箭头表示何时同构。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 令 $S_i$ 为只支撑在顶点 $i$ 的一维简单模。求 $L(S_0),L(S_1)$，再求 $\operatorname{Ext}^1_A(S_1,S_0)$ 的维数。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 用 (29.1) 计算两个 $k$-有理点 $p,q$ 的点层之间的 $\operatorname{Hom}$ 和 $\operatorname{Ext}^1$。给出同点和异点的不同答案。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 对 $p=[1:0]$ 处的长度二点层 $\mathcal O_{2p}$，明确其双箭头表示，计算端同态空间维数；据此与 $k(p)\oplus k(p)$ 比较。

</div>
