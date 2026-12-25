# 第二十一章　两层完全交之间：一个导子为什么过不了方程

底代数和总代数都可以光滑，底上的一个导子却不一定能沿给定态射延伸。例如将参数 $t$ 写成 $y^2$ 后，若想沿 $\partial_t$ 移动，就需要一个能被 $2y$ 乘成一的 $y$ 方向；过临界点时没有这样的方向。两层方程的余切复形把这个失败放在一个明确的余核中。我们把两层 Jacobian 写成分块矩阵，证明连接映射不依赖选用哪条多项式提升，并用一个非正则例子说明这条短正合列不能无条件使用。

## 21.1　两套方程怎样组合而不丢关系

设 $R$ 为交换环，$P=R[x_1,\ldots,x_n]$。取 $P$ 上的正则序列 $f_1,\ldots,f_r$，令 $A=P/(f)$；在 $A[y_1,\ldots,y_m]$ 中再取正则序列 $g_1,\ldots,g_s$，令 $B=A[y]/(g)$。空序列允许，所以也可让第一步本身就是多项式环。将每个 $g_j$ 抬成 $\widetilde g_j\in P[y]$。因增添多项式变量保持逐步乘 $f_i$ 的单射，且按定义后续 $g_j$ 在先取 $f$ 的商上仍是正则序列，所以
$$
B=P[y]/(f_1,\ldots,f_r,\widetilde g_1,\ldots,\widetilde g_s)
$$
也由拼接所得的正则序列给出呈示。

当理想 $I=(h_1,\ldots,h_\ell)$ 由正则序列生成时，$I/I^2$ 以 $[h_i]$ 为 $P/I$ 的自由基。为见独立性，若 $\sum_i a_i h_i\in I^2$，可从每个 $a_i$ 减去一个属于 $I$ 的元素，使总和成为零。正则序列的 Koszul 复形在正次无同调：逐项添 $h_i$，复形是旧复形上乘 $h_i$ 的锥，长正合列用乘 $h_i$ 在上一步的零次商上单射作归纳。于是原关系的系数向量来自 Koszul 二次微分，由 $h_u e_v-h_v e_u$ 生成，每项系数都落在 $I$ 内。这给所需独立性。参见 [Stacks Project，Koszul 正则序列](https://stacks.math.columbia.edu/tag/062D)。

记 $C_{A/R},C_{B/R},C_{B/A}$ 为[上章](20_square_zero_extensions_and_naive_cotangent_complex.md)的两项余切复形，使用以上呈示，不先忘掉方程。它们有一条逐次分裂的短正合列
$$
0\longrightarrow C_{A/R}\otimes_A B
\longrightarrow C_{B/R}
\longrightarrow C_{B/A}
\longrightarrow0.
\tag{21.1}
$$
证明可以直接看基：次数 $-1$ 里第一次包含取方程 $f$ 的各基向量，商取 $\widetilde g$ 对应于 $g$ 的各基向量；次数零里包含取 $dx$，商取 $dy$。微分把 $f$ 的基向量送到仅含 $dx$ 的 $df$，把 $\widetilde g$ 送到含 $dx,dy$ 两部分的 $d\widetilde g$；取商后恰为相对 $A$ 的 $dg$。以上各部分在相应次数都是自由模，所以短列确实逐次分裂，但 $d\widetilde g$ 的 $dx$ 部分一般使它不作为复形分裂。

## 21.2　连接映射就是把底导子代入新方程

给任意 $B$-模 $M$。按上章用 $\operatorname{Hom}_B(-,M)$ 对偶后，(21.1) 因逐次分裂而得到反向的短正合列。角标仍按 $T^0=\operatorname{Der}$ 与 $T^1$ 为对应余核。记 $J_f$ 为 $\partial_x f$ 在 $B$ 中的矩阵，$J_x,J_y$ 分别为 $\partial_x\widetilde g,\partial_y\widetilde g$ 在 $B$ 中的矩阵；矩阵在 $M$ 值列向量上作用。总代数的对偶微分是
$$
(u,w)\longmapsto (J_f u,\ J_x u+J_y w).
\tag{21.2}
$$
于是普通上同调长正合列在这里化为
$$
\begin{aligned}
0&\longrightarrow T^0(B/A;M)\longrightarrow T^0(B/R;M)
\longrightarrow T^0(A/R;M)\\
&\xrightarrow{\ \partial\ }T^1(B/A;M)
\longrightarrow T^1(B/R;M)\longrightarrow T^1(A/R;M)
\longrightarrow0 .
\end{aligned}
\tag{21.3}
$$
其中 $T^i(A/R;M)$ 把 $M$ 沿 $A\to B$ 视为 $A$-模；Hom 的张量伴随把它等同于 $C_{A/R}\otimes_A B$ 的对偶同调。

**定理 21.1（延伸障碍）。** 给一个 $R$-导子 $\delta:A\to M$，令 $u$ 为它在 $x_j$ 的像上的取值列。则
$$
\partial(\delta)=[J_xu]\in M^s/J_yM^m.
\tag{21.4}
$$
这个类为零，恰当 $\delta$ 能延伸为某个 $R$-导子 $B\to M$。若能延伸，延伸的全体是相对导子 $\operatorname{Der}_A(B,M)$ 的一个仿射陪集。

**证明。** 取连接映射的标准构造：$J_fu=0$，将 $u$ 提升成 $(u,0)$，微分为 $(0,J_xu)$，所以相对余核的类就是 (21.4)。换另一组 $\widetilde g$，差写为 $Hf$。模掉 $B$ 中已为零的 $f$ 后，$x$ 方向的矩阵改为 $J_x+HJ_f$，$y$ 方向不变，故 (21.4) 不变。直接延伸时，只需指定 $w$ 为各 $y_j$ 上的导子值，旧关系已被杀掉，新关系要求 $J_xu+J_yw=0$。这在且仅在相对余核中的类为零时有解。两组解之差正是 $J_y$ 的核，即相对导子。$\square$

## 21.3　光滑的两个代数，中间仍可能有障碍

令 $k$ 为特征不为二的域，$A=k[t]$，$B=A[y]/(y^2-t)\simeq k[y]$，系数 $M=B$。$A$ 和 $B$ 对 $k$ 都是多项式代数，所以绝对的 $T^1$ 均为零；但相对 $T^1(B/A;B)$ 是 $B/(2y)B\simeq k$。底上的导子 $u=\delta(t)$ 通过连接映射送到 $[-u]$。因此，$\partial_t$ 的障碍为非零的 $[-1]$，不能延伸到 $B$；若将 $y$ 局部化为单位，取 $\delta(y)=1/(2y)$ 即能延伸。障碍来自所给态射在这个点的相对行为，不是任何一个绝对代数自身不光滑。

(21.1)–(21.3) 是**在这里的两套正则序列呈示下**得到的。对一般代数，朴素余切复形只截取低阶信息，不能用它无条件拼出这个短正合列，也不能据这两项证明高阶形变无障碍。更广的余切传递与局部完全交模型见 [Stacks Project，局部完全交的余切复形](https://stacks.math.columbia.edu/tag/08SH)。

## 21.4 给定的平坦代数能否抬过又一层

上面抬升的是一条导子。现在固定一个局部 Artin 底 $R$ 上平坦且有限生成的交换代数 $B$，问它能否随 $R$ 一起抬升。设 $R'\twoheadrightarrow R$ 是本书意义下的小扩张，核为 $I$，即 $\mathfrak m_{R'}I=0$。记 $A=B\otimes_R k$，并令 $M=B\otimes_R I\cong A\otimes_k I$，其中 $B$ 通过 $A$ 作用在 $M$ 上。一次**相对提升**由平坦交换 $R'$-代数 $B'$ 及指定同构 $B'/IB'\cong B$ 组成，比较两个提升时也要保持这一同构。

记 $L_{S/U}$ 为环同态 $U\to S$ 的导出余切复形。用上链次数，写 $\operatorname{Ext}^i_S(L,N)=\operatorname{Hom}_{D(S)}(L,N[i])$，其中 $N$ 集中在零次。

**外部输入（完整余切复形）。** $L_{S/U}$ 的上同调集中在非正次数，$\tau_{\ge-1}L_{S/U}$ 由第二十章的朴素余切复形表示。对 $R'\to R\to B$，在 $D(B)$ 中有自然的传递三角
$$
Q=B\otimes_R^{\mathbf L}L_{R/R'}\longrightarrow
L_{B/R'}\longrightarrow L_{B/R}\longrightarrow Q[1].
\tag{21.5}
$$
取特殊纤维时，因为 $B$ 在 $R$ 上平坦，$L_{B/R}\otimes_B^{\mathbf L}A\simeq L_{A/k}$。这里用余切复形的低次比较、传递与 Tor 独立基变换，依次见 [Stacks Project, 92.11.3](https://stacks.math.columbia.edu/tag/08RB)、[92.7.4](https://stacks.math.columbia.edu/tag/08QX)、[92.6.2](https://stacks.math.columbia.edu/tag/08QQ)。下面从这些输入及第二十章的扩张分类推出平坦提升的判据。

**命题 21.2（相对平坦提升的障碍）。** 在上述假设下，有障碍类
$$
o(B,R'/R)\in\operatorname{Ext}^2_A(L_{A/k},M),
$$
其消失等价于有相对平坦提升。若存在提升，$\operatorname{Ext}^1_A(L_{A/k},M)$ 在相对同构类集合上自由且传递地作用，任一提升的相对自同构群自然为 $\operatorname{Ext}^0_A(L_{A/k},M)$ 的加法群。

**证明。** 先把第二十章的平方零扩张分类写成导出形式。取多项式呈示 $P\to B$ 于 $R'$ 上，核为 $J$，令 $N=J/J^2$、$D_P=\Omega_{P/R'}\otimes_P B$。由于 $L_{B/R'}$ 在 $-2$ 及以下的截断向 $M$ 和 $M[1]$ 的态射为零，投影到 $\tau_{\ge-1}$ 不改 $\operatorname{Ext}^1(-,M)$。对复形 $C=[N\to D_P]$ 使用三角 $D_P[0]\to C\to N[1]\to D_P[1]$。因 $D_P$ 自由，$\operatorname{Ext}^1_B(D_P,M)=0$，所以 $\operatorname{Ext}^1_B(C,M)$ 正是 $\operatorname{Hom}_B(D_P,M)\to\operatorname{Hom}_B(N,M)$ 的余核。按定理 20.1，它分类 $R'$-代数平方零扩张 $E\twoheadrightarrow B$，并带有核与 $M$ 的指定识别。

对满射 $R'\to R$，用无需变量的多项式呈示 $R'\to R$，低次模型就是 $I[1]$。因 $B$ 平坦，(21.5) 中的 $Q$ 在零次上同调为零，且 $H^{-1}(Q)=B\otimes_R I=M$。因此 $\operatorname{Hom}_{D(B)}(Q,M)=0$，而 $\operatorname{Hom}_{D(B)}(Q,M[1])=\operatorname{Hom}_B(M,M)$。对三角取导出 Hom，得到正合片段
$$
\begin{aligned}
0\longrightarrow\operatorname{Ext}^1_B(L_{B/R},M)
&\longrightarrow\operatorname{Ext}^1_B(L_{B/R'},M)\\
&\longrightarrow\operatorname{Hom}_B(M,M)
\xrightarrow{\partial}\operatorname{Ext}^2_B(L_{B/R},M).
\end{aligned}
\tag{21.6}
$$
中间箭头在扩张上读出 $b\otimes i\mapsto b\cdot(i1_E)$。确实，在上述多项式呈示里，$i\in I$ 作为常数属于 $J$。将基环的呈示映入 $P$，次数 $-1$ 送 $i$ 到 $[i]\in J/J^2$；按第二十章的分类公式，该关系的残值就是 $i1_E$。

一个平坦提升 $E=B'$ 给出 (21.6) 中恒等映射的原像。平坦性保持 $I\hookrightarrow R'$ 张量后的单射，故 $IE$ 由乘法识别为 $B\otimes_R I$。反过来，若平方零扩张对应的箭头是 $\operatorname{id}_M$，则 $IE=M$，且 $E$ 平坦。为见后一点，先提升 $A$ 的一组 $k$-基至 $B$。所得自由 $R$-模到 $B$ 的映射模 $\mathfrak m_R$ 是同构。其余核由极大理想幂零性为零，其核模 $\mathfrak m_R$ 也因 $B$ 平坦而为零，再用幂零性便得核为零。把这组基进一步提升至 $E$，得到自由 $R'$-模到 $E$ 的映射。它模 $I$ 是同构，故满射且核包含在自由模的 $I$ 倍中。这个 $I$ 倍已由基识别为 $I\otimes_R B$，其中每一项进入 $M$ 的映射恰为上述恒等，故核为零。这证明 $E$ 自由，从而给出所求平坦提升。

于是障碍是 $\partial(\operatorname{id}_M)$。若该类为零，允许的扩张类就是 (21.6) 中恒等映射的原像。按正合性，$\operatorname{Ext}^1_B(L_{B/R},M)$ 通过加法在这个原像上自由且传递地作用。固定还原的 $R'$-代数自同构自动固定 $IE\cong I\otimes_R B$ 的标记，所以第二十章给出其群为 $\operatorname{Der}_{R'}(B,M)=\operatorname{Der}_R(B,M)$，后者由低次模型识别为 $\operatorname{Ext}^0_B(L_{B/R},M)$。最后，由导出张量与限制标量伴随及上面的基变换同构，对每个 $i\ge0$ 有
$$
\operatorname{Ext}^i_B(L_{B/R},M)\cong
\operatorname{Ext}^i_A(L_{B/R}\otimes_B^{\mathbf L}A,M)
\cong\operatorname{Ext}^i_A(L_{A/k},M).
$$
这些自然同构给出所述障碍群、作用在提升类上的群与相对自同构群。证毕。

若 $A$ 是第十章由多项式环中的正则序列定义的仿射完全交，则 $L_{A/k}$ 由 $[-1,0]$ 中的两项自由模 $[I_A/I_A^2\to\Omega_{P_A/k}\otimes_{P_A}A]$ 表示，此处 $I_A$ 是该多项式呈示 $P_A\to A$ 的核。这个版本的完全交余切模型是 [Stacks Project, §92.14](https://stacks.math.columbia.edu/tag/08SH) 的结论。因两项自由，$\operatorname{Ext}^2_A(L_{A/k},M)=0$，零次与一次由 (20.2) 的核与余核给出。这样从余切复形同时读出第十章逐项抬方程得到的存在性，以及固定旧形变时两份提升与自同构的比较。

**例 21.3（有平坦一阶族却过不了二阶）。** 取任意域 $k$，$A=k\oplus V$，其中 $V=kx\oplus ky\oplus kz$ 且 $V^2=0$。设 $R=k[t]/(t^2)$、$R'=k[t]/(t^3)$。在 $A\otimes_k R$ 上定义乘法 $m_0+t f$，$m_0$ 是 $A$ 的原乘法，$f$ 为规范化对称双线性映射。令 $f(x,x)=y$、$f(y,z)=f(z,y)=y$，其余基对取零。加入单位的三元结合式自动成立。三项都在 $V$ 时，结合子的线性项为零，因为 $V^2=0$ 且 $f$ 取值于 $V$，二次项为零则来自 $t^2=0$。所以它给出平坦交换 $R$-代数 $B$。

假设存在相对平坦提升，选一组基提升 $1,x,y,z$ 并实现给定的还原同构。在该基下乘法必写作 $m_0+t f+t^2 g$。比较 $(x\cdot x)\cdot z$ 和 $x\cdot(x\cdot z)$ 的 $t^2$ 系数，其差是
$$
f(f(x,x),z)-f(x,f(x,z))+g(x,x)z-xg(x,z)
=y+\lambda z-\mu x,
$$
其中 $\lambda,\mu$ 分别是 $g(x,x),g(x,z)$ 的常数项。$y$ 的系数恒为 $1$，故结合律无法成立。命题 21.2 于是给出一个非零余切 $\operatorname{Ext}^2$ 障碍。第二十章的普通两项 Hom 复形已经足以计算一次方向，却没有可容纳这个二次障碍的上链次数。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 令 $A=k[t]$、$B=A[y]/(y^3-t)$、$M=B$。分别在特征三与非特征三时计算 $T^1(B/A;B)$ 和连接映射。找出能延伸的 $u=\delta(t)$ 的全部取值，并指出两种情形下绝对的 $T^1(B/k;B)$。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 假设 $\operatorname{char}k\ne2$，令 $A=k[t]/(t^2)$、$B=A[y]/(y^2-t)\simeq k[y]/(y^4)$、$M=B$。计算三种 $T^1$ 与连接映射，并用方程基说明 $T^1(B/A;B)$ 到 $T^1(B/k;B)$ 的具体嵌入。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 在上一题的共同多项式呈示中，用 $\widetilde g'=y^2-t+(y+1)t^2$ 替代原提升。把两次 (21.2) 的差写成余项坐标的剪切，核对连接映射保持。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 令 $A=k[x]/(x^2)$，$B=A/(x)=k$。在共同的多项式呈示下算出三个朴素余切复形，并说明 (21.1) 的第一支箭头在次数 $-1$ 已经不是单射。这里哪一个正则序列假设失败了？

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 取 $\operatorname{char}k\ne2$，$A=k[s,t]$，$B=A[u,v]/(u^2-s,v^2-t)$，$M=B$。计算两个相对障碍分量；给定 $\delta(s)=a,\delta(t)=b$，写出导子能延伸的充要条件及延伸值。

</div>

<div data-mb-exercise="deformation-cotangent-fixed-lift">

**练习 21.6。** 设 $\operatorname{char}k\ne2$，$R'=k[t]/(t^3)$，$R=k[t]/(t^2)$，$B=R[X]/(X^2-t)$。求命题 21.2 的三个余切 Ext 群。证明 $R'[X]/(X^2-t-a t^2)$ 对 $a\in k$ 给出两两不同的相对提升，并求每个这样的提升的相对自同构。

</div>

<div data-mb-exercise="deformation-cotangent-compatible-lift">

**练习 21.7。** 沿用例 21.3 的 $A$，改取 $f_0(x,x)=y$，其余基对为零。证明同一乘法 $m_0+t f_0$ 在每个 $k[t]/(t^r)$（$r\ge2$）上都结合、交换且平坦，形成相容的提升族。具体指出原例的二次结合子哪一项现在消失。

</div>
