# 第三十九章　Alexander 模的两条闭路之间还能留下怎样的分式链接数

Alexander 多项式只保存呈示矩阵的行列式，而 Alexander 模进一步保留生成元及关系。然而，模中的闭路还携带一种配对，它取值不是整数，而是有理函数模去 Laurent 多项式。我们从 Seifert 矩阵的逆直接构造这份读数，证明它非退化并且在增加、删去曲面把手时保持不变。重点是完全可计算的代数构造。

## 39.1 Laurent 环上的 Hermitian 配对

沿用[第 8 章的列呈示约定](08_infinite_cyclic_cover_and_alexander_polynomial.md)，令 $V$ 为一张亏格 $g$ 的 Seifert 曲面的 $2g$ 阶矩阵，设

$$
\Lambda=\mathbb Z[t,t^{-1}],\quad
M=V-tV^{\mathsf T},\quad
A=\Lambda^{2g}/M\Lambda^{2g}.
$$

在 $\Lambda$ 和其分式域 $Q=\mathbb Q(t)$ 上引入对合 $\overline{f(t)}=f(t^{-1})$。矩阵的共轭转置记为 $C^*=\bar C^{\mathsf T}$，并且 $M^*=-t^{-1}M$。因 $\det M(1)=1$，$M$ 在 $Q$ 上可逆。记

$$
B=(t-1)M^{-1}.
\tag{39.1}
$$

这个矩阵满足 $B^*=B$：确实 $B^*=(t^{-1}-1)(-tM^{-1})=B$。对列向量 $x,y\in\Lambda^{2g}$，定义

$$
\boxed{
\mathcal B([x],[y])=[x^*By]\in Q/\Lambda .
}
\tag{39.2}
$$

这里右端的方括号是按 Laurent 多项式取商，左端的方括号是按关系子模取商。两种商是不同对象。

若把 $y$ 换成 $y+Mw$，增加的项为 $x^*(t-1)w\in\Lambda$；若把 $x$ 换成 $x+Mw$，增加项为 $w^*M^*By=-t^{-1}(t-1)w^*y\in\Lambda$。因此 (39.2) 不依赖两输入的代表。它第一变量共轭线性、第二变量线性，且

$$
\mathcal B([y],[x])=\overline{\mathcal B([x],[y])}.
$$

这就是本文符号约定下的 Seifert 矩阵 Blanchfield 配对模型。我们将验证它定义一个纽结的不变量；本章不另外证明从无限循环覆盖上的链定义出发与此矩阵模型等价的几何识别定理。

## 39.2 为什么分式链接读数不会漏掉任何非零类

先观察 $t-1$ 在 $A$ 上为可逆算子。记 $D=\det M$，由伴随矩阵恒等式 $D I=M\operatorname{adj}(M)$ 可知 $DA=0$。又 $D(1)=1$，故存在 $h\in\Lambda$ 使 $D=1+(t-1)h$。因此在 $A$ 上，$-(t-1)h=1$，乘 $-h$ 就是乘 $t-1$ 的逆。同理适用于行模 $\Lambda^{1\times 2g}/\Lambda^{1\times 2g}M$。

**定理 39.1（完美性）。** 映射

$$
[x]\longmapsto\big([y]\mapsto\mathcal B([x],[y])\big)
$$

是从 $A$ 到 $\operatorname{Hom}_\Lambda(A,Q/\Lambda)$ 的共轭线性双射。

**证明。** 先证明右变量无根基。若 $\mathcal B([x],[y])=0$ 对一切 $[x]$ 成立，逐一取标准坐标列即得 $By\in\Lambda^{2g}$，故 $(t-1)y=MBy\in M\Lambda^{2g}$。由上面 $t-1$ 的可逆性，$[y]=0$。Hermitian 对称性给第一变量也无根基，于是定理中的映射单射。

对任一 $\Lambda$-线性函数 $\ell:A\to Q/\Lambda$，选择它在标准生成元上取值的分式代表，写为行向量 $r\in Q^{1\times 2g}$。线性函数杀掉所有关系恰等价于 $rM=a\in\Lambda^{1\times 2g}$，所以 $r=aM^{-1}$。因 $D=1+(t-1)h$，有

$$
a=(t-1)(-ha)+Da.
$$

取列向量 $x$ 使 $x^*=-ha$，则 $r-x^*B=DaM^{-1}=a\,\operatorname{adj}(M)$ 为 Laurent 整系数行。因此它们对每个 $[y]$ 取同一商值，即 $\ell=\mathcal B([x],\cdot)$。这证明满射。$\square$

这里 $Q/\Lambda$ 不是域也不是向量空间。特意检查了整 Laurent 商中的满射，而不是只在分式域上证明矩阵可逆；后者并不能自动给出商模中的完美性。

## 39.3 Seifert 换基与扩增不改变配对

[第 9 章](09_classical_knot_signature_and_mirrors.md) 已说明同一有向结的 Seifert 矩阵由整可逆合同与两种基本扩增及其逆连接（$S$-等价定理）。

对于 $V'=U^{\mathsf T}VU$，其中 $U$ 为整可逆矩阵，$M'=U^{\mathsf T}MU$。从 $A'$ 到 $A$ 取同构 $[x']\mapsto[U^{-\mathsf T}x']$；它将 $M'$ 的关系列映到 $M$ 的关系，且逆映射也由整可逆矩阵给出。由于 $B'=U^{-1}BU^{-\mathsf T}$，配对值在该同构下相同。

再考虑一份扩增

$$
\widehat V=
\begin{pmatrix}
V&u&0\\
v^{\mathsf T}&c&\epsilon\\
0&1-\epsilon&0
\end{pmatrix},
\quad\epsilon\in\{0,1\},
$$

则

$$
\widehat M=
\begin{pmatrix}
M&a&0\\ b^{\mathsf T}&d&h_0\\
0&k_0&0
\end{pmatrix},
\quad
\begin{aligned}
a&=u-tv,\quad b=v-tu,\\
d&=(1-t)c,\\
h_0&=\epsilon-t(1-\epsilon),\\
k_0&=1-\epsilon-t\epsilon .
\end{aligned}
\tag{39.3}
$$

$h_0,k_0$ 都是 Laurent 单位（取值只能是 $1$ 或 $-t$）。最后一列关系先杀掉倒数第二个生成元，倒数第二列再把最后一个生成元写为旧生成元的线性组合。旧列余下的关系恰为 $M$ 的各列。故旧生成元的包含给 $A\cong\widehat A$。

为了检查这不只是一个模同构，求 $\widehat M(X,p,q)^{\mathsf T}=(Y,0,0)^{\mathsf T}$。最后一行 $k_0p=0$ 给 $p=0$，首块行于是给 $X=M^{-1}Y$。这说明 $\widehat M^{-1}$ 的旧坐标方块恰为 $M^{-1}$。由 (39.1)、(39.2)，两旧生成元之间的配对与扩增前完全相同。旧生成元已张成扩增模，所以整个配对均被保留。

因每一步 $S$-等价操作保持配对，配对的同构类是结的不变量；不同曲面或基中矩阵的具体条目则不必相同。

## 39.4 三叶结与镜像的配对

取第 9 章的三叶结矩阵 $V_T=\begin{pmatrix}-1&1\\0&-1\end{pmatrix}$。则

$$
M=\begin{pmatrix}t-1&1\\-t&t-1\end{pmatrix},
\quad D=t^2-t+1,\quad
B=\frac{t-1}{D}\begin{pmatrix}t-1&-1\\t&t-1\end{pmatrix}.
$$

关系的第一行、第二行合起来给 $e_1=-(t-1)e_2$、$De_2=0$，消元显示 $A\cong\Lambda/(D)$，以 $[e_2]$ 为循环生成元且其全部关系恰为 $D$。生成元的配对读数为

$$
\mathcal B([e_2],[e_2])
=\left[\frac{(t-1)^2}{D}\right]
=\left[-\frac tD\right].
\tag{39.4}
$$

它在 $Q/\Lambda$ 中非零。分母 $D$ 不是 Laurent 单位，且不能整除 $t$。

对镜像，采用第 9 章的定向约定，$V_{\rm mir}=-V^{\mathsf T}$，故 $M_{\rm mir}=-M^{\mathsf T}=t\bar M$，$B_{\rm mir}=-B^{\mathsf T}=-\bar B$。模间共轭 $[x]\mapsto[\bar x]$ 是共轭线性双射，满足

$$
\mathcal B_{\rm mir}([\bar x],[\bar y])
=-\overline{\mathcal B([x],[y])}.
$$

镜像的 Alexander 多项式仍然相同，但配对同一读数出现符号及层移反向。这种额外结构将在下一章用来读出 Seifert 形式中的半维相消空间。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 如果 $D=t^2-t+1$，给出 $\Lambda/(D)$ 中乘 $t-1$ 的显式逆，并证明 $\Lambda/(D)$ 的 $t-1$ 整除不需要增加 Laurent 环的其他分母。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 对三叶结的上述 $M$，用列关系消元证明 $[e_2]$ 的全部关系是 $(D)$。算出 $\mathcal B([e_1],[e_2])$ 与 $\mathcal B([e_2],[e_1])$，检查模 Laurent 商的 Hermitian 性。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 取任意整数 $c$、$\epsilon=1$，对零尺寸 Seifert 矩阵作一次 (39.3) 扩增。写出 $\widehat M$，求其行列式，证明扩增模和配对都为零。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 将曲面定向反向得到 $V^{\mathsf T}$，证明其 Alexander 模与原模由共轭线性映射对应，并写出配对在此同构下的确切公式；与镜像公式比较。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 在三叶结的循环呈示上令 $t=-1$，得到群 $A/(t+1)A$。把 (39.4) 在 $-1$ 处求值模整数，说明定义良好且非退化。只讨论这个由矩阵特殊化得到的有理数模整数配对，不要求识别其与三维流形常用链接形式的归一化关系。

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
