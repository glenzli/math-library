# 第一百五十一章　主角、Plücker 内积与子空间度量

等维子空间可由正交归一基及其单位外向量所在的直线表示；前者用于定义各个主角，后者用于在外幂空间中定义子空间距离。本章建立主角、正交投影差与单位 Plücker 外向量内积之间的关系，证明这些度量之间满足定量不等式，同时说明单个距离标量一般不能确定全部主角。

## 151.1 单位 Plücker 外向量的内积

设 $H$ 是 $n$ 维实内积空间，$1\le k\le n$，取两个 $k$ 维子空间 $E,F$。分别选择它们的正交归一基 $u_1,\ldots,u_k$ 和 $v_1,\ldots,v_k$，定义
$$
\alpha=u_1\wedge\cdots\wedge u_k,\qquad
\beta=v_1\wedge\cdots\wedge v_k.
$$
外幂内积下二者均为单位向量。改换同一子空间的一组正交归一基，外向量仅可乘以 $1$ 或 $-1$，所以由它们张成的外幂直线并不依赖所选基。

记 $U=(u_1,\ldots,u_k)$、$V=(v_1,\ldots,v_k)$。由第27章的主角定义，将交叉矩阵 $U^{\mathsf T}V$ 的奇异值写为 $\cos\theta_1\ge\cdots\ge\cos\theta_k\ge0$，其中 $0\le\theta_1\le\cdots\le\theta_k\le\pi/2$。

**命题 151.1（Plücker 内积与主角）。** 单位外向量的内积满足
$$
\langle\alpha,\beta\rangle=\det(U^{\mathsf T}V),\qquad
|\langle\alpha,\beta\rangle|=\prod_{i=1}^k\cos\theta_i.
\tag{151.1}
$$

**证明。** 外幂内积的 Gram 行列式公式给出第一个等式。对 $U^{\mathsf T}V$ 作奇异值分解，行列式绝对值等于奇异值之积，包含奇异值为零的情况，故得到第二式。$\square$

如果为 $E,F$ 分别指定取向，并选择与之相容的基，则 $\det(U^{\mathsf T}V)$ 的正负依赖所选取向。若只研究无取向子空间，则应取绝对值。若某个主角为 $\pi/2$，该乘积即为零，因而两个外幂直线正交；这一结论不依赖其余主角。

## 151.2 投影距离与 Plücker 距离

令 $P_E,P_F$ 为向 $E,F$ 的正交投影。定义
$$
\begin{aligned}
d_{\max}(E,F)&=\|P_E-P_F\|_2,\\
d_{\mathrm{ch}}(E,F)&=\frac1{\sqrt2}\|P_E-P_F\|_F,\\
d_{\mathrm{Pl}}(E,F)&=\sqrt{1-|\langle\alpha,\beta\rangle|^2}.
\end{aligned}
$$
前两者由子空间对应的正交投影矩阵的范数差定义，第三者由单位 Plücker 外向量所在的直线定义。

**定理 151.2（三种子空间度量的主角公式）。** 上述三种距离均是 $\mathrm{Gr}(k,H)$ 上的度量，并满足
$$
d_{\max}=\max_i\sin\theta_i,\qquad
d_{\mathrm{ch}}=\left(\sum_i\sin^2\theta_i\right)^{1/2},\qquad
d_{\mathrm{Pl}}=\left(1-\prod_i\cos^2\theta_i\right)^{1/2}.
\tag{151.2}
$$

**证明。** 第一个公式由第27章等维子空间的投影差主角表示得到；若所有主角为零，则两个空间相等，投影差也为零。对于第二式，因两个投影均自伴且幂等，
$$
\begin{aligned}
\|P_E-P_F\|_F^2
&=\operatorname{tr}P_E+\operatorname{tr}P_F-2\operatorname{tr}(P_EP_F)\\
&=2k-2\|U^{\mathsf T}V\|_F^2
=2\sum_i\sin^2\theta_i.
\end{aligned}
$$
第三式直接来自 (151.1)。度量性质方面，$E\mapsto P_E$ 是单射，$d_{\max}$ 和 $d_{\mathrm{ch}}$ 由矩阵范数距离拉回，因而满足非负性、对称性、三角不等式与分离性。

对第三种距离，在外幂空间 $\bigwedge^k H$ 记 $P_\alpha=\alpha\alpha^*$、$P_\beta=\beta\beta^*$ 为相应直线投影（这里 $*$ 仅在矩阵伴随记号中出现）。对秩一正交投影进行相应的迹计算，得到
$$
\frac1{\sqrt2}\|P_\alpha-P_\beta\|_F
=\sqrt{1-|\langle\alpha,\beta\rangle|^2}=d_{\mathrm{Pl}}.
$$
第150章的 Plücker 单射性表明子空间到相应外幂直线的映射是单射，因此 $E\mapsto P_\alpha$ 也是单射，所得拉回距离也是度量。$\square$

由此得 $d_{\max},d_{\mathrm{Pl}}\le1$，而 $d_{\mathrm{ch}}\le\sqrt{k}$。当 $k=1$ 时三种距离恰好一致，因为只有一个主角；当 $k>1$ 时它们一般不同。

## 151.3 子空间度量的比较界

**定理 151.3（子空间度量的比较不等式）。** 对任意等维子空间 $E,F$，
$$
d_{\max}\le d_{\mathrm{Pl}}
\le d_{\mathrm{ch}}\le\sqrt{k}\,d_{\max}.
\tag{151.3}
$$

**证明。** 令 $a_i=\sin^2\theta_i\in[0,1]$，则 $d_{\max}^2=\max_i a_i$、$d_{\mathrm{ch}}^2=\sum_i a_i$、$d_{\mathrm{Pl}}^2=1-\prod_i(1-a_i)$。对任意固定 $j$，$\prod_i(1-a_i)\le1-a_j$，故 $1-\prod_i(1-a_i)\ge\max_i a_i$。另一方面对两个数 $a,b\in[0,1]$ 有
$$
1-(1-a)(1-b)=a+b-ab\le a+b.
$$
递推使用该不等式，得到 $1-\prod_i(1-a_i)\le\sum_i a_i$。最后，$\sum_i a_i\le k\max_i a_i$。将全部不等式取平方根得 (151.3)。$\square$ 等号条件可进一步由这些界读出：设 $M=\max_i a_i$。若 $M=1$，则 $d_{\max}=d_{\mathrm{Pl}}=1$；若 $M<1$，固定满足 $a_j=M$ 的指标，由 $1-\prod_i(1-a_i)=M+(1-M)(1-\prod_{i\ne j}(1-a_i))$，知两距离相等当且仅当其余 $a_i$ 全为零。对于 $d_{\mathrm{Pl}}\le d_{\mathrm{ch}}$，若至多一个 $a_i$ 为正，显然取等；若至少两个正，先合并这两个指标时即有严格差 $ab>0$，其后逐次合并仍有 $1-(1-u)(1-a)\le u+a$，故最终严格不等。最后 $d_{\mathrm{ch}}=\sqrt{k}d_{\max}$ 当且仅当全部 $a_i=M$。

在固定 $k$ 下，这些度量诱导相同的收敛概念。具体地，假设一列 $k$ 维子空间 $E_j$ 与目标 $E$ 的任一上述距离趋零，由 (151.3) 可得另外两种距离也趋零。但三种距离各自对主角的依赖方式不同，单个标量仍不能在一般情况下恢复全部主角。

例如在 $\mathbb R^4$ 中，取
$$
E=\operatorname{span}(e_1,e_2),\quad
F=\operatorname{span}(e_3,e_2),\quad
G=\operatorname{span}(e_3,e_4).
$$
对 $E,F$，主角为 $0,\pi/2$；对 $E,G$，主角为 $\pi/2,\pi/2$。两组的 $d_{\mathrm{Pl}}$ 与 $d_{\max}$ 均等于一，然而 $d_{\mathrm{ch}}$ 分别为一与 $\sqrt2$。单个距离标量一般不能确定全部主角；上述度量等价仅说明收敛与定量界的一致性，不意味着各距离相等。

## 习题

<div data-mb-exercise="ch151-ex01">

**151.1** 在 $\mathbb R^3$ 中取 $E=\mathbb R e_1$，$F=\mathbb R(3e_1+4e_2)$。求唯一主角的余弦与正弦，并计算三种子空间距离，检验一维时的一致性。

</div>

<div data-mb-exercise="ch151-ex02">

**151.2** 在 $\mathbb R^4$ 中取 $E=\operatorname{span}(e_1,e_2)$，$F$ 由 $(3e_1+4e_3)/5$ 和 $(5e_2+12e_4)/13$ 张成。求单位外向量内积的绝对值及三个距离的精确值。

</div>

<div data-mb-exercise="ch151-ex03">

**151.3** 在 $\mathbb R^4$ 取 $E=\operatorname{span}(e_1,e_2)$、$F=\operatorname{span}(e_1,e_3)$。求两个单位外向量的内积，解释即使交集有一维，Plücker 距离也可以达到一。

</div>

<div data-mb-exercise="ch151-ex04">

**151.4** 假设两个 $k$ 维子空间只有一个主角可能非零，其余均为零，证明 (151.3) 的前三个距离在此时完全相等。

</div>

<div data-mb-exercise="ch151-ex05">

**151.5** 对固定的 $k$ 维子空间 $E$ 与一列同维数子空间 $F_j$，若已知 $d_{\mathrm{Pl}}(E,F_j)\le1/j$（$j\ge1$），求其余两种距离的统一显式误差上界，并说明为何两种距离也趋零。

</div>
