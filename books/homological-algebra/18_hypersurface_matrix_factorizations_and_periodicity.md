# 第十八章　把一个超曲面方程分成两张矩阵

第十二章的循环群分解轮流使用两张矩阵，远处的同调计算因此每隔两步重复一次。另一种周期性来自更简单的事实：在原环里两张矩阵的乘积不是零，而是同一个标量方程；等把这个方程置零以后，两个乘积才同时变成零。复形容易写下，正合性却还要返回原环消去那个标量。本章把这两步分开，并说明何时一条原环上的短分解可以反过来产生这两张矩阵。

## 18.1 两次乘积都是同一个方程

设 $S$ 是交换含幺环，$f\in S$ 是非零因子且不是单位，记 $R=S/(f)$。一个**矩阵分解**由两个有限自由 $S$-模 $P_0,P_1$ 和两个映射
$$
A:P_1\longrightarrow P_0,\qquad B:P_0\longrightarrow P_1
$$
组成，满足
$$
AB=f\,1_{P_0},\qquad BA=f\,1_{P_1}.
\tag{18.1}
$$
这里只分解一个固定方程 $f$，不是把某张矩阵分成三角矩阵。用横杠记模 $f$ 的约化。因 $fP_0=AB(P_0)\subseteq A(P_1)$，$M=\operatorname{coker}_S A$ 被 $f$ 杀死，自然是 $R$-模，且等于 $\operatorname{coker}_R\bar A$。两条关系还说明 $A,B$ 都在 $S$ 上单射：例如 $Au=0$ 蕴含 $fu=BAu=0$，而有限自由模可以逐坐标消去 $f$。

**定理 18.1（超曲面上的二周期分解）。** 对 (18.1)，下式为自由 $R$-模分解，其中箭头向右降低同调次数：
$$
\cdots\xrightarrow{\bar A}\bar P_0\xrightarrow{\bar B}
\bar P_1\xrightarrow{\bar A}\bar P_0\longrightarrow M\longrightarrow0.
\tag{18.2}
$$

**证明。** 相邻映射之积模 $f$ 后为零，故是复形。若 $\bar A\bar u=0$，在 $S$ 上取代表 $u$，存在 $v\in P_0$ 使 $Au=fv=ABv$。以 $A$ 的单射性消去 $A$，得到 $u=Bv$，所以 $\bar u$ 落在 $\bar B$ 的像中。若 $\bar B\bar v=0$，同理 $Bv=fu=BAu$，由 $B$ 单射得到 $v=Au$。这给出所有周期位置的正合性，最后的正合性由余核定义保证。$\square$

因此对任何 $R$-模 $N$，应用张量或 Hom 后在正次数仍是周期二，给出 $\operatorname{Tor}^R_{i+2}(M,N)\cong\operatorname{Tor}^R_i(M,N)$ 与 $\operatorname{Ext}^{i+2}_R(M,N)\cong\operatorname{Ext}^i_R(M,N)$（$i\ge1$）。次数零要另看增广；不能把它误当作双向无限复形的一个普通周期位置。

## 18.2 一条短自由分解足以反构

**命题 18.2（由短分解恢复第二张矩阵）。** 若一个 $R$-模 $M$ 作为 $S$-模有正合列
$$
0\longrightarrow P_1\xrightarrow{A}P_0\longrightarrow M\longrightarrow0,
$$
其中 $P_0,P_1$ 有限自由，则存在唯一的 $B$ 使 (18.1) 成立。

**证明。** 因 $fM=0$，$fP_0$ 包含在 $A$ 的像内。给定 $v\in P_0$，用 $A$ 的单射性将 $fv$ 的唯一原像定义为 $Bv$。原像的唯一性保证 $B$ 是 $S$-线性的，且 $AB=f\,1_{P_0}$。再有 $A(BA-f\,1_{P_1})=0$，消去 $A$ 得第二条关系。第一条关系已确定每个 $Bv$，故唯一。$\square$

若 $S$ 是局部环，$f$ 在极大理想 $\mathfrak m$ 内，且 $A,B$ 的条目全在 $\mathfrak m$ 内，则把 (18.2) 再与剩余域 $\kappa=S/\mathfrak m$ 张量时，所有微分为零。因而 $\operatorname{Tor}^R_i(M,\kappa)$ 的维数就是相应位置的自由秩。这是局部最小自由分解的一个直接判据。若矩阵条目中有一个单位，则可能含可直接消掉的自由子复形，不能只看矩阵的总大小来读最小秩。

**例 18.3（截断多项式中的两次乘法）。** 取 $S=k[x]$，$f=x^m$，$A=x^a,\ B=x^{m-a}$，其中 $1\le a<m$。得到 $R/(x^a)$ 的分解，微分依次交替乘 $x^a$ 和 $x^{m-a}$。在 $R=k[x]/(x^m)$ 内，乘 $x^a$ 的核为理想 $(x^{m-a})$，而另一张矩阵的像恰是这个理想。这个例子可直接核对上面的消去论证；不应该在 $R$ 内直接除以已经为零的 $x^m$。

## 习题

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 在例 18.3 取 $m=6,a=2$，写出开头四个自由项及微分；与 $k=R/(x)$ 张量后求所有 $\operatorname{Tor}_i$ 的维数，含 $i=0$。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 设 $R=k[x,y]/(xy)$、$M=R/(x)$、$N=R/(y)$。以 $A=x,B=y$ 写出 $M$ 的周期分解并求 $\operatorname{Tor}^R_i(M,N)$。分别说明正偶数次和正奇数次。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 在 $S=k[x,y]/(xy)$ 取 $f=x^2$ 与 $A=B=x$。虽然两个乘积仍是 $f$，证明模 $f$ 后的周期复形不正合。指出定理的哪一步不能做。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 在 $S=k[x,y,z]_{(x,y,z)}$ 上令 $f=xy-z^2$，取 $A=\begin{pmatrix}x&z\\z&y\end{pmatrix}$，$B=\begin{pmatrix}y&-z\\-z&x\end{pmatrix}$。检查 (18.1)，把余核识别为 $R$ 中的一个理想，并求与剩余域取 Tor 后的各次维数。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 在局部环上若 $A$ 某个条目是单位，说明怎样借基变换把 $A$ 拆为 $1\oplus A'$，以及为什么 $B$ 必随之拆为 $f\oplus B'$。这块 $(1,f)$ 对余核和周期分解各做了什么？

</div>

[查看本章题解](SOLUTIONS.md#第十八章)
