# 第九十一章　一般连续标量函数的低维零点集

前面已经将 $\dim X\leq d$ 等价地写成一个函数空间中的逼近性质：从 $X$ 到 $\mathbb R^{d+1}$ 的连续函数总可以通过任意小的一致扰动避开原点。现在我们需要更局部的维数信息：能否选择一个实值连续函数，让它的零点集本身比原空间至少低一维？这种降维机制将使我们能够为任一点挑选边界较低维的开邻域。本章不假设空间有光滑结构，也不依赖微分意义下的横截性，而是以可数稠密试验函数族和 Baire 定理实现这一目标。

## 91.1　紧度量空间连续函数族的可分性

**引理 91.1（一致函数空间可分）。** 对非空紧度量空间 $X$ 和正整数 $m$，$C(X,\mathbb R^m)$ 在一致范数下拥有可数稠密子集。

**证明。** 对每个正整数 $k$，取有限网 $x_{k,1},\ldots,x_{k,N_k}$，使半径 $1/k$ 的开球覆盖 $X$。构造非负连续权重
$$
w_{k,i}(x)=\max(0,1/k-d(x,x_{k,i})),\qquad
\phi_{k,i}(x)=\frac{w_{k,i}(x)}{\sum_jw_{k,j}(x)}.
$$
分母正是因为这些开球覆盖空间；权重和为一，且 $\phi_{k,i}(x)>0$ 时有 $d(x,x_{k,i})<1/k$。对每个 $k$，考虑有限和
$$
g(x)=\sum_{i=1}^{N_k}\phi_{k,i}(x)v_i,\qquad v_i\in\mathbb Q^m.
\tag{91.1}
$$
可能的有理系数列表形成可数集；再对所有正整数 $k$ 取并，整个候选族仍可数。

任取连续 $f:X\to\mathbb R^m$ 与 $\varepsilon>0$。由一致连续性取足够大 $k$，使距离小于 $1/k$ 时函数值差严格小于 $\varepsilon/3$。再选择 $v_i$ 与 $f(x_{k,i})$ 相差小于 $\varepsilon/3$。由于每个正权重对应附近网点，凸组合估计得
$$
\|g(x)-f(x)\|_2\leq
\sum_i\phi_{k,i}(x)\|v_i-f(x)\|_2\leq2\varepsilon/3.
$$
所以该可数族在一致范数下稠密，证毕。

## 91.2　把低维避零条件投影到标量函数空间

假设 $\dim X\leq d$，其中 $d\geq1$。由引理 91.1 取 $C(X,\mathbb R^d)$ 的可数稠密序列 $(f_j)_{j\geq1}$。令 $E=C(X,\mathbb R)$。对正整数 $j,k$，定义
$$
\mathcal V_{j,k}=
\{h\in E:\exists g\in C(X,\mathbb R^d),\
\|g-f_j\|_\infty<1/k,\quad
(h(x),g(x))\ne0\ \forall x\in X\}.
$$

**命题 91.1（测试条件开稠密）。** 每个 $\mathcal V_{j,k}$ 在一致范数空间 $E$ 中开且稠密。

**证明。** 对 $h\in\mathcal V_{j,k}$ 选满足定义的见证 $g$。连续向量 $(h,g)$ 的模在紧空间 $X$ 上有正最小值 $\mu$。若 $\|\widetilde h-h\|_\infty<\mu/2$，则 $(\widetilde h,g)$ 与 $(h,g)$ 的一致距离小于 $\mu/2$，故仍无零点；而 $g$ 对 $f_j$ 的误差没有改变。因此 $\widetilde h\in\mathcal V_{j,k}$，证明开性。

任给 $h_0\in E$、$\varepsilon>0$。考虑映射 $(h_0,f_j):X\to\mathbb R^{d+1}$。由 $\dim X\leq d$ 和定理 69.1，可将它一致逼近为无零点的向量映射 $(h,g)$，误差严格小于 $\min(\varepsilon,1/k)$。每个分量的误差不超过整个向量误差，因此 $\|h-h_0\|_\infty<\varepsilon$，且 $\|g-f_j\|_\infty<1/k$。所以 $h$ 属于 $\mathcal V_{j,k}$，证明稠密性。证毕。

## 91.3　一般标量函数的零点集维数下降

**定理 91.1（低维零点集的稠密性）。** 若紧度量空间 $X$ 满足 $\dim X\leq d$，$d\geq1$，则在 $C(X,\mathbb R)$ 中存在稠密的可数开集交 $\mathcal V$，使每个 $h\in\mathcal V$ 的零点集 $Z(h)=h^{-1}(0)$ 为空或满足
$$
\dim Z(h)\leq d-1.
\tag{91.2}
$$

**证明。** 一致范数函数空间 $E$ 完备。由命题 91.1 及 Baire 定理，
$$
\mathcal V=\bigcap_{j,k\geq1}\mathcal V_{j,k}
$$
稠密。任取 $h\in\mathcal V$。零点集 $F=Z(h)$ 为闭紧集，若为空则结论成立。若非空，任给连续函数 $u:F\to\mathbb R^d$ 与 $\eta>0$，由 Tietze 定理逐坐标延拓到 $X$，得 $\widetilde u$。选择 $j$ 使
$$
\|f_j-\widetilde u\|_\infty<\eta/2,
$$
再选择 $k$ 满足 $1/k<\eta/2$。因 $h\in\mathcal V_{j,k}$，存在 $g$ 满足
$$
\|g-f_j\|_\infty<1/k,\qquad(h(x),g(x))\ne0
\quad\forall x\in X.
$$
在 $F$ 上 $h(x)=0$，所以 $g(x)\ne0$。且
$$
\|g|_F-u\|_{\infty,F}\leq
\|g-f_j\|_\infty+\|f_j-\widetilde u\|_\infty<\eta.
$$
于是 $F$ 上任意到 $\mathbb R^d$ 的连续映射均可被无零点映射任意一致逼近，由定理 70.2 得 $\dim F\leq d-1$。证毕。

此结论只要求可以任意逼近地选出好的标量函数，并不声称每个标量函数的零点集都低维。例如常零函数的零点集就是原空间。Baire 构造使所有可能的向量读数通过一个可数稠密测试族同时得到控制。

## 91.4　用低维零点集分离闭集

**推论 91.1（低维分隔集）。** 若 $d\geq1$ 且 $\dim X\leq d$，对任意两个不交非空闭集 $A,B$，存在闭子集 $F$ 及互不相交开集 $U,V$ 满足
$$
X\setminus F=U\sqcup V,\qquad
A\subseteq U,\quad B\subseteq V,\quad
\dim F\leq d-1
$$
（允许 $F$ 为空）。

**证明。** 取连续函数
$$
h_0(x)=\frac{d(x,A)-d(x,B)}
{d(x,A)+d(x,B)}.
$$
因 $A,B$ 闭不交，分母处处为正，且 $h_0|_A=-1$、$h_0|_B=1$。由定理 91.1 选 $h$ 使其零点集满足 (91.2)，且 $\|h-h_0\|_\infty<1/2$。因此 $h$ 在 $A$ 上负，在 $B$ 上正。设置 $U=\{h<0\}$、$V=\{h>0\}$、$F=\{h=0\}$，立即满足所有条件。证毕。

**推论 91.2（带低维边界的局部开邻域）。** 若 $d\geq1$ 且 $\dim X\leq d$，则对每个点 $x$ 和开邻域 $O$，存在开集 $U$ 满足
$$
x\in U\subseteq\overline U\subseteq O,\qquad
\dim\partial U\leq d-1
$$
（空边界允许）。

**证明。** 若 $O=X$，直接取 $U=X$。否则对闭集 $\{x\}$ 与 $X\setminus O$ 使用推论 91.1 的符号函数 $h$。取 $U=\{h<0\}$。由于 $h$ 连续，$\overline U\subseteq\{h\leq0\}$，又 $h$ 在 $X\setminus O$ 上严格为正，故 $\overline U\subseteq O$。同时 $\partial U\subseteq\{h=0\}$，且边界是闭集，因此由闭子空间维数单调性得所需上界。证毕。

## 习题

[查看本章题解](SOLUTIONS.md#第九十一章)

<div data-mb-exercise="ch91-ex01" data-mb-answer="ch91-ex01-answer">

**练习 91.1（有理网逼近）。** 若 $f:X\to\mathbb R^m$ 在距离小于 $1/k$ 时振荡不超过 $1/10$，且各网点有理读数误差不超过 $1/20$，按 (91.1) 构造的逼近误差至多多少？

</div>

<div data-mb-exercise="ch91-ex02" data-mb-answer="ch91-ex02-answer">

**练习 91.2（保留见证）。** 若 $(h,g)$ 在 $X$ 上的模有下界 $1/5$，而 $\|h-\widetilde h\|_\infty<1/20$，求新向量映射的严格模下界。

</div>

<div data-mb-exercise="ch91-ex03" data-mb-answer="ch91-ex03-answer">

**练习 91.3（一维空间的零点集）。** 对紧度量空间 $X$ 且 $\dim X\leq1$，说明任意实值连续函数都可任意一致逼近为零点集为空或零维的函数。若 $X$ 连通、函数在两点取严格相反符号，且扰动足够小，证明零点集非空。

</div>

<div data-mb-exercise="ch91-ex04" data-mb-answer="ch91-ex04-answer">

**练习 91.4（闭区间分隔）。** 对 $X=[0,1]$，$A=[0,1/4]$、$B=[3/4,1]$，写出一个具体低维分隔集与两侧开集，验证其满足推论 91.1。

</div>

<div data-mb-exercise="ch91-ex05" data-mb-answer="ch91-ex05-answer">

**练习 91.5（控制边界的闭包）。** 设连续实值 $h:X\to\mathbb R$ 在 $x$ 处负、在 $X\setminus O$ 上正，且其零点集维数至多 $d-1$。证明 $U=\{h<0\}$ 的闭包包含于 $O$，边界也至多 $d-1$ 维。

</div>
