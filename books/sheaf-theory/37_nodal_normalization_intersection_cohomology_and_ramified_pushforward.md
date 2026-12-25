# 第三十七章　结点的两条分支怎样改变交叉上同调

把一条光滑曲线上的两点粘在一起，可以制造一个新的全局圈；把同一个圆盘绕原点作有限次覆盖，则会制造单值化，却未必添上全局拓扑。上一章的中间延拓能同时处理这两种看似不同的现象。本章先算结点曲线的常值与交叉上同调，再在分歧覆盖中看见：原点的茎即便不变，整份层在不同系数下也可以有不同的分裂性质。

## 37.1　正规化将两个分支分开

设 $X$ 为紧致复曲线，奇点仅为有限个普通结点，取复解析拓扑。记 $j:U=X_{\rm reg}\hookrightarrow X$，$\nu:\widetilde X\to X$ 为正规化，固定系数域 $k$。普通结点有两条圆盘分支，由局部模型 $zw=0$ 可见。在结点 $p$ 的足够小邻域内，开层是两个穿孔圆盘的无交并，正规化将两分支分别变成整圆盘。对 $U$ 上的常值系统 $\underline{k}_U$，两个穿孔盘的单值化都是恒等。

**命题 37.1（曲线的交叉复形）。** 在通常的复维一归一化下，
$$
 IC_X=j_{!*}(\underline{k}_U[1])
      \simeq(\nu_*\underline{k}_{\widetilde X})[1].
\tag{37.1}
$$
定义 $IH^q(X;k)=\mathbb H^{q-1}(X,IC_X)$，则 $IH^q(X;k)\cong H^q(\widetilde X;k)$。

**证明。** 先比较普通直像。限制到开层给出 $\nu_*\underline{k}_{\widetilde X}\to j_*\underline{k}_U$。在结点的茎上，两份穿孔圆盘的常值各自唯一延到对应的整圆盘。在光滑点两者同为常值层。这条自然映射逐茎为同构。

再按定理 36.1 核对三种反常延拓。每个结点处的 $i_p^*Rj_*\underline{k}_U$ 由式 (36.1) 在两条分支上分别计算后取直和，故零次与一次各为 $k^2$。相应的局部化三角 (36.3) 给出零延拓、普通直像和导出直像移位后的余茎。特别是普通直像移位的茎集中在 $-1$ 次，余茎集中在 $1$ 次。对全部结点用第三十六章的拼接判据，三种延拓都在反常心中。普通短正合列 $0\to j_!\underline{k}_U\to j_*\underline{k}_U\to i_*W_0\to0$ 可逐茎验证，其中 $i$ 为结点集的闭嵌入，$W_0$ 是各点的零次直像茎。令 $W_1$ 为各点的 $R^1j_*$ 茎。平移第一列，并对 $Rj_*\underline{k}_U$ 取普通截断，就像 (36.4) 一样给反常心中的满射和单射

$$
j_!\underline{k}_U[1]\twoheadrightarrow (j_*\underline{k}_U)[1]\hookrightarrow Rj_*\underline{k}_U[1].
$$

其核与余核分别是 $i_*W_0$、$i_*W_1$，所以中间延拓就是 $(j_*\underline{k}_U)[1]$，得到 (37.1)。

最后，任一点有一族足够小的邻域，其正规化反像是一个或两个开圆盘。由[常值层比较](08_cech_complexes_and_comparison.md#85-常值层与奇异上同调)，每个圆盘的常值层无环。有限个不交分支上的截面和内射分解逐分支计算，故它们的并也无环。由命题 9.1，$R^q\nu_*\underline{k}_{\widetilde X}=0$ 对 $q>0$ 成立。Leray 比较遂给出 $H^q(X,\nu_*\underline k)\cong H^q(\widetilde X;k)$。按 $H^{q-1}(C[1])=H^q(C)$ 换回超上同调的次数即可。$\square$

常值层本身不同：在结点处它将两个分支的值约束成相同。若只一个结点 $p$，逐茎便有
$$
 0\longrightarrow \underline{k}_X
 \longrightarrow \nu_*\underline{k}_{\widetilde X}
 \xrightarrow{\ (c_1,c_2)\mapsto c_1-c_2\ } k_p
 \longrightarrow0,
\tag{37.2}
$$
其中 $k_p=i_*k$ 为点层，差值使用固定的分支次序。若 $\widetilde X=\mathbf P^1(\mathbb C)$ 且识别两个不同点得到 $X$，全局截面的差值映射是零，因为 $\widetilde X$ 连通、两值相同。$\mathbf P^1(\mathbb C)$ 同胚于 $S^2$，第 8.5 节将其常值层的上同调化为奇异上同调。球面的一枚零胞腔与一枚二胞腔给出自由同调群 $\mathbb Z$，集中在次数 $0,2$，取 $k$ 系数的上同调亦集中于这两次。于是 (37.2) 的长正合列给出以下各群，其余次数均为零。 [《代数拓扑》第七章的胞腔计算](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/algebraic-topology/07_cellular_homology.md) · [定理 8.1](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/algebraic-topology/08_cohomology_and_products.md)

$$
 H^0(X;k)=k,\quad H^1(X;k)=k,\quad H^2(X;k)=k,
 \qquad IH^0(X;k)=k,\quad IH^1(X;k)=0,\quad IH^2(X;k)=k.
$$
新的普通一次类正来自「两个分支的差」，并不来自正规化的一条已有闭路。

## 37.2　一次分歧，端点茎仍只看不变向量

令 $f:\Delta\to\Delta$、$f(z)=z^m$，$m\ge2$。在穿孔目标圆盘上，$f$ 是 $m$ 重覆盖，局部系统 $\mathcal L=(f_*\underline{k})|_{\Delta^\times}$ 的纤维为 $k^m$，单值化把 $m$ 个根的位置循环移位。以原点为中心的半径 $s$ 的圆盘，其原像是半径 $s^{1/m}$ 的圆盘。开层每点有可均匀覆盖的小邻域，原像由 $m$ 份与该邻域同胚的开圆盘组成。由圆盘无环性和命题 9.1，高次直像各茎都为零，普通直像的原点茎则为 $k$。限制到穿孔层时，这个 $k$ 恰映为常向量 $(c,\ldots,c)$，即单值化不变的那条线。所以

$$
 Rf_*\underline{k}[1]
   \simeq (f_*\underline{k})[1]
   \simeq j_{!*}(\mathcal L[1]).
\tag{37.3}
$$
这里最后一步可由直接检查 $f_*\underline{k}\to j_*\mathcal L$ 的茎上同构后再用定理 36.1 得到，不需要对一般分歧映射调用分解定理。

取 $k=\mathbb C$ 时，循环移位用离散 Fourier 基分解成 $m$ 个一维系统。其中特征值一给整圆盘的常值层 $[1]$；其余特征值的 $T-1$ 可逆，三个延拓都相同，且原点的茎、余茎均为零。这说明 $Rf_*\underline{k}[1]$ 虽然在开层秩为 $m$，原点茎仍只从一个平凡系统来。

但在 $\operatorname{char}k=p$ 且 $m=p$ 时，移位矩阵的循环向量给
$$
 k^p\simeq k[T]/(T^p-1)=k[T]/((T-1)^p).
$$
它仍有一维的不变空间，却没有将这条平凡线分裂出去的等变投影：若 $\rho:k^p\to k$ 与移位相容，那么标准基在 $\rho$ 下的值全相同，而不变向量 $(1,\ldots,1)$ 的像是 $p$ 乘这一值，等于零。也可从局部环 $k[T]/((T-1)^p)$ 没有非平凡幂等元看出这个循环模不可直和分解。若整体反常层存在与有理或复系数情形相同的直和分解，限制到开层就会产生此类等变投影，矛盾。因而同一个原点茎不代表相同的分裂行为。

## 习题

[查看本章题解](SOLUTIONS.md#第三十七章)

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 对识别 $\mathbf P^1$ 上两点所得的结点曲线，写出 (37.2) 的关键全局长正合段，说明普通一次类来自哪里，以及到交叉上同调的自然映射在次数一、二分别做什么。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 若 $X$ 是两条不同的 $\mathbf P^1$ 在一点横交的并，计算 $H^q(X;k)$ 和 $IH^q(X;k)$。解释与上一题的普通一次群差异。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 对复系数的 $f(z)=z^3$，明写循环移位的三个特征向量，描述三个中间延拓中哪些在原点茎为零。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 对 $f(z)=z^2$ 取 $k=\mathbb F_2$。计算 $T-1$ 的核与余核，写出 (37.3) 在原点的茎与余茎，并证明平凡的秩一开层子系统不是直和因子。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 对结点有理曲线，光滑部分等于 $\mathbb C^\times$。取其上单值化为 $\lambda\ne1$ 的秩一系统 $\mathcal L$，求 $IC_X(\mathcal L)=j_{!*}(\mathcal L[1])$ 的交叉上同调各群。

</div>
