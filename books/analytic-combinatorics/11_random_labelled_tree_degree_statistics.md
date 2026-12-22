# 第十一章　随机带标号树的叶与最大度

桌上有一棵均匀抽到的带标号树。若随手点一个顶点，最可能看到几条边？把目光移到最拥挤的那个顶点，答案又有多大？第九章的 Prüfer 双射把这两问都交给同一次简单抽样：把 $n-2$ 张写着标签的纸条独立投进 $n$ 个盒子。典型点只关心一个盒子的大小，叶数关心有多少空盒，最大度则取决于极少数异常忙碌的盒子。本章从精确概率开始，分别求出这些量的尺度，并指出哪些步骤允许把不同标签近似看成独立、哪些步骤不能。

## 11.1　少数指定顶点：独立极限

取 $n\ge2$，在 $[n]$ 上的所有无根带标号树中等概率抽一棵。记 $D_i$ 为标签 $i$ 的度、$C_i=D_i-1$。Prüfer 字的 $m=n-2$ 个位置是独立均匀标签，因此 $(C_1,\ldots,C_n)$ 是参数 $m;1/n,\ldots,1/n$ 的多项分布，且 $\sum_i C_i=m$。

**命题 11.1（定点占位的 Poisson 极限）。** 对任意固定正整数 $r$，当 $n\to\infty$，$(C_1,\ldots,C_r)$ 的分布趋于 $r$ 个相互独立的参数 $1$ 的 Poisson 变量。

**证明。** 对固定的非负整数 $a_1,\ldots,a_r$，设 $s=\sum_i a_i$、$(m)_s=m(m-1)\cdots(m-s+1)$，并约定 $(m)_0=1$。当 $n>r$ 且 $m\ge s$ 时，从位置中挑出每个指定标签的出现位置，其余位置避开这 $r$ 个标签，概率为
$$
\mathbb P(C_1=a_1,\ldots,C_r=a_r)
=\frac{(m)_s}{n^s\prod_{i=1}^r a_i!}(1-r/n)^{m-s}
\longrightarrow \frac{e^{-r}}{\prod_{i=1}^r a_i!}.
\tag{11.1}
$$
极限质量在所有格点上的和恰为 $1$。给定误差，在极限分布里先圈出一个质量接近 $1$ 的有限格点集；该集的概率由逐点收敛而收敛，集外概率便也受控制。故确有联合分布收敛。这个结论只适用于固定数目的顶点；让 $r=n$ 时，原占位数总和是确定的，不能换为 $n$ 个独立 Poisson 变量。

**例题 11.2（看一个点与看所有点）。** 一个预先指定的顶点其度数趋于 $1+\operatorname{Pois}(1)$，因而一度和二度各以极限概率 $e^{-1}$ 出现。虽然总度恒为 $2n-2$，仍可能有少量远大于均值的顶点；下面的最大度正是在测这部分，而不是再算一次平均度。

## 11.2　叶数：空盒并不独立

令 $L_n=\sum_i I_i$，其中 $I_i=\mathbf 1_{\{C_i=0\}}$。对 $n\ge3$，记
$$
p_n=(1-1/n)^{n-2},\qquad q_n=(1-2/n)^{n-2}.
$$
第二个量是两个指定标签同时缺席的概率。直接展开和的方差便得
$$
\mathbb E L_n=np_n,\qquad
\operatorname{Var}(L_n)=np_n(1-p_n)+n(n-1)(q_n-p_n^2).
\tag{11.2}
$$
由 $1-2/n\le(1-1/n)^2$ 可知协方差非正，因而 $\operatorname{Var}(L_n)\le n/4$。这立刻推出 $L_n/n\to e^{-1}$ 在均方和概率意义下均成立。$n=2$ 时字为空，两个顶点都是叶，不必用 $0^0$ 来解释这一情形。

**命题 11.3（方差首项）。** $\operatorname{Var}(L_n)/n\longrightarrow e^{-1}-2e^{-2}$。

**证明。** 展开自然对数得
$$
\log(q_n/p_n^2)=(n-2)\bigl[\log(1-2/n)-2\log(1-1/n)\bigr]
=-1/n+O(n^{-2}).
$$
故 $(n-1)(q_n-p_n^2)\to-e^{-2}$。代回 (11.2)，另一项趋于 $e^{-1}(1-e^{-1})$，相加即得。即使每对叶指标的协方差只有 $O(1/n)$，一共有二次量级的点对，合起来仍改变了方差的首项。

## 11.3　最拥挤的盒子：对数除以双对数

**定理 11.4（最大度的尺度）。** 令 $\Delta_n=\max_{1\le i\le n} D_i$，则
$$
\frac{\Delta_n}{\log n/\log\log n}\ \longrightarrow\ 1
\quad\text{在概率意义下}.
\tag{11.3}
$$
式中的对数取自然底，且只在充分大的 $n$ 上讨论。

**证明。** 记 $M_n=\max_i C_i$，$b_n=\log n/\log\log n$，则 $\Delta_n=M_n+1$。先看上界：若某盒至少有 $k$ 张纸条，必有 $k$ 个指定位置都选了同一个给定标签。对位置集合和标签作并集上界，得到
$$
\mathbb P(M_n\ge k)\le n\binom{n-2}{k}n^{-k}\le n/k!,
$$
其中 $k>n-2$ 时事件为空。对 $k=\lceil(1+\varepsilon)b_n\rceil$，Stirling 公式给出 $\log(k!)=k\log k-k+O(\log k)=(1+\varepsilon+o(1))\log n$，所以概率趋零。

下界不能把所有盒子当作独立。设 $Y_k=\sum_i\mathbf 1_{\{C_i\ge k\}}$。对 $i\ne j$，给定 $C_i=c$ 时，$C_j$ 是 $\operatorname{Bin}(n-2-c,1/(n-1))$。因此 $u(c)=\mathbb P(C_j\ge k\mid C_i=c)$ 随 $c$ 不增：在同一列 Bernoulli 试验里少取若干项，和只会减小。若 $Z,Z'$ 为 $C_i$ 的独立副本，对任一递增的 $v$，有
$$
2\operatorname{Cov}(v(Z),u(Z))
=\mathbb E[(v(Z)-v(Z'))(u(Z)-u(Z'))]\le0.
$$
取 $v(c)=\mathbf 1_{\{c\ge k\}}$，由条件期望，正好得到两个超阈值指标的协方差非正。故 $\operatorname{Var}(Y_k)\le\mathbb E Y_k$。

取 $0<\varepsilon<1$ 与 $k=\lfloor(1-\varepsilon)b_n\rfloor$。由于 $k=o(\sqrt n)$，
$$
\mathbb P(C_i=k)
=\frac{1}{k!}
  \left(\prod_{j=0}^{k-1}\left(1-\frac{2+j}{n}\right)\right)
  (1-1/n)^{n-2-k}
\sim e^{-1}/k!.
$$
乘积的对数绝对值为 $O((k^2+k)/n)$，所以乘积趋于 $1$。此时 $\log(k!)=(1-\varepsilon+o(1))\log n$，进而 $\mathbb E Y_k\ge n\,\mathbb P(C_i=k)\to\infty$。Chebyshev 不等式给出 $\mathbb P(M_n<k)=\mathbb P(Y_k=0)\le1/\mathbb E Y_k\to0$。上下界对任意小的正 $\varepsilon$ 成立，加一不影响极限。

## 练习

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 取 $n=5$。列出某指定顶点度数为 $1,2,3,4$ 的四个精确概率，并算其均值。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 只用长度为 $2$ 的 Prüfer 字，求四点树叶数的完整分布与方差。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 记 $R_n$ 为二度顶点占比。证明 $R_n\to e^{-1}$ 在均方意义下成立；再求度数至少为三的顶点占比的极限。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 证明对任意两个不同标签 $i,j$ 和任意不同或相同的门槛 $a,b\ge0$，$\mathbb P(C_i\ge a,C_j\ge b)\le\mathbb P(C_i\ge a)\mathbb P(C_j\ge b)$。解释这为何不等价于两个占位数独立。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 设 $k_n=\lfloor\sqrt{\log n}\rfloor$。证明一个指定顶点满足 $C_i\ge k_n$ 的概率趋于零，而至少有一个顶点满足该条件的概率趋于一。不要直接引用定理 11.4 的结论。

</div>

[查看本章题解](SOLUTIONS.md#第十一章)
