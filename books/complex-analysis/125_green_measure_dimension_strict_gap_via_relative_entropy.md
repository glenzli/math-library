# 第一百二十五章 Green 测度维数的严格亏损与相对熵判据

第121章证明实逃逸二次多项式的 Green 测度具有精确维数 $\log2/\chi$；第123章又以压力零点得到整个 Cantor Julia 集的维数。二者是否可能恰好相等？本章通过有限符号分布之间的相对熵，证明在 $p(z)=z^2-c$、$c\ge3$ 的参数范围内它们严格不等。关键在于两个不同的实不动点具有不同乘子，从而排除几何 Gibbs 概率等于等概率 Green 测度。

## 125.1 圆柱长度与 Lyapunov 和

仍用 $\Sigma,J,\sigma,\pi_{\rm cod},p,l_w,C$ 的记号。Borel 概率 $\mu$ 在此章表示符号空间的公平 Bernoulli 概率，即 $\mu([w])=2^{-|w|}$。第122章说明它在 $J$ 上的推送恰为 Green 测度。

设 $\phi(\omega)=\log|p'(\pi_{\rm cod}(\omega))|$，$\chi=\int_\Sigma\phi\,d\mu$。由于 $|p'(x)|=2|x|\ge2a>1$ 在 $J$ 上成立，$\phi$ 连续有界且 $\chi>0$。对于 $\omega\in[w]$、$n=|w|$，第122章的导数有界畸变给

$$
\left|-\log l_w-\sum_{j=0}^{n-1}\phi(\sigma^j\omega)\right|\le\log C .
$$

确实，若 $x=\pi_{\rm cod}(\omega)$，则 $f_w(p^n x)=x$，故 $|f_w'(p^n x)|=|(p^n)'(x)|^{-1}$。而 $l_w$ 是 $|f_w'|$ 在 $I$ 上的平均值。同区间上任意两导数模之比至多 $C$，即得上式。由于 $\mu$ 不变，

$$
\left|-\sum_{|w|=n}2^{-n}\log l_w-n\chi\right|\le\log C.
$$

所以典型点的 Lyapunov 指数在平均对数圆柱长度中也出现，区别仅有统一的加性常数。

## 125.2 相对熵等于压力差的线性增长项

对固定 $s\ge0$，令 $\nu_s$ 为第124章的不变 Gibbs 概率，具有常数 $D$ 的双边界。对有限 $n$ 层分布定义相对熵

$$
K_n(\mu\mid\nu_s)=\sum_{|w|=n}2^{-n}\log\frac{2^{-n}}{\nu_s([w])}.
$$

由于所有圆柱质量正，此式有限。由 convex 函数 $t\log t$ 的 Jensen 不等式（用 $\nu_s([w])$ 作权），$K_n\ge0$。另一方面，

$$
\log\nu_s([w])=-nP(s)+s\log l_w+O(1),
$$

其中余项绝对值至多 $\log D$。代入并用上一节的平均长度等式，得到对所有 $n$ 的统一常数界

$$
\left|K_n(\mu\mid\nu_s)-n(P(s)-\log2+s\chi)\right|
\le\log D+s\log C.
$$

由 $K_n\ge0$，令 $n\to\infty$ 得

$$
P(s)\ge\log2-s\chi.
$$

这个压力下界当然也可直接从 Jensen 不等式得到；相对熵的好处在于还能分析发生等号时的测度关系。

## 125.3 有界有限层相对熵强制绝对连续

**引理（圆柱相对熵与绝对连续）。** 设 $\rho,\nu$ 是 $\Sigma$ 上的 Borel 概率，$\nu$ 的每个圆柱质量正，且所有 $n$ 层相对熵 $K_n(\rho\mid\nu)\le M<\infty$，约定质量零的项为零，则 $\rho\ll\nu$。

**证明。** 若 $A$ 为某一级的有限圆柱并，令 $a=\rho(A),b=\nu(A)$。当 $0<b<1$ 时，将 $A$ 内及 $A^c$ 内的熵项分别应用 Jensen 不等式（即分组的对数和不等式），得

$$
K_n(\rho\mid\nu)\ge a\log(a/b)+(1-a)\log((1-a)/(1-b)).
$$

右侧不小于 $a\log(1/b)-\log2$，因为二元熵 $-a\log a-(1-a)\log(1-a)\le\log2$，而 $(1-a)\log(1/(1-b))\ge0$。因此

$$
\rho(A)\le\frac{M+\log2}{\log(1/\nu(A))}.
$$

对于非空真圆柱并，$0<b<1$ 由严格正的圆柱质量保证，空集显然。对满足 $0<\nu(O)<1$ 的相对开集 $O\subset\Sigma$，可写成递增的有限圆柱并之并（圆柱构成可数基）。这些有限并的 $\nu$ 质量不超过 $\nu(O)$，故取单调极限后同样得到右侧关于 $\nu(O)$ 的界。若 $\nu(O)=0$，$O$ 只能为空集。最后若 Borel 集 $E$ 满足 $\nu(E)=0$，由外正则性选开集 $O\supset E$，令 $\nu(O)$ 任意小；以上界给 $\rho(E)=0$。故 $\rho\ll\nu$。

另一条必要事实是：若 $\nu$ 为遍历不变概率，$\rho$ 也不变且 $\rho\ll\nu$，则 $\rho=\nu$。确实，对任意圆柱指标 $f=\mathbf1_{[w]}$，由 Birkhoff 遍历定理，时间平均 $n^{-1}\sum_{j=0}^{n-1} f(\sigma^j\omega)$ 在 $\nu$ 几乎处处趋于 $\int f\,d\nu$；绝对连续性保证在 $\rho$ 几乎处处也成立。用有界收敛及 $\rho$ 不变，得 $\int f\,d\rho=\int f\,d\nu$。因圆柱生成 Borel 集，两概率相等。这里使用的 Birkhoff 定理是已建立的遍历理论结果，不由 Gibbs 界单独推出。

## 125.4 两种不动点乘子排除压力等号

**定理（严格压力不等式）。** 对 $p(z)=z^2-c$、$c\ge3$，有

$$
P(s)>\log2-s\chi\qquad(s>0).
$$

**证明。** 反设某个 $s>0$ 取得等号。由第125.2节，所有有限层 $K_n$ 有统一上界 $\log D+s\log C$。上述引理给 $\mu\ll\nu_s$，而两者均不变，且第124.3节证明 $\nu_s$ 遍历，故 $\mu=\nu_s$。

由 Gibbs 双边界和公平圆柱质量 $2^{-n}$，有

$$
\left|n(\log2-P(s))+s\log l_w\right|\le\log D\qquad(|w|=n).
$$

于是对所有词，$-\log l_w/n$ 一致趋于 $(\log2-P(s))/s$。若 $x$ 是编码全相同符号的固定点（对应每一级字均重复同一个符号），$p^n$ 在 $x$ 的导数为 $p'(x)^n$，由第125.1节长度导数比较即可得到

$$
-\frac{\log l_{w_n}}{n}\longrightarrow\log|p'(x)|.
$$

然而 $p$ 的两个实固定点为 $\beta=(1+\sqrt{1+4c})/2$ 和 $1-\beta$，均在 $J$ 中，分别对应全正和全负符号。它们满足

$$
|p'(\beta)|=2\beta,\qquad |p'(1-\beta)|=2(\beta-1),
$$

二者明显不同。于是两个相同符号词序列的长度增长指数不同，与上述统一极限矛盾。严格不等式得证。

这里排除的不是某一个具体有限层相对熵为零，而是其增长率为零。正是在有界畸变下，零增长率才推出有界相对熵，进一步推出两个遍历测度一致。

## 125.5 集合维数与 Green 测度维数严格分离

第121章的维数公式为 $\dim_H\mu_J=d_G=\log2/\chi$，其中 $\mu_J=(\pi_{\rm cod})_*\mu$。第123章给 $\dim_HJ=s_*$，是压力 $P$ 的唯一零点；且 $P$ 严格递减。将 $s=d_G>0$ 代入严格压力不等式，

$$
P(d_G)>\log2-d_G\chi=0.
$$

所以零点必大于 $d_G$，得到

$$
\boxed{\dim_H\mu_J<\dim_HJ(p)\qquad(p(z)=z^2-c,\ c\ge3).}
$$

这还有一个测度层面的明确结果。Green 测度具有精确维数 $d_G$，由第121章的精确维数判据，存在 $\mu_J$ 满测的 Borel 集 $E$ 使 $\dim_HE\le d_G$（也可对维数上界递减取交）。因 $d_G<s_*$，有 $\mathcal H^{s_*}(E)=0$，从而第124章的 Hausdorff 比较给 $\nu_*(E)=0$。所以 Green 测度与临界压力 Gibbs 概率互相奇异。前者每层有相等的圆柱权重，后者按几何长度赋权；这种局部伸缩差异在无限级别形成真正的测度分离。

以上结论严格限定于本书已构造的实二次 Cantor Julia 系统。在没有验证分离、畸变、遍历性及周期乘子结构的更一般动力系统中，不能不加条件地移植此严格不等式。

## 习题

<div data-mb-exercise="ch125-ex01">

从导数有界畸变和公平 Bernoulli 不变性详细推导平均对数长度等式，并据此直接用 Jensen 证明 $P(s)\ge\log2-s\chi$。

</div>
<div data-mb-exercise="ch125-ex02">

对有限层概率 $p_i,q_i$（$q_i>0$）证明分组对数和不等式，并据此推导第125.3节关于 $\rho(A)$ 的界。说明为什么相对熵的统一上界比增长率趋零的一般假设更强。

</div>
<div data-mb-exercise="ch125-ex03">

给出两个不动点乘子不同导致 Gibbs 等概率不可能的直接证明，明确指出长度比较误差除以 $n$ 后如何消失。

</div>
<div data-mb-exercise="ch125-ex04">

以第123章的压力有限层夹界及已知 Green Lyapunov 指数 $\chi$ 为输入，给出可通过计算有限层长度和证明集合维数大于 Green 维数的严格证书。证明根据本章结论，这种证书在足够大的层数必出现。

</div>
<div data-mb-exercise="ch125-ex05">

对于两个分离的相似缩放，比例 $a,b\in(0,1)$、$a+b<1$。计算 $P(s)$ 及公平测度的 $\chi$。说明当 $a=b$ 时发生维数等号，而当 $a\ne b$ 时严格不等式可仅由严格 Jensen 不等式推出。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十五章)
