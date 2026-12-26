# 第九十五章　有界向量的样本协方差：为什么维数有时还要乘一个对数

许多样本协方差估计需要的并非高斯模型的精确谱律，而是在有限样本下让全部方向的二次型同时接近总体值。对于独立同分布且范数有界的向量，可用独立副本将中心化的随机矩阵和对称化成随机符号和，再使用上一章的非交换矩阵范数界。利用秩一矩阵平方与自身成比例的性质，误差估计将包含总体协方差的算子范数，而非直接粗略使用向量的最大范数平方代替它。最后用坐标抽样的集齐问题说明：有界且各向同性仍不足以保证只用线性维数的样本就得到可逆协方差。

## 95.1　从独立副本到随机符号

设 $x_1,\ldots,x_m\in\mathbb C^n$ 为独立同分布随机列向量，假定 $\|x_i\|_2^2\le L$ 几乎必然，其中 $L>0$。定义
$$
B_i=x_ix_i^*,\qquad \Sigma=\mathbb E B_i,\qquad \widehat\Sigma=\frac1m\sum_i B_i.
$$
这里估计的是未中心化二阶矩；若 $\mathbb E x_i=0$，它就是总体协方差。否则若要估计以样本均值为中心的协方差，还需另外控制均值项。本章不假设向量均值为零。

**引理 95.1（样本协方差的对称化）。** 令 $\epsilon_i$ 为与所有样本独立的对称随机符号，则
$$
e:=\mathbb E\|\widehat\Sigma-\Sigma\|_{\mathrm{op}}
\le\frac2m\,\mathbb E\left\|\sum_{i=1}^m\epsilon_i B_i\right\|_{\mathrm{op}}.
\tag{95.1}
$$

**证明。** 取样本的独立副本 $B_i'$，条件于原样本，由范数凸性，
$$
e\le\frac1m\mathbb E\left\|\sum_i(B_i-B_i')\right\|_{\mathrm{op}}.
$$
由于各对 $(B_i,B_i')$ 相互独立且交换两个成员保持联合律，差值向量的联合分布在任意逐对取负号下不变。因此可在右端加入独立随机符号 $\epsilon_i$ 乘每个差，期望不变。再用三角不等式分成原、副本两个符号和；二者各自具有相同分布，得 (95.1)。证毕。

## 95.2　随机符号的方差受样本本身控制

**定理 95.2（有界样本协方差的期待算子误差）。** 记 $q=4\pi L\log(2n)/m$，则
$$
\mathbb E\|\widehat\Sigma-\Sigma\|_{\mathrm{op}}
\le q+\sqrt{q\,\|\Sigma\|_{\mathrm{op}}}.
\tag{95.2}
$$
更准确的上界为 $[q+\sqrt{q^2+4q\|\Sigma\|_{\mathrm{op}}}]/2$。

**证明。** 条件于全部样本，$B_i$ 为确定正半定矩阵。其平方满足
$$
B_i^2=(x_i^*x_i)B_i\preceq LB_i.
$$
所以在正半定序下，$\sum_i B_i^2\preceq L\sum_i B_i=Lm\widehat\Sigma$，从而平方和的算子范数不超过 $Lm\|\widehat\Sigma\|_{\mathrm{op}}$。应用定理 94.4 的条件 Rademacher 算子范数期望界，
$$
\mathbb E_\epsilon\left\|\sum_i\epsilon_i B_i\right\|_{\mathrm{op}}
\le\sqrt{\pi Lm\log(2n)}\,\|\widehat\Sigma\|_{\mathrm{op}}^{1/2}.
$$
与对称化 (95.1) 合并，再由平方根的凹性、三角不等式，
$$
e\le2\sqrt{\frac{\pi L\log(2n)}m}\sqrt{\mathbb E\|\widehat\Sigma\|_{\mathrm{op}}}
\le \sqrt q\,\sqrt{\|\Sigma\|_{\mathrm{op}}+e}.
$$
两边非负，可平方得到 $e^2-qe-q\|\Sigma\|_{\mathrm{op}}\le0$。求二次式的非负根得精确上界；用 $\sqrt{q^2+4q\|\Sigma\|}\le q+2\sqrt{q\|\Sigma\|}$ 得 (95.2)。证毕。

该证明的核心是一个自洽的期待不等式：误差 $e$ 出现在右边，但只在平方根内部。若只用每个矩阵范数至多 $L$，而不利用秩一平方公式，则可能得到 $L\sqrt{\log n/m}$ 的界；在 $\|\Sigma\|$ 远小于 $L$ 时，(95.2) 的主平方根项可显著更小。

**推论 95.3（期待误差转化为概率及谱区间）。** 若 $E_0=q+\sqrt{q\|\Sigma\|}$，对任意 $0<\delta<1$，有
$$
\Pr(\|\widehat\Sigma-\Sigma\|_{\mathrm{op}}>E_0/\delta)\le\delta.
\tag{95.3}
$$
若 $\Sigma=I_n$，则在概率至少 $1-\delta$ 的事件上，$\widehat\Sigma$ 的全部特征值在 $[1-E_0/\delta,\ 1+E_0/\delta]$ 内。

**证明。** 第一式由 Markov 不等式，第二式由 Hermitian 特征值变分原理，或直接对任何单位 $u$ 应用 $|u^*(\widehat\Sigma-I_n)u|\le\|\widehat\Sigma-I_n\|_{\mathrm{op}}$。证毕。

这里的高概率估计由期待界通过 Markov 转换，因而 $\delta$ 依赖较粗；本章没有证明更精细的指数型协方差尾界。若 $\Sigma=I_n$、$L$ 与 $n$ 同阶且 $m/(n\log n)\to\infty$，(95.2) 给期待算子误差趋零，继而依概率趋零，所以全部谱接近一。

## 95.3　离散各向同性反例与对数样本门槛

各向同性并不保证只需与维数同阶的样本。设 $J$ 均匀取 $\{1,\ldots,n\}$，$\varepsilon$ 为独立对称随机符号，令 $x=\varepsilon\sqrt n e_J$。则 $\mathbb E x=0$，$\mathbb E xx^*=I_n$，$\|x\|^2=n$ 恒成立。对 $m$ 个独立样本，记 $N_j$ 为第 $j$ 个坐标出现的次数，则
$$
\widehat\Sigma=\operatorname{diag}(nN_1/m,\ldots,nN_n/m).
$$
它可逆当且仅当所有坐标均至少出现一次。抽样得到范数恰为 $\sqrt n$ 的向量并不能防止重复落在少数坐标方向。

**定理 95.4（坐标向量样本的可逆门槛）。** 对固定 $0<\eta<1$，若整数样本量 $m_n\ge1$ 满足 $m_n\le (1-\eta)n\log n$，则上述样本协方差的可逆概率趋零；若 $m_n\ge(1+\eta)n\log n$，可逆概率趋一。

**证明。** 令未被抽到的坐标数 $Z=\sum_{j=1}^n \mathbf1_{\{N_j=0\}}$。因独立抽样，
$$
\mathbb EZ=n(1-1/n)^{m_n},\qquad
\Pr(N_i=N_j=0)=(1-2/n)^{m_n}\le(1-1/n)^{2m_n}\quad(i\ne j).
$$
故这些未被抽到的事件两两非正相关，$\operatorname{Var}(Z)\le\mathbb EZ$。若 $m_n\le(1-\eta)n\log n$，利用 $\log(1-1/n)=-1/n+O(n^{-2})$，
$$
\log\mathbb EZ=\log n+m_n\log(1-1/n)
\ge\eta\log n-O((\log n)/n)\longrightarrow\infty.
$$
于是由 Chebyshev，$\Pr(Z=0)\le \operatorname{Var}(Z)/(\mathbb EZ)^2\le1/\mathbb EZ\to0$。

反过来，若 $m_n\ge(1+\eta)n\log n$，则 $\mathbb EZ\le n e^{-m_n/n}\le n^{-\eta}\to0$，由 Markov 知 $\Pr(Z>0)\to0$，因此可逆概率趋一。证毕。

在下侧样本量范围，协方差以趋于一的概率有零特征值，于是 $\|\widehat\Sigma-I_n\|\ge1$。这说明对任意有界各向同性向量作统一控制时，某种 $n\log n$ 量级的样本需求并非单纯由粗糙矩阵范数证明所制造。上侧的可逆结论仅表明每个坐标出现了至少一次，它并不保证所有出现次数接近 $m/n$；而算子范数误差趋零是更强的要求。

## 习题

[查看本章题解](SOLUTIONS.md#第九十五章)

<div data-mb-exercise="ch95-ex01">

**习题 95.1。** 对 $B=xx^*$，直接由二次型证明 $B^2=\|x\|^2B$ 及 $B^2\preceq LB$ 当 $\|x\|^2\le L$。若 $x=0$，两式是否仍成立？

</div>

<div data-mb-exercise="ch95-ex02">

**习题 95.2。** 对各向同性 $\Sigma=I_n$ 且 $\|x\|^2\le n$ 的样本，若希望 (95.2) 的期待算子误差不超过 $\varepsilon$（$0<\varepsilon\le1$），给出一个显式充分的样本量。

</div>

<div data-mb-exercise="ch95-ex03">

**习题 95.3。** 若 $\Sigma=I_n$、$L=n$，取 $m=n(\log n)^2$（取整数），求 (95.2) 及 (95.3) 对任意固定 $\delta$ 的误差量级，并说明它为何趋零。

</div>

<div data-mb-exercise="ch95-ex04">

**习题 95.4。** 在坐标抽样例中，计算任意一个固定坐标的样本协方差对角元素的期望与方差；再说明为什么单个对角元素的方差趋零仍不足以证明所有特征值同时逼近一。

</div>

<div data-mb-exercise="ch95-ex05">

**习题 95.5。** 对坐标抽样例，若 $m_n=\lfloor n\log n-cn\rfloor$（$c>0$ 固定），证明 $\mathbb EZ\to e^c$，并用定理 95.4 证明中同一方差界得到可逆概率的 $\limsup$ 上界，说明它并不确定临界窗口的精确极限。

</div>
