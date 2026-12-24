# 第三十三章　把读数平方之后，原来的长记忆还剩多少

一个传感器可能保存原始读数，也可能只保存振动强度，也就是读数的平方。这不是简单地把纵轴换个刻度：平方丢掉了符号，两个相隔很远的读数原来那点微弱相关，要经过新的通道才看得见。把这样的一列强度再做长时间平均，误差究竟还受很远的读数影响吗？本章用高斯多项式分解回答，连临界处多出来的对数也能直接算出。

## 33.1 相关性经过第几次幂，取决于最低的非零项

设 $(X_j)_{j\in\mathbb Z}$ 是实平稳中心高斯序列，$\mathbb E X_j^2=1$，相关函数 $r(k)=\mathbb E X_0 X_k$。采用概率论记号的 Hermite 多项式，由
$$
e^{t x-t^2/2}=\sum_{q=0}^\infty H_q(x)\frac{t^q}{q!}
$$
定义；例如 $H_0=1,\ H_1=x,\ H_2=x^2-1,\ H_3=x^3-3x$。令 $g$ 为中心化的非零实多项式，写成 $g=\sum_{q=m}^Q a_q H_q$，其中 $a_m\ne0$、$m\ge1$。称 $m$ 为 Hermite 秩。阶数是相对于标准高斯正交多项式而言，并不等于 $g$ 的最高次幂或最低单项式次数。

**命题 33.1（不同阶不交叉，同阶恰得一份相关幂）。** 对任意 $k$，
$$
\gamma_g(k)=\operatorname{Cov}(g(X_0),g(X_k))
          =\sum_{q=m}^Q q!a_q^2 r(k)^q .
$$

**证明。** 两个标准联合高斯变量 $U,V$ 相关为 $r$ 时，生成函数乘积的期望是
$$
\mathbb E e^{sU-s^2/2}e^{tV-t^2/2}=e^{rst}.
$$
比较 $s^p t^q$ 的系数即得 $\mathbb E[H_p(U)H_q(V)]=\mathbf 1\{p=q\}q!r^q$。有限阶比较可在原点取偏导，由高斯指数矩控制，不必逐项积分无穷多项。中心化去除了常数项，再按有限展开求协方差。 $\square$

所以原读数的相关是 $r(k)$，中心平方后的相关贡献是 $2r(k)^2$。换句话说，若原相关只有百分之一，它对平方量协方差的影响不是同样的百分之一。

## 33.2 方差到底是按样本量、对数还是幂放大

假设 $r(k)\sim c k^{-\alpha}$，$c>0$、$0<\alpha<1$，取 $B_g=m!a_m^2c^m$、$\delta=m\alpha$，并记 $V_n=\sum_{j=1}^n g(X_j)$。

**定理 33.2（累积方差的三种尺度）。** 在上述设定下 $\gamma_g(k)\sim B_g k^{-\delta}$。若 $0<\delta<1$，则
$$
\operatorname{Var}(V_n)\sim
\frac{2 B_g}{(1-\delta)(2-\delta)}n^{2-\delta}.
$$
若 $\delta=1$，则 $\operatorname{Var}(V_n)\sim 2 B_g n\log n$。若 $\delta>1$，则
$$
n^{-1}\operatorname{Var}(V_n)\longrightarrow
\sigma_g^2=\gamma_g(0)+2\sum_{k\ge1}\gamma_g(k)\ge0.
$$
最后一式说明方差尺度上界和极限常数，为零时不能把它写成正方差等价式。

**证明。** 因为 $r(k)\to0$，命题中的最低非零阶支配正的幂尾，得到协方差等价式。用平稳性逐个数对，
$$
\operatorname{Var}(V_n)=n\gamma_g(0)+2\sum_{k=1}^{n-1}(n-k)\gamma_g(k).
$$
当 $\delta<1$，幂尾的归一化和趋于 $\int_0^1(1-x)x^{-\delta}dx=[(1-\delta)(2-\delta)]^{-1}$。在零附近的和除以 $n^{2-\delta}$ 后至多是常数乘 $\varepsilon^{1-\delta}$，故可先截在 $\varepsilon$ 外用 Riemann 和，再使 $\varepsilon\downarrow0$。当 $\delta=1$，$\sum_{k<n}(n-k)/k=n\log n+O(n)$。在两种发散尺度下，协方差的有限起始段只贡献 $O(n)$，其余段的相对误差任意小。若 $\delta>1$，协方差绝对可和，直接对权 $(1-k/n)_+$ 用支配收敛。 $\square$

这给出样本均值的方差：把显示的结果除以 $n^2$。再开平方才是典型误差的尺度。如果参照[第十九章的分数差分](19_fractional_differencing_and_exact_long_memory.md)，其原读数相关指数是 $\alpha=1-2d$。原读数的相关在这个参数范围内不绝对可和；平方后的远距相关是否可和，则在 $d=1/4$ 处分界。

## 33.3 方差和分布是两道题

如果 $g$ 有非零一次项，所有更高阶的和与一次项不相关，且定理 33.2 给它们严格较小的方差量级：每个高阶项的指数 $q\alpha$ 都大于 $\alpha$，即使达到或跨过一也仍更小。因此归一化 $n^{\alpha/2-1}V_n$ 与 $a_1 n^{\alpha/2-1}\sum_j X_j$ 相差趋零的 $L^2$ 项，一次项是高斯，极限方差为 $2a_1^2c/[(1-\alpha)(2-\alpha)]$。没有一次项时，不能只凭方差给极限命名。下一章专门处理最简单的纯二阶多项式，展示同一个方差计算何时通向高斯，何时通向另一种分布。一般的可和相关条件与 Hermite 秩在 [Breuer–Major 原论文](https://doi.org/10.1016/0047-259X(83)90019-2)中有更完整的极限定理。

## 习题

[查看本章题解](SOLUTIONS.md#第三十三章)

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 两个标准联合高斯变量的相关系数是 $r$。求 $H_2(U)$ 和 $H_4(V)$ 的协方差，并由同一公式求 $H_2(U),H_2(V)$ 的相关系数。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 取 $g(x)=x^4-3$。求其 Hermite 秩与完整协方差公式。若 $\alpha=2/5$，求累积方差的精确首项系数与幂次。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 标准化 $\mathrm{ARFIMA}(0,d,0)$ 后，对任意固定 Hermite 秩 $m$ 求 $n$、$n\log n$、正超线性幂三个方差区间的分界。写出 $m=1,2,3$ 的临界 $d$，包括参数边界处是否允许。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 设 $g_\varepsilon=H_2+\varepsilon H_1$。固定任意非零 $\varepsilon$，哪项决定协方差尾部？当 $\varepsilon\to0$，给出两项贡献同阶的滞后尺度，并解释为什么短记录可能看不出这个秩改变。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 若 $g(x)=x^3$，$\alpha=1/3$，把累积量拆成两项，分别求方差首项，并给出 $n^{-5/6}V_n$ 的极限分布。

</div>
