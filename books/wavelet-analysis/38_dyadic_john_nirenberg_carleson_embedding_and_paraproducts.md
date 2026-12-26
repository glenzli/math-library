# 第三十八章　一次平均振荡为什么已有指数尾界，Carleson 树能量又怎样控制副乘积

上一章证明 dyadic BMO 的平方振荡精确对应局部 Haar 系数平方能量。现在从较弱的一次振荡出发，用二进停止区间递归得到指数型大偏差测度界，从而证明两种 BMO 半范数等价。接下来证明 Carleson 嵌入不等式，将系数树能量约束转化为对任意 $L^2$ 函数的乘法加权控制，并给出 Haar 副乘积算子的充要有界性判据（在本章假设的有限区间上）。

## 38.1　一次平均振荡的二进停止区间

继续取 $[0,1)$ 的固定二进网格。设 $f\in L^1$，记
$$
 M=\|f\|_{\mathrm{BMO}_{d,1}}<\infty .
$$
若 $M=0$，根区间上的 $|f-f_{[0,1)}|$ 积分为零，所以 $f$ 几乎处处为常数。下面假设 $M>0$。

固定任一二进区间 $I$，选出 $I$ 内按包含关系极大的严格二进子区间 $J$，满足
$$
 \frac1{|J|}\int_J|f-f_I|\,dx>2M.
 \tag{38.1}
$$
根区间自身的平均不超过 $M$，不满足停止条件；任何满足条件的严格子区间均有一个极大者（向上检查有限个祖先）。不同极大者不交。

**引理 38.1（停止区间总长度与平均跳跃）。** 这些停止区间满足
$$
 \sum_J|J|\le\frac{|I|}{2},
 \qquad |f_J-f_I|\le4M .
 \tag{38.2}
$$
且在这些区间并集以外的 $I$ 中，几乎处处 $|f-f_I|\le2M$。

**证明。** 对不交区间应用 (38.1) 并求和，
$$
 2M\sum_J|J|\le\sum_J\int_J|f-f_I|dx
 \le\int_I|f-f_I|dx\le M|I|,
$$
给第一式（若无停止区间亦成立）。对每个极大 $J$，其二进父区间 $\widehat J\subseteq I$ 不满足 (38.1)，而 $|\widehat J|=2|J|$。所以
$$
 \frac1{|J|}\int_J|f-f_I|
 \le2\frac1{|\widehat J|}\int_{\widehat J}|f-f_I|
 \le4M,
$$
也就有 $|f_J-f_I|\le4M$。最后，在停止并集以外，经过该点的 $I$ 内任一二进后代区间都无法满足 (38.1)，否则它会被包含在某极大停止区间内。由二进 Lebesgue 微分定理，随着二进区间长度趋零，这些 $|f-f_I|$ 的平均几乎处处趋向逐点值，故并集外 $|f-f_I|\le2M$。证毕。

关键不是选择若干区间后立即宣布全局指数界，而是这两个常数可以在每个子区间内以它自身的平均值为基点反复使用。

## 38.2　递归停止给 John–Nirenberg 指数界

**定理 38.2（二进 John–Nirenberg 估计）。** 若 $M>0$，则对任意 $I\in\mathcal D$、$\lambda\ge0$，
$$
 \frac{|\{x\in I:|f(x)-f_I|>\lambda\}|}{|I|}
 \le2\exp\!\left(-\frac{(\log2)\lambda}{4M}\right).
 \tag{38.3}
$$

**证明。** 在 $I$ 内实施引理38.1的停止过程，将第一代停止区间的并集记为 $\Omega_1$。然后在每个第一代停止区间 $J$ 内独立重复算法，这次以 $f_J$ 为基点，得到第二代 $\Omega_2$。如此继续，因全局 BMO 半范数仍为 $M$，在每一层都具有同样的总长度和跳跃界。具体有 $\Omega_{k+1}\subseteq\Omega_k$、$|\Omega_k|\le2^{-k}|I|$（取 $\Omega_0=I$）。

对于几乎每个 $x\notin\Omega_k$，沿包含它的停止区间链向下，最多通过 $k-1$ 个平均值跳跃，每个跳跃不超过 $4M$；在最后一个包含它的停止区间内，它未进入下一代，由引理38.1，对该区间的平均值的残差不超过 $2M$。因此
$$
 |f(x)-f_I|\le4M(k-1)+2M\le4Mk \quad (k\ge1).
$$
这些几乎处处陈述可使用共同的例外零测集，因为所有二进区间的集合可数。于是
$$
 |\{x\in I:|f(x)-f_I|>4Mk\}|\le2^{-k}|I|.
$$
当 $\lambda\ge0$，令 $k=\lfloor\lambda/(4M)\rfloor$；若 $k=0$，直接用总长度 $|I|$，若 $k\ge1$ 用刚得到的界。因为 $\lambda\ge4Mk$，且 $2^{-k}\le2\exp[-(\log2)\lambda/(4M)]$，得到 (38.3)。证毕。

这条指数上界不声称每个 BMO 函数逐点有界；它说明局部偏离均值很大的部分至少在 Lebesgue 测度上快速缩小。上一章的 $-\log x$ 正是一个无界却具有指数尾尺度的例子。

## 38.3　各阶平均振荡等价与指数可积性

设 $c=(\log2)/4$，将 (38.3) 简写为 $2e^{-c\lambda/M}$。

**推论 38.3（平均振荡的 $L^q$ 与指数界）。** 对任意固定实数 $q\ge1$ 和二进区间 $I$，
$$
 \frac1{|I|}\int_I |f-f_I|^q\,dx
      \le 2\Gamma(q+1)\left(\frac M c\right)^q.
 \tag{38.4}
$$
特别地 $f\in L^2$，且
$$
 \|f\|_{\mathrm{BMO}_{d,1}}
 \le\|f\|_{\mathrm{BMO}_{d,2}}
 \le\frac8{\log2}\|f\|_{\mathrm{BMO}_{d,1}}.
 \tag{38.5}
$$
另外对 $0<\tau<c/M$，
$$
 \frac1{|I|}\int_I e^{\tau |f-f_I|}dx
              \le 1+\frac{2\tau}{c/M-\tau}.
 \tag{38.6}
$$

**证明。** 对 $g=|f-f_I|$，使用非负层蛋糕恒等式 $g^q=\int_0^g q\lambda^{q-1}d\lambda$ 并由 Tonelli 交换。结合指数尾估计，
$$
 \frac1{|I|}\int_I g^q dx
   \le 2q\int_0^\infty\lambda^{q-1}e^{-c\lambda/M}d\lambda
   =2\Gamma(q+1)(M/c)^q .
$$
取 $q=2$ 及根区间知 $f-f_{[0,1)}\in L^2$，所以 $f\in L^2$；平方平均上界的平方根为 $2M/c=8M/\log2$，而一次形式不超过平方形式由 Cauchy–Schwarz 得到。对指数函数写 $e^{\tau g}=1+\int_0^g\tau e^{\tau\lambda}d\lambda$，同样使用 Tonelli，并积 $2\tau e^{-(c/M-\tau)\lambda}$，即得 (38.6)。证毕。

于是上一章的 Haar 系数刻画也适用于任何 $L^1$ 且一次 BMO 半范数有限的函数：指数尾界自动将其提升到 $L^2$。这里仍然只声称固定二进网格上的 BMO，不与所有任意实区间的 BMO 自动等同。

## 38.4　二进 Carleson 嵌入不等式

设 $\{\alpha_I:I\in\mathcal D\}$ 是非负数列，满足树下总量条件
$$
 \mathcal A=\sup_{J\in\mathcal D}
         \frac1{|J|}\sum_{I\subseteq J}\alpha_I<\infty.
 \tag{38.7}
$$
若 $\alpha_I=|a_I(b)|^2$ 而 $b\in\mathrm{BMO}_{d,2}$，上一章告诉我们 $\mathcal A=\|b\|_{\mathrm{BMO}_{d,2}}^2$。现在要把这一局部树总量与另一个函数的平均值进行加权求和。

对 $g\in L^2([0,1))$，定义二进最大算子
$$
 M_dg(x)=\sup_{I\in\mathcal D:\,x\in I}\frac1{|I|}\int_I|g(s)|ds .
$$

**引理 38.4（最大算子的平方范数界）。** $\|M_dg\|_2\le2\|g\|_2$。

**证明。** 先令 $M_N$ 只在深度不超过 $N$ 的有限区间集合中取最大。对任意 $\lambda>0$，集合 $E_\lambda=\{M_Ng>\lambda\}$ 是所有平均值大于 $\lambda$ 的极大二进区间的不交并，从而
$$
 \lambda|E_\lambda|\le\int_{E_\lambda}|g|.
$$
对 $\lambda$ 积分，使用层蛋糕公式与 Tonelli，
$$
 \|M_Ng\|_2^2=2\int_0^\infty \lambda |E_\lambda|d\lambda
        \le2\int_0^\infty\int_{E_\lambda}|g(x)|dx\,d\lambda
        =2\int |g|M_Ng.
$$
$M_Ng$ 是有限层、分段常数的有界函数，故其 $L^2$ 范数有限；Cauchy–Schwarz 后约去该范数（零时显然），得 $\|M_Ng\|_2\le2\|g\|_2$。再利用 $M_Ng\uparrow M_dg$ 单调收敛得到结论。证毕。

**定理 38.5（二进 Carleson 嵌入）。** 若 (38.7) 成立，则对 $g\in L^2$，
$$
 \sum_{I\in\mathcal D}\alpha_I|g_I|^2
                     \le4\mathcal A\|g\|_2^2.
 \tag{38.8}
$$

**证明。** 对每个 $\lambda>0$，选出所有满足 $\frac1{|J|}\int_J |g|>\lambda$ 的极大二进区间。与先前停止论证一样，它们两两不交，且其并集恰为 $\{M_dg>\lambda\}$；每个此条件下的区间都包含于某个极大者内。如果 $|g_I|>\lambda$，则 $I$ 上 $|g|$ 的平均亦大于 $\lambda$，故 $I$ 包含于某个极大者。由 (38.7)，
$$
 \sum_{I:|g_I|>\lambda}\alpha_I
       \le \mathcal A\sum_{J\text{ 极大}}|J|
       =\mathcal A|\{M_dg>\lambda\}|.
$$
对非负的系数和用层蛋糕公式与 Tonelli，
$$
 \begin{aligned}
 \sum_I\alpha_I|g_I|^2
   &=2\int_0^\infty \lambda
         \sum_{I:|g_I|>\lambda}\alpha_I\,d\lambda\\
   &\le 2\mathcal A\int_0^\infty
             \lambda |\{M_dg>\lambda\}|d\lambda\\
   &=\mathcal A\|M_dg\|_2^2\le4\mathcal A\|g\|_2^2.
 \end{aligned}
$$
证毕。

## 38.5　副乘积算子的 BMO 有界性和反向测试

对固定 $b\in L^2$，定义 Haar 副乘积（paraproduct）的形式级数
$$
 \Pi_b g=\sum_{I\in\mathcal D}a_I(b)\,g_I\,h_I .
 \tag{38.9}
$$
它将较粗的局部平均值 $g_I$ 与该尺度上的 $b$ 的 Haar 系数相乘。并非所有 $L^2$ 函数 $b$ 都自动使这一算子在 $L^2$ 上有界。

**定理 38.6（二进副乘积的核与 BMO 判据）。** 对 $b\in L^2$，(38.9) 给有界 $L^2\to L^2$ 算子当且仅当 $b\in\mathrm{BMO}_{d,2}$，并且
$$
 \|b\|_{\mathrm{BMO}_{d,2}}
       \le\|\Pi_b\|_{L^2\to L^2}
       \le2\|b\|_{\mathrm{BMO}_{d,2}} .
 \tag{38.10}
$$

**证明。** 若 $b\in\mathrm{BMO}_{d,2}$，取 $\alpha_I=|a_I(b)|^2$，由 (37.3) 有 $\mathcal A=\|b\|_{\mathrm{BMO}_{d,2}}^2$。定理38.5给级数系数平方和有限，并且
$$
 \sum_I|a_I(b)g_I|^2
 \le4\|b\|_{\mathrm{BMO}_{d,2}}^2\|g\|_2^2 .
$$
故由 Haar 正交性 (38.9) 确系 $L^2$ 收敛，且范数平方正是左侧平方和，得到算子上界。

反过来，假设上述算子在 $L^2$ 有界并以 (38.9) 为其 Haar 系数。测试 $g=\mathbf1_J$ 对任意二进区间 $J$，则所有 $I\subseteq J$ 均有 $g_I=1$，所以由 Parseval，
$$
 \sum_{I\subseteq J}|a_I(b)|^2
   \le\|\Pi_b\mathbf1_J\|_2^2
   \le\|\Pi_b\|^2|J|.
$$
除以 $|J|$ 再取上确界，利用 (37.3)，得到所需条件及左端下界。证毕。

因此 BMO 的树能量并不只是一个信号振荡统计量；它直接刻画了一类非平凡的系数乘积算子是否在平方可积函数上有界。此结果在固定二进网格上通过有限区间测试、停止区间和正交展开完成，不必先建立一般连续小波的副乘积理论。

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1　半范数为零。** 若 $M=\|f\|_{\mathrm{BMO}_{d,1}}=0$，说明 $f$ 几乎处处是常数，并解释为什么无需、也不能直接代入含 $1/M$ 的指数估计。

</div>

<div data-mb-exercise="ch38-ex02">

**38.2　三轮停止。** 在定理38.2的递归中，求第三代坏区间并集的长度上界，以及 $\{|f-f_I|>12M\}$ 的相对长度上界。

</div>

<div data-mb-exercise="ch38-ex03">

**38.3　指数矩。** 取 $c=(\log2)/4$，在 (38.6) 中选择 $\tau=c/(2M)$，求 $\frac1{|I|}\int_I \exp(\tau|f-f_I|)dx$ 的统一常数上界，并与 (38.5) 所给平方振荡界说明两者的不同信息。

</div>

<div data-mb-exercise="ch38-ex04">

**38.4　单 Haar 副乘积。** 若 $b=\beta h_J$（某固定二进区间 $J$），求 $\Pi_b$ 的 $L^2\to L^2$ 范数，并与 $b$ 的 BMO 平方半范数比较。

</div>

<div data-mb-exercise="ch38-ex05">

**38.5　有限树能量和算子界。** 令 $b=h_{[0,1)}+\tfrac12 h_{[0,1/2)}$。由上章计算其 BMO 平方半范数，再给出 (38.10) 的上下界。直接取 $g=1$ 验证下界在这个测试函数上取到。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
