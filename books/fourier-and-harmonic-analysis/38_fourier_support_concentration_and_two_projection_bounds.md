# 第三十八章　只让两边漏少量质量：Fourier 集中与两个正交投影

平方矩给波形的一种宽度，但有些硬截断的波形连频率二阶矩都不存在。若只问“位置能量是否几乎全在 $E$ 内，频率能量是否几乎全在 $F$ 内”，则可用两个正交投影直接计量。这个做法不要求任何二阶矩，也能给出同时集中的定量限制。下面先用集合长度估计两个投影的相互作用，再把允许漏出的能量换成这两个投影之间的几何约束。

## 38.1 限制 Fourier 变换的 Hilbert–Schmidt 范数

沿用 [实线 Fourier 变换](07_fourier_inversion_and_plancherel.md)的约定 $\widehat f(\xi)=\int f(x)e^{-2\pi i x\xi}\,dx$，使 Fourier 变换在 $L^2$ 中等距。设 $E,F\subset\mathbb R$ 为可测集，$0<|E|,|F|<\infty$。记 $P_Ef=\mathbf1_Ef$、$Q_Ff=\mathcal F^{-1}(\mathbf1_F\widehat f)$，二者均为正交投影。虽然一般的 $L^2$ 函数没有绝对可积的 Fourier 积分，$P_E f$ 却有 $\|P_E f\|_1\le |E|^{1/2}\|f\|_2$。

**命题 38.1（双限制的核范数）。** 将
$$
 T_{F,E}g(\xi)=\int_E e^{-2\pi i x\xi}g(x)\,dx,\qquad \xi\in F,
$$
看成从 $L^2(E)$ 到 $L^2(F)$ 的算子，则
$$
 \|Q_FP_E\|=\|T_{F,E}\|<\sqrt{|E||F|},
 \qquad
 \|T_{F,E}\|_{\mathrm{HS}}^2=|E||F|.
 \tag{38.1}
$$

**证明。** 第一处等号来自 Fourier 变换等距以及从 $E$ 取输入、在 $F$ 取输出，零延拓不改变范数。核 $e^{-2\pi i x\xi}$ 在 $F\times E$ 上模长等于 $1$，故平方可积，其 Hilbert–Schmidt 范数平方是该核模平方的积分。此处使用平方可积核与 Hilbert–Schmidt 算子的对应；或者对 $L^2(E)$ 的标准正交基逐个作用后，用 Parseval 再对 $F$ 积分，即得同一等式。

一般有 $\|T\|\le\|T\|_{\mathrm{HS}}$。若非零紧算子在这里取等，其余奇异值必须均为零，故算子秩为一。此时平方可积核应当几乎处处等于 $\phi(\xi)\overline{\psi(x)}$，其中两因子几乎处处非零，因为原核模长恒为 $1$。对几乎所有 $x\in E$，这种分解在几乎所有 $\xi\in F$ 成立，因此可取两个不同的这样的点 $x_1,x_2$。比较两份核函数之比，得 $e^{-2\pi i(x_1-x_2)\xi}$ 必须在 $F$ 上几乎处处等于一个常数。由于 $x_1-x_2\ne0$，这个等式的实数解至多是一个可数等差点列，不能覆盖正长度的 $F$。故秩至少为二，得到严格不等式。

## 38.2 近集中意味着两个投影方向必须接近

对于单位向量 $f$，量出两个漏出的向量范数
$$
 \epsilon=\|(I-P_E)f\|_2,\qquad
 \eta=\|(I-Q_F)f\|_2 .
$$
相应漏出能量是 $\epsilon^2,\eta^2$，不是这两个数本身。

**定理 38.2（两个投影的集中界）。** 对上面的 $\epsilon,\eta$，
$$
 \max\{0,\sqrt{(1-\epsilon^2)(1-\eta^2)}-\epsilon\eta\}
 \le \|Q_FP_E\| < \sqrt{|E||F|}.
 \tag{38.2}
$$

**证明。** 若 $\epsilon=1$ 或 $\eta=1$，左端为零，不等式的左半部分平凡。否则令 $p=P_E f/\|P_Ef\|$、$q=Q_F f/\|Q_F f\|$。由于投影正交，
$$
 p=\sqrt{1-\epsilon^2}\,f+p_\perp,\qquad
 q=\sqrt{1-\eta^2}\,f+q_\perp,\qquad
 p_\perp,q_\perp\perp f,\quad
 \|p_\perp\|=\epsilon,\quad\|q_\perp\|=\eta .
$$
分解内积、再用 Cauchy–Schwarz，
$$
 |\langle p,q\rangle|\ge \sqrt{(1-\epsilon^2)(1-\eta^2)}-\epsilon\eta.
$$
另一方面，由 $p=P_Ep$、$q=Q_Fq$，有 $|\langle p,q\rangle|\le\|Q_Fp\|\le\|Q_FP_E\|$。结合式（38.1）即得全式。

若 $f$ 与 $\widehat f$ 分别完全支撑于 $E,F$，那么 $\epsilon=\eta=0$，必须有 $|E||F|>1$。这只是必要条件，不是充分条件；例如 $E$ 有界时，哪怕 $F$ 的长度很大，只要有限，仍不存在非零的同时限制，见习题 38.4。若两边各至多漏出 $\varepsilon^2$ 的能量、且 $\varepsilon<1/\sqrt2$，则式（38.2）给出 $|E||F|>(1-2\varepsilon^2)^2$。这是集中区域长度的约束，不是平方宽度的不确定性式。

## 38.3 从集中上界读出带外的确定能量

若 $f$ 支撑于 $E$，则总频率能量等于 $\|f\|_2^2$，而带内能量至多为 $\|Q_FP_E\|^2\|f\|_2^2$。所以
$$
 \|\mathbf1_{\mathbb R\setminus F}\widehat f\|_2^2
 \ge (1-\|Q_FP_E\|^2)\|f\|_2^2 .
 \tag{38.3}
$$
当 $|E||F|\le1$ 时，式（38.1）保证右边的系数严格正。仅凭长度可以给一个易算但可能不够紧的系数 $1-|E||F|$；若区域确为两个区间，下一章还可以用一个正紧算子的特征值精确地识别最好的系数。

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1** 若单位向量的位置能量完全支撑于 $E$，而频率漏出范数不超过 $3/5$，求 $|E||F|$ 的必需下界。再求当两边漏出范数均不超过 $1/4$ 时的必需下界。

</div>

<div data-mb-exercise="ch38-ex02">

**38.2** 令 $f=(2a)^{-1/2}\mathbf1_{[-a,a]}$，$a>0$，并令 $F=[-b,b]$。计算 Fourier 变换，证明当 $b\downarrow0$ 时，$\int_F|\widehat f|^2/(4ab)\to1$。这与式（38.1）的严格不等式是否矛盾？

</div>

<div data-mb-exercise="ch38-ex03">

**38.3** 在 $\mathbb R^2$ 中，令 $P,Q$ 分别投到两条夹角为 $\theta\in(0,\pi/2)$ 的直线上，取单位向量 $f$ 沿内角平分线。计算两个漏出范数和 $\|QP\|$，验证定理 38.2 中只关于投影几何的左半部分能够取等。

</div>

<div data-mb-exercise="ch38-ex04">

**38.4** 若 $f\in L^2(\mathbb R)$ 的支撑包含于某个有界区间，且 $\widehat f$ 几乎处处在某个有限长度的集合外为零，证明 $f=0$。可从 Fourier 积分把 $\widehat f$ 延拓成整函数，再用零点的聚集。

</div>

<div data-mb-exercise="ch38-ex05">

**38.5** 设 $|E||F|=1/4$。证明对所有支撑于 $E$ 的 $f$，仅用带外频率的 $L^2$ 范数即可约束整个输入的 $L^2$ 范数；写出由长度所给的具体常数。

</div>

[本章习题解答](SOLUTIONS.md#第三十八章)
