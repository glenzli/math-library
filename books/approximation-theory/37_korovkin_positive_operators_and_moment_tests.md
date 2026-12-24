# 第三十七章　只测试三个函数，何时就足以证明所有连续函数的逼近

本书早期用 Bernstein 多项式证明了一致逼近，又在第二十三、二十四章讨论它的保形性质和曲率偏差。这类算子有一个共同优势：它们由非负权重或概率平均构造，因此不会把正函数变成负函数。正性远比单纯的线性意味着更多信息。有了正性，只需检验少数低阶函数是否逼近正确，就能推出整个连续函数空间的一致收敛，而不必给每个函数重新设计误差证明。本章将这种时常用于新逼近格式的 Korovkin 判据从中心二次矩推导出来，并给出适用于一般紧子集与周期域的版本。

## 37.1 正线性算子与中心二次矩

设 $K=[0,1]$，$L:C(K;\mathbb R)\to C(K;\mathbb R)$ 为正线性算子，即当 $f\ge0$ 时 $Lf\ge0$。由于 $-\|f\|_\infty 1\le f\le\|f\|_\infty 1$，正性给
$$
 |Lf|\le L|f|\le\|f\|_\infty L1 .
$$
特别地 $L$ 自动有界且 $\|L\|=\|L1\|_\infty$。对每个固定 $x\in K$，$f\mapsto Lf(x)$ 是正有界线性泛函，Riesz 表示定理使其具有非负测度表示
$$
 Lf(x)=\int_K f(t)\,d\mu_x(t),\qquad \mu_x(K)=L1(x).
$$
若 $L1=1$，测度为概率测度，算子称为保持常数的正算子。令 $e_k(t)=t^k$，定义中心二次矩
$$
 D_L(x)=L((t-x)^2)(x)=Le_2(x)-2xLe_1(x)+x^2L1(x)\ge0.
$$
这将正线性算子的分散尺度转化为它在三个简单函数上的值。

## 37.2 一致逼近的定量测试

对于连续函数 $f$ 定义 $\omega(f,\delta)=\sup_{|t-x|\le\delta}|f(t)-f(x)|$。若 $\delta>0$，将任意线段分成长度至多 $\delta$ 的小段，得
$$
 |f(t)-f(x)|\le(1+|t-x|/\delta)\omega(f,\delta).
$$

**命题 37.1（中心二次矩误差界）。** 对上述正线性算子与任意 $\delta>0$，
$$
 \begin{aligned}
 |Lf(x)-f(x)|
 &\le |L1(x)-1||f(x)|\\
 &\quad+\omega(f,\delta)\left[L1(x)+
 \frac{\sqrt{L1(x)D_L(x)}}{\delta}\right].
 \end{aligned} \tag{37.1}
$$

**证明。** 先分解 $Lf(x)-f(x)=L(f-f(x))(x)+f(x)(L1(x)-1)$。对第一项用正性及模连续性界，得
$$
 |L(f-f(x))(x)|\le\omega(f,\delta)
 \left[L1(x)+\delta^{-1}\int|t-x|\,d\mu_x(t)\right].
$$
非负有限测度上的 Cauchy–Schwarz 不等式给 $\int|t-x|\,d\mu_x\le\sqrt{L1(x)D_L(x)}$。代入即得。证毕。

若 $L1=1$ 且 $D=\sup_x D_L(x)>0$，取 $\delta=\sqrt D$，得到简单上界 $\|Lf-f\|_\infty\le2\omega(f,\sqrt D)$。若 $D=0$，每个概率测度 $\mu_x$ 都集中于单点 $x$，所以 $L$ 恰为恒等算子。真正的控制量不是任意多项式误差的最大值，而是算子在观察点周围的二次分散。

**定理 37.2（区间 Korovkin 定理）。** 若 $L_n:C([0,1])\to C([0,1])$ 为一列正线性算子，且
$$
 \|L_ne_k-e_k\|_\infty\longrightarrow0,\qquad k=0,1,2,
$$
则对每个连续实函数 $f$，都有 $\|L_nf-f\|_\infty\to0$。反向显然。

**证明。** 三个测试误差趋零给 $L_n1$ 一致趋于一，并由中心矩公式
$$
 \sup_xD_{L_n}(x)
 \le\|L_ne_2-e_2\|_\infty
 +2\|L_ne_1-e_1\|_\infty
 +\|L_n1-1\|_\infty
 \longrightarrow0.
$$
令 $E_n=\|L_n1-1\|_\infty$、$D_n=\sup_xD_{L_n}(x)$。对任意固定 $\delta>0$，由 (37.1) 取上确界并令 $n\to\infty$，得到 $\limsup_n\|L_nf-f\|_\infty\le\omega(f,\delta)$。最后令 $\delta\downarrow0$，由于紧区间上一致连续，右侧趋零。反向只是令 $f=e_k$。证毕。

三个测试一般不能随意省略。若只要求常数和一次函数精确，可以用端点线性插值 $Lf(x)=(1-x)f(0)+xf(1)$，它在二次函数上不精确。若只要求常数和二次函数精确，$Lf(x)=(1-x^2)f(0)+x^2f(1)$ 却不能恢复一次函数。若只测试一次和二次，$Lf(x)=f(x)+f(0)$ 为正算子且两测试精确，却不保持常数。这些固定算子各自构成一个不收敛到恒等的常值算子序列。

## 37.3 从区间推广到紧子集

**定理 37.3（有限维紧子集的测试族）。** 设 $K\subset\mathbb R^d$ 为非空紧集，$L_n:C(K)\to C(K)$ 为正线性算子。若它们在 $1$、所有坐标函数 $e_i(x)=x_i$ 和平方模函数 $e_{\rm sq}(x)=|x|^2$ 上一致趋向恒等，则在所有 $f\in C(K)$ 上一致趋向恒等。

**证明。** 令 $D_n(x)=L_n(|t-x|^2)(x)$。展开平方得
$$
 D_n(x)=L_ne_{\rm sq}(x)-2\sum_{i=1}^d x_iL_ne_i(x)+|x|^2L_n1(x).
$$
由紧性知所有坐标一致有界，故测试条件令 $D_n\to0$ 一致成立。为了避免在非凸紧集里使用连接线段分段，对任意 $\varepsilon>0$ 取 $\delta>0$，使 $|t-x|<\delta$ 时 $|f(t)-f(x)|\le\varepsilon$。对其余点 $|f(t)-f(x)|\le 2\|f\|_\infty\le 2\|f\|_\infty|t-x|^2/\delta^2$。所以对所有 $x,t\in K$，
$$
 |f(t)-f(x)|\le\varepsilon+2\|f\|_\infty|t-x|^2/\delta^2.
$$
将正算子作用于此式，另加常数不保持的误差，得到
$$
 \|L_nf-f\|_\infty
 \le\varepsilon\|L_n1\|_\infty
 +2\|f\|_\infty\|D_n\|_\infty/\delta^2
 +\|f\|_\infty\|L_n1-1\|_\infty.
$$
令 $n\to\infty$，右侧上极限不超过 $\varepsilon$，再令 $\varepsilon\downarrow0$。证毕。

对单位圆周 $K=\{(\cos t,\sin t)\}$，平方模函数恒等于一，所以测试族可简化成 $1,\cos t,\sin t$。这就是周期连续函数形式的正算子判据。此处紧圆周并非凸集，本节证明正是为了有效处理这种情况。

## 37.4 对 Bernstein 逼近的再理解

令 $B_n$ 为第一章的 Bernstein 算子，其概率表示为二项成功比例 $X/n$ 的期望，$X\sim\operatorname{Bin}(n,x)$。所以
$$
 B_n1=1,\quad B_ne_1=x,\quad B_ne_2=x^2+\frac{x(1-x)}n.
$$
三项测试给出一致逼近，中心矩 $D_n(x)=x(1-x)/n\le1/(4n)$。由 (37.1) 直接得到
$$
 \|B_nf-f\|_\infty\le2\omega(f,1/(2\sqrt n)).
$$
这不否定其他章节给出的更细误差率；它是仅由正性与中心二次矩便能推导的一般上界。下一章将在 $C^2$ 光滑函数上进一步展开中心矩，从而把统一误差尺度升级为精确的一阶渐近。

## 习题

<div data-mb-exercise="ch37-ex01">

**37.1** 某正算子 $L$ 满足 $L1=1$ 和 $\sup_xD_L(x)\le1/100$。若 $f$ 为 Lipschitz 常数五的函数，分别用 (37.1) 的一般界与直接 Cauchy–Schwarz 求误差上界。

</div>

<div data-mb-exercise="ch37-ex02">

**37.2** 若一列正算子对 $1,t,t^2$ 的一致测试误差分别不超过 $1/n^2,2/n,3/n$，给 $\sup_xD_{L_n}(x)$ 一个明确上界，并判断是否一致逼近连续函数。

</div>

<div data-mb-exercise="ch37-ex03">

**37.3** 对端点插值算子 $Lf(x)=(1-x)f(0)+xf(1)$，计算中心二次矩，并解释它为何不能作为一致逼近恒等的固定序列。

</div>

<div data-mb-exercise="ch37-ex04">

**37.4** 在单位圆周上设正算子 $L_n$ 映射实周期连续函数到同类函数。若在 $1,\cos,\sin$ 上一致趋向恒等，证明任意连续周期函数也一致收敛，并说明为何无需额外测试 $\cos^2+\sin^2$。

</div>

<div data-mb-exercise="ch37-ex05">

**37.5** 若 $f$ 在单位区间上为 Hölder 连续函数，满足 $|f(t)-f(x)|\le A|t-x|^\beta$、$0<\beta\le1$，使用二项概率表示及 Jensen 不等式证明 $\|B_nf-f\|_\infty\le A(4n)^{-\beta/2}$。

</div>

[本章习题解答](SOLUTIONS.md#第三十七章)
