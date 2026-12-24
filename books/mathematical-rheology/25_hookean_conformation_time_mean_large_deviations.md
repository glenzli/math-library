# 第二十五章　平衡构象时间平均的长窗大偏差

若记录一根平衡 Hookean 链很久，平均平方构象通常接近其平衡均值一。但如果问平均值大于两倍平衡值的概率，仅凭方差和 Chebyshev 不等式只能给出一个按时长反比衰减的上界。上一章给出的精确指数矩允许进一步求出概率的指数衰减率。本章不把瞬时构象的高斯性误当成时间平均自身的高斯性，而是用变换的长窗极限建立远离均值时也成立的大偏差率。

## 25.1 指数矩随时间窗增长的主阶

沿用归一时间的平衡一维过程 $dX_s=-X_sds+\sqrt2dW_s$，记

$$
Y_T=\frac1T\int_0^T X_s^2\,ds,\qquad T>0.
$$

当 $q<1/4$ 时，上一章算出的指数矩 $Z_T(q)=\mathbb E e^{qTY_T}$ 可以写成

$$
Z_T(q)=\frac{e^{T/2}}{\sqrt{c_+(q)e^{\delta T}+c_-(q)e^{-\delta T}}},
$$

其中 $\delta=\sqrt{1-4q}$，

$$
c_\pm(q)=\frac12\left(1\pm\frac{1-2q}{\delta}\right).
$$

因为 $1-2q=(1+\delta^2)/2$，比例 $(1-2q)/\delta$ 至少为一，所以 $c_+>0$；即使 $c_-$ 为负，也不改变正的分母与长时间主阶。固定 $q$，提出 $e^{\delta T}$，再取对数除以 $T$，得到

$$
\Lambda(q):=\lim_{T\to\infty}\frac1T\log Z_T(q)
=\frac{1-\sqrt{1-4q}}2.
$$

这个极限对每个固定的 $q<1/4$ 成立，无需讨论参数逼近临界值时的均匀性。求导得

$$
\Lambda'(q)=\frac1{\sqrt{1-4q}},\qquad
\Lambda''(q)=\frac2{(1-4q)^{3/2}}>0.
$$

因此随着 $q$ 从负无穷增至 $1/4$，$\Lambda'(q)$ 连续严格地从零增至正无穷。对任意 $y>0$，方程 $\Lambda'(q)=y$ 唯一决定

$$
q_y=\frac14\left(1-\frac1{y^2}\right).
$$

这使每个正平均水平都可选择一个合适的指数权重。

## 25.2 从指数矩到局部偏差率

定义非负广义实值函数

$$
I(y)=
\begin{cases}
\dfrac{y+y^{-1}-2}{4},&y>0,\\
+\infty,&y\le0.
\end{cases}
$$

**定理 25.1（正平方构象平均的局部指数率）。** 对每个 $y>0$，

$$
\begin{aligned}
\lim_{\varepsilon\downarrow0}\liminf_{T\to\infty}
 \frac1T\log\mathbb P(|Y_T-y|<\varepsilon)
&=-I(y),\\
\lim_{\varepsilon\downarrow0}\limsup_{T\to\infty}
 \frac1T\log\mathbb P(|Y_T-y|\le\varepsilon)
&=-I(y).
\end{aligned}
$$

**证明。** 先对任意固定 $q<1/4$ 及事件 $E=\{|Y_T-y|\le\varepsilon\}$，有 $qY_T\ge qy-|q|\varepsilon$。故

$$
\mathbb P(E)\le e^{-T(qy-|q|\varepsilon)}Z_T(q).
$$

取对数、除以 $T$、取上极限，再令 $\varepsilon$ 降至零，可选择 $q=q_y$。计算

$$
q_y y-\Lambda(q_y)
=\frac{y-y^{-1}}4-\frac{1-y^{-1}}2
=I(y).
$$

这给所需上界。

下界必须证明在合适的重加权下，目标区间不是指数稀少的。定义时间窗内的概率测度 $\mathbb P_{q,T}$：

$$
\frac{d\mathbb P_{q,T}}{d\mathbb P}
=\frac{e^{qTY_T}}{Z_T(q)}.
$$

固定 $q=q_y$ 和 $\varepsilon>0$。对很小的 $h>0$ 使 $q+h<1/4$，有

$$
\mathbb P_{q,T}(Y_T\ge y+\varepsilon)
\le e^{-hT(y+\varepsilon)}\frac{Z_T(q+h)}{Z_T(q)}.
$$

其长窗对数上极限为 $\Lambda(q+h)-\Lambda(q)-h(y+\varepsilon)$。由于 $\Lambda'(q)=y$，当 $h$ 足够小时该量小于 $-h\varepsilon/2$。对下尾使用 $e^{-hTY_T}$ 得

$$
\mathbb P_{q,T}(Y_T\le y-\varepsilon)
\le e^{hT(y-\varepsilon)}\frac{Z_T(q-h)}{Z_T(q)}.
$$

同理其对数上极限严格为负。因此 $\mathbb P_{q,T}(|Y_T-y|<\varepsilon)\to1$。由概率测度的变换式逆向还原，对 $E^\circ=\{|Y_T-y|<\varepsilon\}$，

$$
\begin{aligned}
\mathbb P(E^\circ)
&=Z_T(q)\mathbb E_{q,T}[e^{-qTY_T}\mathbf1_{E^\circ}]\\
&\ge Z_T(q)e^{-T(qy+|q|\varepsilon)}\mathbb P_{q,T}(E^\circ).
\end{aligned}
$$

最后一项的对数除以 $T$ 趋于零，所以先取下极限再让 $\varepsilon$ 降至零，得到下界 $\Lambda(q_y)-q_y y=-I(y)$。两种局部极限的一致性由开区间包含于闭区间和上述上下界得到。$\square$

这里的重加权测度依赖整个时间窗，并未假定是一根新的平稳 OU 链。证明也不必识别它的精确动态；指数矩的可微极限已经足以建立目标平均的集中性。

## 25.3 单侧阈值与全局率不等式

**定理 25.2（超过平衡水平及低于平衡水平）。** 对 $a>1$ 与 $0<b<1$，

$$
\lim_{T\to\infty}\frac1T\log\mathbb P(Y_T\ge a)=-I(a),\qquad
\lim_{T\to\infty}\frac1T\log\mathbb P(Y_T\le b)=-I(b).
$$

**证明。** 因 $q_a>0$，指数 Markov 不等式给 $\mathbb P(Y_T\ge a)\le e^{-q_aTa}Z_T(q_a)$，故对数上极限不超过 $-I(a)$。对任意 $y>a$，取足够小的正 $\varepsilon$ 有 $\{|Y_T-y|<\varepsilon\}\subseteq\{Y_T\ge a\}$。利用定理25.1 取局部半径降至零，得到下极限至少为 $-I(y)$；再令 $y\downarrow a$，利用 $I$ 在正轴的连续性完成第一式。对于 $b<1$，使用负的 $q_b$ 得下尾的上界；取 $0<y<b$ 的局部区间并令 $y\uparrow b$ 即得下界。$\square$

以上还能推出通常的大偏差上下界。任意开集 $G\subset\mathbb R$，对每个 $y\in G\cap(0,\infty)$ 取包含于 $G$ 的小开区间，由定理25.1 得

$$
\liminf_{T\to\infty}\frac1T\log\mathbb P(Y_T\in G)
\ge-\inf_{y\in G}I(y).
$$

当没有正元素时右侧是负无穷，结论自动成立。对闭集 $F$，注意 $I(y)$ 在 $y\downarrow0$ 与 $y\to+\infty$ 时均趋于无穷，因此任意给定 $L>0$ 都可选择 $0<b<1<a$，让两侧尾概率的对数上极限不超过 $-L$。集合 $F\cap[b,a]$ 是紧集。若非空，对其中每一点选定 $q_y$，再取足够小的开区间使指数上界 $-I(y)+|q_y|\varepsilon$ 不超过 $-\inf_{z\in F}I(z)+\eta$（$\eta>0$）。这些区间有有限子覆盖，有限并集概率的对数上极限不超过其中最大的一个。加上两侧尾界，得到

$$
\limsup_{T\to\infty}\frac1T\log\mathbb P(Y_T\in F)
\le \max\{-L,-\inf_{y\in F}I(y)+\eta\}.
$$

若紧集部分为空，只需两侧尾界。若 $F$ 不含正数，概率可直接认定为零：$Y_T=0$ 在轨道连续性下要求 $X$ 在整个窗内恒为零，而标准高斯初态恰为零的概率已经是零。综合这些情形，让 $L\to\infty$、$\eta\downarrow0$ 即得闭集的全局上界。

这个率函数的级集紧，且

$$
I(y)=\frac{(y-1)^2}{4y}.
$$

它唯一在 $y=1$ 时取零，靠近平衡点时 $I(1+\xi)=\xi^2/4+O(\xi^3)$。二次项与上一章 $\operatorname{Var}(Y_T)\sim2/T$ 的高斯局部指数一致；但离平衡较远时，分母 $y$ 导致上下侧偏差并不按同样的加性距离衰减。

## 25.4 多个独立分量与物理时长

对 $d$ 个独立一维平衡分量，令 $Y_T^{(d)}=T^{-1}\int_0^T |X_s|^2ds$。独立性使指数矩为 $Z_T(q)^d$，因此对数变换率为 $d\Lambda(q)$，其导数覆盖 $(0,\infty)$。将定理25.1–25.2 的重加权证明中的 $\Lambda$ 换成 $d\Lambda$，最优参数满足 $d\Lambda'(q)=z$，即 $q=(1-d^2/z^2)/4$，得到

$$
I_d(z)=\frac{z+d^2/z-2d}{4}=d I(z/d),\qquad z>0.
$$

在非正点取无穷，并以同样的紧集论证得全局上下界。每分量平均 $Y_T^{(d)}/d$ 的大偏差率则为 $dI(y)$。这个结果要求各坐标真独立；带耦合的流动情形必须重新计算生成元或矩阵变换。

对于物理时长 $H$，归一时长为 $T=H/(2\tau)$，所以以 $H$ 而不是 $T$ 作为概率指数的分母时，每分量平均的衰减率为 $dI(y)/(2\tau)$。较慢的构象松弛意味着同样长的物理记录提供较少的有效去相关时间，因此对固定阈值会有较弱的指数抑制。

## 习题

<div data-mb-exercise="ch25-ex01">

求 $y=2$ 与 $y=1/2$ 的最优变换参数、各自的率函数值，并说明其对应事件的概率指数。

</div>

<div data-mb-exercise="ch25-ex02">

求 $I(y)$ 的一阶、二阶导数，证明其为严格凸函数，并解释在正轴趋于零和趋于无穷处的不同主阶。

</div>

<div data-mb-exercise="ch25-ex03">

令 $q=-3/4$。由导数计算 $\mathbb P_{q,T}$ 下平均构象的集中目标和对该目标偏差率 $I$；写出原概率还原时指数的具体代数关系。

</div>

<div data-mb-exercise="ch25-ex04">

取三维独立平衡构象，考虑总平均 $Y_T^{(3)}\ge6$。求归一时间长窗下该事件对数概率的精确极限。如果物理松弛时间 $\tau=2$，求以物理时长为分母的极限。

</div>

<div data-mb-exercise="ch25-ex05">

考虑加性偏差 $\varepsilon=1/2$。比较事件 $Y_T\le1-\varepsilon$ 与 $Y_T\ge1+\varepsilon$ 的指数率，求二者概率之比的长窗对数极限。为什么近均值的二次近似不能区分这个例子？

</div>

[查看习题解答](SOLUTIONS.md#第二十五章)
