# 第四十一章　独立改变每个 Haar 系数的符号，为什么还能在所有中间积分指数下控制范数

第三十九、四十章用二进平方函数及区间原子研究了 $H^1_d$ 与 BMO。本章回到普通 Lebesgue 空间，考虑对每个 Haar 系数独立乘上绝对值不超过一的实数。在 $L^2$ 中这由正交性直接控制，但 $L^p$ 中的范数并非系数的简单平方和。我们将用最坏区间的停止分解证明弱一型界，再由积分层蛋糕公式与对偶性证明 $1<p<\infty$ 的强型界；所得常数不依赖分辨率或系数的具体选择。

## 41.1　实 Haar 对角变换与有限二进空间

采用前章记号，$I\subset[0,1)$ 为二进区间，两个半区间记为 $I_l,I_r$，归一化 Haar 函数为

$$
 h_I=|I|^{-1/2}(\mathbf1_{I_l}-\mathbf1_{I_r}).
$$

这次把恒等于一的函数 $h_*=1$ 也纳入基。对固定整数 $N\ge0$，令 $V_N$ 为在所有长度 $2^{-N}$ 二进区间上常值的实函数空间。其正交归一基由 $h_*$ 和 $|I|>2^{-N}$ 的 Haar 函数组成；$N=0$ 时只有常数项。

令数值系数 $|\epsilon_*|,|\epsilon_I|\le1$，对 $f\in V_N$ 定义变换

$$
 T_\epsilon f=\epsilon_*\langle f,h_*\rangle h_*
       +\sum_{|I|>2^{-N}}\epsilon_I\langle f,h_I\rangle h_I,
 \tag{41.1}
$$

其中 $\langle f,g\rangle=\int_0^1 f g$。由 Parseval，$\|T_\epsilon f\|_2\le\|f\|_2$，且实系数使 $T_\epsilon$ 关于这个内积自伴。若全部系数都是 $\pm1$，不但 $L^2$ 范数保持，而且 $T_\epsilon^2 f=f$。

还有一个比正交性更局部的性质。若 $b$ 支持在二进区间 $J$ 且 $\int_J b=0$，则对所有 $I\not\subseteq J$，$b$ 与 $h_I$ 内积为零：二进区间不交时显然；若 $J\subsetneq I$，则 $h_I$ 在 $J$ 上是常数，利用均值零即可。常数项也为零。所以 $T_\epsilon b$ 仍支持在 $J$。这一性质是下面弱型估计的核心。

## 41.2　沿大平均区间停止得到弱一型界

设 $f\in V_N$，取阈值 $\lambda>0$。若 $\lambda<\|f\|_1$，区间总长度为一，任何集合长度最多一，所以欲证的弱型估计可立即成立。因此只需处理 $\lambda\ge\|f\|_1$。

从根区间开始沿树向下，选取所有极大的二进区间 $J$（深度至多 $N$），满足

$$
 \frac1{|J|}\int_J |f|>\lambda.
$$

根区间不满足严格不等式；每个选中区间的父区间平均至多 $\lambda$，且这族区间 $\mathcal J$ 两两不交。令坏集 $\Omega=\bigcup_{J\in\mathcal J}J$。逐项求和得到

$$
 |\Omega|\le\|f\|_1/\lambda,\qquad
 \frac1{|J|}\int_J|f|\le2\lambda\quad(J\in\mathcal J).
 \tag{41.2}
$$

后一式因为父区间的长度是 $2|J|$，且 $|f|\ge0$。对坏集外的点，含该点的最后一层区间平均不超过 $\lambda$，于是按 $f$ 在该层常值的假设有 $|f|\le\lambda$ 几乎处处。

定义良部与坏部

$$
 \begin{aligned}
 g(x)&=f(x)\mathbf1_{\Omega^c}(x)
             +\sum_{J\in\mathcal J}f_J\mathbf1_J(x),\\
 b_J(x)&=(f(x)-f_J)\mathbf1_J(x),\qquad
 f_J=|J|^{-1}\int_J f.
 \end{aligned}
 \tag{41.3}
$$

则 $f=g+\sum_J b_J$。每个 $b_J$ 支持在 $J$ 且均值零；由平均值及 (41.2)，

$$
 \|g\|_\infty\le2\lambda,\qquad
 \|g\|_1\le\|f\|_1,\qquad
 \|g\|_2^2\le2\lambda\|f\|_1 .
 \tag{41.4}
$$

**定理 41.1（Haar 乘子的一致弱 $(1,1)$ 估计）。** 对任意上述变换、$N$、$f\in V_N$ 及 $\lambda>0$，

$$
 |\{x\in[0,1):|T_\epsilon f(x)|>\lambda\}|
      \le\frac{3\|f\|_1}{\lambda}.
 \tag{41.5}
$$

**证明。** 已处理 $\lambda<\|f\|_1$ 情形，以下用 (41.3)。由于各 $T_\epsilon b_J$ 支持在相应 $J$ 内，故坏集外 $T_\epsilon f=T_\epsilon g$，从而

$$
 \begin{aligned}
 |\{|T_\epsilon f|>\lambda\}|
 &\le|\Omega|+|\{|T_\epsilon g|>\lambda\}|\\
 &\le \|f\|_1/\lambda+\|T_\epsilon g\|_2^2/\lambda^2
 \le3\|f\|_1/\lambda .
 \end{aligned}
$$

这里第二步使用 Chebyshev 不等式，最后一步则由 $L^2$ 范数不增及 (41.4)。证毕。

此证明没有使用大平均区间内部的 $T_\epsilon b_J$ 大小，而是把它们的所有影响局限在已被控制长度的坏集。这是一种特别简洁的二进 Calderón–Zygmund 分解：对一般非二进核算子，坏部的影响未必局限于支持区间，通常还要建立核的抵消估计。

弱一型界不直接意味着 $\|T_\epsilon f\|_1\le 3\|f\|_1$。将 (41.5) 直接对阈值积分，会出现 $1/\lambda$ 的不可积尾部；必须注意弱范数和强范数的区别。

## 41.3　用阈值切分证明中间 $L^p$ 强界

设 $1<p<2$。对每个 $s>0$，将有限层函数分成

$$
 f_{\rm large}=f\mathbf1_{\{|f|>s\}},\qquad
 f_{\rm small}=f\mathbf1_{\{|f|\le s\}}.
$$

这两个函数都仍在 $V_N$ 中。由线性和三角不等式，

$$
 \{|T_\epsilon f|>s\}\subset
 \{|T_\epsilon f_{\rm large}|>s/2\}
 \cup\{|T_\epsilon f_{\rm small}|>s/2\}.
$$

对前者使用 (41.5)，后者使用 $L^2$ 界和 Chebyshev，得到

$$
 |\{|T_\epsilon f|>s\}|
 \le \frac6s\int_{\{|f|>s\}}|f|
    +\frac4{s^2}\int_{\{|f|\le s\}}|f|^2.
 \tag{41.6}
$$

**定理 41.2（全部中间指数的一致强界）。** 对 $1<p<\infty$，存在仅依赖 $p$ 的有限常数 $C_p$ 使

$$
 \|T_\epsilon f\|_p\le C_p\|f\|_p
 \tag{41.7}
$$

对所有有限层及所有系数 $|\epsilon_*|,|\epsilon_I|\le1$ 成立。可取

$$
 C_p=
 \begin{cases}
  \left(\dfrac{6p}{p-1}+\dfrac{4p}{2-p}\right)^{1/p},
                       &1<p<2,\\
  1,&p=2,\\
  C_{p/(p-1)},&2<p<\infty.
 \end{cases}
 \tag{41.8}
$$

这里的显式常数仅为充分上界，不主张最优性。

**证明。** 当 $1<p<2$，用层蛋糕积分恒等式 $\|Tf\|_p^p=p\int_0^\infty s^{p-1}|\{|Tf|>s\}|ds$，将 (41.6) 代入，再用非负积分的 Tonelli 定理交换 $s,x$ 积分。对第一项，

$$
 6p\int_0^1 |f(x)|\int_0^{|f(x)|}s^{p-2}\,ds\,dx
       =\frac{6p}{p-1}\|f\|_p^p.
$$

第二项在 $|f|=0$ 的点贡献零，其余点计算为

$$
 4p\int_{\{|f|>0\}}|f(x)|^2
       \int_{|f(x)|}^\infty s^{p-3}\,ds\,dx
       =\frac{4p}{2-p}\|f\|_p^p.
$$

内积分有限的条件分别是 $p>1$、$p<2$，与我们的范围完全吻合。求和开 $p$ 次方得第一行公式。$p=2$ 已由 Parseval 证明。

若 $p>2$，令 $p'=p/(p-1)\in(1,2)$。在有限层中，$\|T_\epsilon f\|_p$ 可通过与 $V_N$ 中 $\|g\|_{p'}\le1$ 的函数配对取上确界，原因是 Hölder 不等式给上界，而规范化的 $g=\operatorname{sign}(T_\epsilon f)|T_\epsilon f|^{p-1}/\|T_\epsilon f\|_p^{p-1}$（非零时）属于同一有限层且取等。由自伴性和前面已证明的 $p'$ 界，

$$
 \left|\int (T_\epsilon f)g\right|
   =\left|\int f(T_\epsilon g)\right|
   \le\|f\|_p C_{p'}\|g\|_{p'} .
$$

取上确界得到最后一行公式。证毕。

## 41.4　从有限层推广到普通实 $L^p$

若为所有二进区间固定一组实系数 $|\epsilon_I|,|\epsilon_*|\le1$，则有限层上的定义彼此兼容：一个函数已经属于 $V_N$ 时，在更细层中新增 Haar 系数全为零。并且 $\bigcup_N V_N$ 在 $L^p([0,1))$ 中稠密，因为连续函数能在网格上作一致的分段常值逼近，而连续函数在有限区间的 $L^p$ 中稠密。由 (41.7)，线性变换唯一有界延拓为整个实 $L^p$ 上的算子，范数仍至多 $C_p$。

对有限多项式，若全部系数为 $\pm1$，$T_\epsilon^2=I$，由稠密性和连续性这个恒等式也延拓到 $L^p$。所以有双侧界

$$
 C_p^{-1}\|f\|_p\le\|T_\epsilon f\|_p\le C_p\|f\|_p .
 \tag{41.9}
$$

此结论还包括有限个任意 Haar 系数的选择性保留：取对应乘数为一，其余为零，可得这些非连续频带的坐标投影也统一有界。下一章将让符号独立随机化，从而把 (41.9) 与平方函数联系起来，并证明 Haar 展开的无条件收敛。

**小结。** 大平均区间内的均值零坏部在 Haar 变换下保持局部支持，故弱一型界可由坏集长度及好部 $L^2$ 控制得到；阈值积分和对偶性将其推广为全部 $1<p<\infty$ 的一致强界。

## 习题

<div data-mb-exercise="ch41-ex01">

令 $f=1+2h_{[0,1)}$，变换取常数项系数 $-1$、根 Haar 项系数 $1/2$。直接求 $f$ 及 $Tf$ 的 $L^2$ 范数平方，并验证 Parseval 界。

</div>

<div data-mb-exercise="ch41-ex02">

设 $f=8\mathbf1_{[0,1/8)}$，取 $\lambda=2$。找出停止分解 (41.3) 的极大坏区间 $J$，写出 $g,b_J$，并核对 $b_J$ 的均值零及 $\|g\|_2^2\le2\lambda\|f\|_1$。

</div>

<div data-mb-exercise="ch41-ex03">

设 $b$ 支持在 $J=[1/4,1/2)$，且 $\int_J b=0$，在某有限层中常值。说明它与 $h_{[0,1)},h_{[0,1/2)},h_{[1/2,1)}$ 三个 Haar 函数的内积为何为零，并解释 $T_\epsilon b$ 的支持约束。

</div>

<div data-mb-exercise="ch41-ex04">

从 (41.8) 计算 $p=3/2$ 的强型范数上界，再给 $p=3$ 的上界；说明为何对 $p=3$ 不直接使用第41.3节的同一个积分计算。

</div>

<div data-mb-exercise="ch41-ex05">

在 $L^p$（$1<p<\infty$）中，设 $P_F$ 是保留有限个 Haar 基系数的投影。证明其范数统一不超过 $C_p$，且对两个任意符号变换 $T_\epsilon,T_\eta$（各符号为 $\pm1$），有 $T_\epsilon T_\eta=T_{\epsilon\eta}$，其中右侧符号逐项相乘。

</div>
