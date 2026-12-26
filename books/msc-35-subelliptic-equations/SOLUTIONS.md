# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 对任意测试函数，$[X,Y_2]=2x\partial_y$，因为 $\partial_x$ 对系数 $x^2$ 求导，而两个混合偏导数相消。再交换一次得到 $[X,[X,Y_2]]=2\partial_y$。记 $z=N^{1/3}x$。由换元，$\|u^{(N)}\|_2^2=\|\phi\|_2^2$，且

$$
\|Xu^{(N)}\|_2^2=N^{2/3}\|\phi'\|_2^2,
\qquad
\|Y_2u^{(N)}\|_2^2=N^{2/3}\|z^2\phi\|_2^2.
$$

第二个因子来自 $N^2x^4=N^{2/3}z^4$。该函数只含频率 $N$，所以 $\|u^{(N)}\|_{H^s}^2\ge (1+N^2)^s\|\phi\|_2^2$。取非零 $\phi$，当 $2s>2/3$ 时，左端与 $\|u^{(N)}\|_2^2+Q_2(u^{(N)})$ 的比值无界，排除了所给统一估计。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 如例 1.1，$H_nv=mv$，且 $v'=-mxv$。由乘积求导，

$$
H_n(xv)=xH_nv-2v'=3m x v.
$$

函数 $xv$、其导数和任意固定多项式权重的乘积都在 $L^2$，而在 $[-R,R]$ 上分部积分产生的端点项是多项式乘上 $e^{-mR^2}$，随 $R\to\infty$ 消失。因此 $q_n(xv)=\langle H_n(xv),xv\rangle=3m\|xv\|_2^2$，所求商为 $3m$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** $u_R$ 与 $y$ 无关，故 $Yu_R=0$。令 $z=x/R$，得到

$$
\|u_R\|_2^2=\|\phi\|_2^2,
\qquad Q(u_R)=R^{-2}\|\phi'\|_2^2.
$$

由于 $\phi\ne0$，前者是固定正数，后者趋于零。因此没有与 $u$ 无关的常数 $C$ 能在零模类中保证 $\|u\|_2^2\le C Q(u)$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** $\partial_y u$ 的支撑也在 $\{|x|\ge\delta\}$，故 $\|\partial_yu\|_2^2\le\delta^{-2}\|x\partial_yu\|_2^2$。按第一章的 Fourier 范数，

$$
\|u\|_{H^1}^2=\|u\|_2^2+\|Xu\|_2^2+\|\partial_yu\|_2^2
\le\|u\|_2^2+\max(1,\delta^{-2})Q(u).
$$

当支撑靠近 $x=0$，将 $Y$ 换回 $\partial_y$ 所需的因子 $|x|^{-1}$ 失去一致上界，这正是估计的退化步骤。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 由 (1.3) 和 Parseval，

$$
Q(u)\ge\sum_{|n|\ge N}|n|\|u_n\|_2^2\ge N\sum_{|n|\ge N}\|u_n\|_2^2=N\|u\|_2^2.
$$

例 1.1 中取 $n=N$，可用截断的高斯函数 $v_R$ 构造 $u_R=v_R(x)e^{iNy}$。其唯一非零模态在允许的范围内，且 $Q(u_R)/\|u_R\|_2^2=q_N(v_R)/\|v_R\|_2^2\to N$。所以常数无法增大。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 当 $x>0$，有 $u'=-(x/2)e^{-x}$，故 $u''=((x-1)/2)e^{-x}$，而 $u-u''=e^{-x}$。$u$ 是偶函数，所以在 $x<0$ 有 $u-u''=e^x$。左右的一阶导数均趋于零，分段二阶导数拼成其弱二阶导数，在零处没有额外的点质量。$u$ 和 $u'$ 都在 $L^2(\mathbb R)$，用截断与磨光可逼近于 $C_c^\infty(\mathbb R)$ 的 $H^1$ 范数，作为与 $y$ 无关的函数也就属于 $V$。对测试函数分部积分给出弱方程，按密度延拓到所有 $V$ 测试函数。由命题 2.1 的唯一性，它就是所求能量解。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 令 $v(x)=e^{-mx^2/2}$。第一章已算出 $H_nv=mv$，故

$$
u(x,y)=\frac{v(x)e^{iny}}{1+m}
$$

逐点满足 $(1+P)u=f$。$v,v',xv$ 都在 $L^2$，按例 1.1 取截断可见 $u\in V$。分部积分和密度给出能量方程，由唯一性完成验证。此时 $u_n=v/(1+m)$ 且 $f_n=v$，所以 $(1+|n|)\|u_n\|_2=\|f_n\|_2$，等号确实可达。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 由分布乘积的 Leibniz 公式和分布偏导的交换性，$YXu=x\partial_x\partial_yu$，$XYu=x\partial_x\partial_yu+\partial_yu$。两项均在 $L^2$，且 (2.3) 给出

$$
\|YXu\|_2\le\sqrt{3/2}\,\|f\|_2,\qquad
\|XYu\|_2\le(1+\sqrt{3/2})\|f\|_2.
$$

因此 $XYu-YXu=\partial_yu$，与第一章对测试函数的交换子计算一致。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 对每个 $n$，由 (2.2) 得

$$
n^2\|u_n\|_2\le\frac{n^2}{1+|n|}\|f_n\|_2\le |n|\|f_n\|_2.
$$

零模在两端都贡献零。平方求和，右端恰是 $\|\partial_y f\|_2^2$。因此模态列 $(-n^2u_n)$ 对应一个 $L^2(M)$ 函数，并通过 Fourier 分解与弱圆周微分相容可知它就是 $\partial_y^2u$。取平方根即得估计。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 取 $h(y)=\mathbf 1_{(0,\pi)}(y)$ 的周期延拓，令 $u(x,y)=e^x h(y)$。在 $-1<x<1$ 有 $u,\partial_xu\in L^2$，且 $u-\partial_x^2u=0$。若 $u$ 有连续代表，它在两个开半圆上分别必须等于 $e^x$ 和 $0$，因连续函数在开集内几乎处处相等即处处相等。两侧极限无法接合。

与原模型比较，取非零 $\chi\in C_c^\infty((-1,1))$，把这条局部解截成 $\chi(x)e^x h(y)$。对 $n\ne0$ 有 $h_n=(1-(-1)^n)/(2\pi i n)$，所以奇数 $n$ 的 $|h_n|$ 为 $1/(\pi |n|)$。因此 $\sum_n|n|\|\chi e^x h_n\|_2^2$ 发散。原模型的 (1.3) 把这一半阶频率和控制在有限能量之下，该估计通过 $V$ 的完备化仍然成立，因为 Fourier 投影连续且各项非负。这就排除了截断后的跳变作为原模型的有限能量函数。

</div>
