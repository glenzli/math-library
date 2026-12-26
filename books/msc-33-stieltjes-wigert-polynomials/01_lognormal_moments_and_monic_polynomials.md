# 第一章　对数正态矩怎样变成一串几何零点

给正实轴上的多项式作正交化，通常要为每个次数重新解一组线性方程。对数正态测度的矩增长很快，但指数只有一个简单的二次式。把系数按这个二次式重新缩放，原来要求多个积分为零的线性条件，就变成要求一份辅助多项式在几何级数排成的点上为零。这样可以直接算出 Stieltjes–Wigert 多项式及其范数。

## 1.1 先求权重的全部幂矩

固定 $0<q<1$，置 $\sigma^2=\log(1/q)>0$。在 $(0,\infty)$ 上取概率测度

$$
d\mu_q(x)=\frac{1}{\sqrt{2\pi}\sigma x}
\exp\left(-\frac{(\log x)^2}{2\sigma^2}\right)\,dx .
$$

用 $y=\log x$ 换元后，右边成为均值为零、方差为 $\sigma^2$ 的正态测度。这说明 $\mu_q$ 是概率测度，而且在任意非空开区间上都给正质量。对每个实数 $r$，将指数配方得

$$
\begin{aligned}
m_r
&=\int_0^\infty x^r\,d\mu_q(x)\\
&=\frac{1}{\sqrt{2\pi}\sigma}\int_{\mathbb R}
       e^{ry-y^2/(2\sigma^2)}\,dy\\
&=e^{r^2\sigma^2/2}\frac{1}{\sqrt{2\pi}\sigma}
       \int_{\mathbb R}e^{-(y-r\sigma^2)^2/(2\sigma^2)}\,dy
=q^{-r^2/2}.
\end{aligned}
$$

因此所有实幂矩有限，特别是任意两个实系数多项式 $P,Q$ 都有内积

$$
\langle P,Q\rangle_q=\int_0^\infty P(x)Q(x)\,d\mu_q(x).
$$

非零多项式在 $(0,\infty)$ 的有限零集以外非零，所以内积正定。我们要找次数为 $n$、首项系数为一，且与所有低次多项式正交的多项式 $P_n$。若有两份这样的多项式，两者的差次数小于 $n$，且与自身正交，故差为零。

<a id="stieltjes-wigert-moment-transform"></a>

## 1.2 从正交方程直接求出系数

把 $P_n(x)=\sum_{k=0}^{n}c_{n,k}x^k$ 的系数送到辅助多项式

$$
A_n(z)=\sum_{k=0}^{n}c_{n,k}q^{-k^2/2}z^k.
$$

对每个 $j\ge0$，由 $m_{j+k}=q^{-(j+k)^2/2}$ 有

$$
\langle P_n,x^j\rangle_q
=q^{-j^2/2}A_n(q^{-j}).
$$

因此原来的 $n$ 个正交条件恰要求 $A_n$ 的零点为 $1,q^{-1},\ldots,q^{-(n-1)}$。首项系数也随变换得到一个确定倍数。

**定理 1.1（首一构造与平方范数）。** 对每个 $n\ge0$，所求首一多项式 $P_n$ 唯一存在，由

$$
A_n(z)=q^{-n^2/2}\prod_{j=0}^{n-1}(z-q^{-j})
$$

确定，且其平方范数为

$$
h_n=\langle P_n,P_n\rangle_q=q^{-2n^2}(q;q)_n,\qquad
(q;q)_n=\prod_{j=1}^n(1-q^j).
$$

**证明。** 空乘积取一。用显示的 $A_n$ 构造 $P_n$ 时，只须将第 $k$ 项系数乘回 $q^{k^2/2}$。因此 $P_n$ 首一，且对 $j<n$ 的正交关系逐个成立。由唯一性，它就是所求多项式。另一方面，$P_n-x^n$ 次数小于 $n$，所以

$$
h_n=\langle P_n,x^n\rangle_q
=q^{-n^2}\prod_{j=0}^{n-1}(q^{-n}-q^{-j})
=q^{-2n^2}(q;q)_n.
$$

最后一步把每个因子提出 $q^{-n}$，而剩下的指数 $n-j$ 恰遍历 $1,\ldots,n$。$\square$

为了与常用的 Stieltjes–Wigert 归一化对应，记

$$
{n\brack k}_q=\frac{(q;q)_n}{(q;q)_k(q;q)_{n-k}}
\qquad(0\le k\le n).
$$

把超出范围的系数定义为零。对内侧指标，由分母通分和
$(1-q^{n+1-k})+q^{n+1-k}(1-q^k)=1-q^{n+1}$ 得

$$
{n+1\brack k}_q={n\brack k}_q+q^{n+1-k}{n\brack k-1}_q .
$$

边缘指标也直接满足公式。以此递推，在 $\prod_{j=0}^{n-1}(1-zq^j)$ 中逐次乘入下一因子，可验其第 $k$ 次系数为 $(-1)^k q^{k(k-1)/2}{n\brack k}_q$。代回 $A_n$ 并换回 $P_n$，从而得到

$$
P_n(x)=(-1)^n q^{-n^2+n/2}\sum_{k=0}^n(-1)^k q^{k^2-k/2}{n\brack k}_q x^k.
$$

若采用 NIST 所列 $S_n(x;q)$，此处的 $P_n(x)$ 就是将 $S_n(x/\sqrt q;q)$ 乘以 $(-1)^nq^{-n^2+n/2}(q;q)_n$ 后取成的首一形式。[NIST DLMF 18.27.18](https://dlmf.nist.gov/18.27.E18)

<a id="stieltjes-wigert-three-term-recurrence"></a>

## 1.3 不重新积分也能算出下一项

**命题 1.2（三项递推）。** 设 $P_{-1}=0$、$P_0=1$，则对 $n\ge0$，

$$
P_{n+1}(x)=(x-\alpha_n)P_n(x)-\beta_n P_{n-1}(x),
\quad
\alpha_n=q^{-2n-1/2}(1+q-q^{n+1}),
$$

其中 $\beta_0=0$，且对 $n\ge1$ 有 $\beta_n=q^{-4n+2}(1-q^n)$。

**证明。** 由于 $P_0,\ldots,P_{n+1}$ 首一次数各异，它们是次数至多 $n+1$ 的多项式空间的一组基。把 $xP_n$ 在这组基中展开，最高项是 $P_{n+1}$。对 $j\le n-2$，$\langle xP_n,P_j\rangle_q=\langle P_n,xP_j\rangle_q=0$，故余项只可能来自 $P_n,P_{n-1}$。在 $n\ge1$ 时，$xP_{n-1}$ 的最高项是 $P_n$，故 $P_{n-1}$ 在展开中的系数为 $\langle xP_n,P_{n-1}\rangle_q/h_{n-1}=h_n/h_{n-1}$，即 $\beta_n$。

记 $d_n$ 为 $P_n$ 的次高项系数，$d_0=0$。由 $A_n$ 的根之和，

$$
d_n=-q^{-n+1/2}\sum_{j=0}^{n-1}q^{-j}
=-q^{-2n+3/2}\frac{1-q^n}{1-q}\qquad(n\ge1).
$$

比较 $xP_n=P_{n+1}+\alpha_nP_n+\beta_nP_{n-1}$ 的 $x^n$ 项，得到 $\alpha_n=d_n-d_{n+1}$。代入并化简得上述表达式，$n=0$ 时也成立，因为 $\alpha_0=-d_1=q^{-1/2}$。$\square$

**命题 1.3（所有零点都在正实轴简单出现）。** 对 $n\ge1$，$P_n$ 在 $(0,\infty)$ 上恰有 $n$ 个彼此不同的零点。

**证明。** 将 $P_n$ 在 $(0,\infty)$ 内的所有变号零点列为 $r_1,\ldots,r_\ell$。若 $\ell<n$，令 $Q(x)=\prod_{j=1}^{\ell}(x-r_j)$。$P_n Q$ 在每个 $r_j$ 处同时改变两个因子的符号，在其他零点不变号，因此它在整个正实轴具有固定符号，且在某个非空开区间严格不为零。这使 $\langle P_n,Q\rangle_q$ 不为零，与 $\deg Q=\ell<n$ 矛盾。所以有至少 $n$ 个变号零点，次数恰为 $n$ 又迫使它们都简单，并且已经包含所有根。$\square$

## 习题

<div data-mb-exercise="sw-01-moments">

**1.1** 用矩公式证明 $m_{-r}=m_r$。当 $q=1/4$ 时，计算 $m_1,m_2,m_3$ 以及 $x$ 在 $\mu_q$ 下的方差。

</div>

<div data-mb-exercise="sw-01-first-polynomials">

**1.2** 直接用 $A_n$ 的乘积写出 $P_1,P_2$，用矩公式核对 $P_2$ 与 $1,x$ 的两个正交条件。

</div>

<div data-mb-exercise="sw-01-fixed-degree-limit">

**1.3** 固定次数 $n$，证明当 $q\uparrow1$ 时 $P_n(x)$ 的系数逐个趋于 $(x-1)^n$ 的系数。对 $n\ge1$ 求 $h_n$ 的极限。

</div>

<div data-mb-exercise="sw-01-recurrence-check">

**1.4** 取 $q=1/2$，计算 $\alpha_0,\alpha_1,\beta_1$，用三项递推写出 $P_2$。再直接用 $h_1/h_0$ 核对 $\beta_1$。

</div>

<div data-mb-exercise="sw-01-least-norm-monic">

**1.5** 证明在所有次数为 $n$ 的实首一多项式中，$P_n$ 唯一使 $\int P(x)^2\,d\mu_q(x)$ 最小，给出最小值。

</div>
