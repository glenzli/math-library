# 习题解答

## 第一章　对数正态矩怎样变成一串几何零点

<div data-mb-solution="sol-sw-01-moments" data-mb-for="sw-01-moments">

**1.1** 公式 $m_r=q^{-r^2/2}$ 只依赖 $r^2$，故 $m_{-r}=m_r$。取 $q=1/4$，

$$
m_1=2,\qquad m_2=16,\qquad m_3=512.
$$

方差为 $\mathbb E[x^2]-(\mathbb E[x])^2=16-2^2=12$。

</div>

<div data-mb-solution="sol-sw-01-first-polynomials" data-mb-for="sw-01-first-polynomials">

**1.2** 由 $A_1(z)=q^{-1/2}(z-1)$ 换回系数得到 $P_1(x)=x-q^{-1/2}$。而 $A_2(z)=q^{-2}(z-1)(z-q^{-1})$，所以

$$
P_2(x)=x^2-q^{-5/2}(1+q)x+q^{-3}.
$$

对 $1$，用 $m_2,q^{-5/2}(1+q)m_1,q^{-3}m_0$ 三项计算内积，结果为

$$
q^{-2}-q^{-3}(1+q)+q^{-3}=0 .
$$

对 $x$，同理计算得

$$
q^{-9/2}-q^{-9/2}(1+q)+q^{-7/2}=0 .
$$

因此两个正交条件都成立。

</div>

<div data-mb-solution="sol-sw-01-fixed-degree-limit" data-mb-for="sw-01-fixed-degree-limit">

**1.3** 当 $q\uparrow1$，对固定 $n$ 与 $0\le j<n$，每个 $q^{-j}$ 趋于一，系数因子 $q^{-n^2/2}$ 也趋于一。因 $A_n$ 是有限乘积，其系数逐个趋于 $(z-1)^n$ 的相应系数。把第 $k$ 个系数乘回 $q^{k^2/2}$ 时，该因子同样趋于一，所以 $P_n$ 趋于 $(x-1)^n$ 的系数列。若 $n\ge1$，$h_n=q^{-2n^2}\prod_{j=1}^n(1-q^j)$ 中首因子趋一，乘积趋零，所以 $h_n\to0$。

</div>

<div data-mb-solution="sol-sw-01-recurrence-check" data-mb-for="sw-01-recurrence-check">

**1.4** 代 $q=1/2$ 到递推系数，得

$$
\alpha_0=\sqrt2,\qquad
\alpha_1=2^{5/2}(1+1/2-1/4)=5\sqrt2,\qquad
\beta_1=(1/2)^{-2}(1-1/2)=2.
$$

于是 $P_1=x-\sqrt2$，并且

$$
P_2=(x-5\sqrt2)(x-\sqrt2)-2=x^2-6\sqrt2 x+8.
$$

由 $h_0=1$ 及 $h_1=q^{-2}(1-q)=2$，直接得到 $h_1/h_0=2$，与 $\beta_1$ 一致。

</div>

<div data-mb-solution="sol-sw-01-least-norm-monic" data-mb-for="sw-01-least-norm-monic">

**1.5** 设 $Q$ 是次数为 $n$ 的另一首一多项式，写 $Q=P_n+R$。由于最高次项抵消，$R$ 的次数小于 $n$，故 $\langle P_n,R\rangle_q=0$。所以

$$
\int Q^2\,d\mu_q=h_n+\int R^2\,d\mu_q\ge h_n.
$$

由内积的正定性，等号只在 $R=0$ 时取得，因此 $P_n$ 是唯一最小者，最小值为 $q^{-2n^2}(q;q)_n$。

</div>

## 第二章　为什么全部矩也可能认不出原来的测度

<div data-mb-solution="sol-sw-02-many-orthogonal-functions" data-mb-for="sw-02-many-orthogonal-functions">

**2.1** 用定理 2.1 的配方，在 $n$ 次矩的积分中，会把正弦相位加上 $2\pi\ell n$。由于 $\ell$ 和 $n$ 都是整数，函数仍是关于平移后变量的奇函数，故 $\int x^n H_\ell(x)\,d\mu_q(x)=0$。由线性性，每个 $H_\ell$ 与所有多项式正交。

若有限线性组合 $\sum_{\ell=1}^M a_\ell H_\ell$ 在 $L^2(\mu_q)$ 中为零，它是连续函数，而 $\mu_q$ 给每个非空开区间正质量，因此这个组合在正实轴处处为零。换 $y=\log x$ 后，在 $[0,\sigma^2]$ 内把该等式乘以 $\sin(2\pi j y/\sigma^2)$ 再积分。不同整数频率的乘积积分为零，相同频率的平方积分为 $\sigma^2/2$，可由和差化积与整周期积分得到。于是 $a_j=0$ 对每个 $j$ 成立，证得线性无关。

</div>

<div data-mb-solution="sol-sw-02-perturbation-positivity" data-mb-for="sw-02-perturbation-positivity">

**2.2** 取 $A=(1,e^{\sigma^2/2})$。在此区间 $\log x\in(0,\sigma^2/2)$，故 $H(x)>0$。两参数给出的概率之差为

$$
\mu_{q,\varepsilon}(A)-\mu_{q,\varepsilon'}(A)
=(\varepsilon-\varepsilon')\int_A H\,d\mu_q .
$$

后面的积分严格为正，所以概率不同。若 $|\varepsilon|>1$，可以取一个点使 $H(x)=-\operatorname{sgn}(\varepsilon)$。该点及其周围某个开区间有 $1+\varepsilon H(x)<0$，于是这份密度在这个区间给负质量，无法成为概率测度。

</div>

<div data-mb-solution="sol-sw-02-lattice-weight-ratio" data-mb-for="sw-02-lattice-weight-ratio">

**2.3** 归一化因子在比值中消去，因此

$$
\frac{w_{k+1}}{w_k}
=\exp\left(-\frac{(c+(k+1)\sigma^2)^2-(c+k\sigma^2)^2}{2\sigma^2}\right)
=e^{-c}q^{k+1/2}.
$$

由于 $0<q<1$，这串比值随 $k$ 增加严格递减。将 $c$ 增加 $\Delta c$ 会把每个同编号比值都乘以 $e^{-\Delta c}$，这对应整串对数格点作相同平移。

</div>

<div data-mb-solution="sol-sw-02-continuous-discrete-mixtures" data-mb-for="sw-02-continuous-discrete-mixtures">

**2.4** 对每个整数 $n\ge0$，两组成概率有同一个 $n$ 次矩，所以按线性性，任意混合 $\xi_\theta$ 的该矩也为 $q^{-n^2/2}$。以 $D_c=\{e^{c+k\sigma^2}:k\in\mathbb Z\}$ 表示格点集合。它可数，故 $\mu_q(D_c)=0$，而按构造 $\eta_c(D_c)=1$。因此 $\xi_\theta(D_c)=1-\theta$，用这一事件的概率即可恢复 $\theta$。尽管测度随参数改变，所有多项式内积只由矩决定，因此首一正交多项式是同一组 $P_n$。

</div>

<div data-mb-solution="sol-sw-02-no-bounded-support" data-mb-for="sw-02-no-bounded-support">

**2.5** 若概率测度集中在 $[0,R]$，则 $\int x^n\,d\mu\le R^n$ 对每个正整数 $n$ 成立。若这些积分等于 $q^{-n^2/2}$，两边取 $n$ 次根，得 $q^{-n/2}\le R$。左侧随 $n\to\infty$ 无界，与固定的有限 $R$ 冲突。

</div>
