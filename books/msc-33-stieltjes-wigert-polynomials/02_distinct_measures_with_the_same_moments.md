# 第二章　为什么全部矩也可能认不出原来的测度

第一章只从一列矩就算出了整套正交多项式。若把这些矩都保存下来，似乎也保存了原来测度的全部信息。然而对数变换后，乘一个整数次幂恰好使正态权重平移一个固定步长的整数倍。于是可以在权重中加一项周期振荡，或者改成只在一串对数格点上给质量，仍让每个整数次幂的积分保持相同。

<a id="lognormal-stieltjes-class"></a>

## 2.1 加进一段对所有幂都不可见的振荡

沿用[第一章](01_lognormal_moments_and_monic_polynomials.md)的参数 $0<q<1$、$\sigma^2=\log(1/q)$ 和对数正态概率 $\mu_q$。令

$$
H(x)=\sin\left(\frac{2\pi\log x}{\sigma^2}\right)\qquad (x>0).
$$

**定理 2.1（相同矩的连续测度族）。** 对 $\varepsilon\in[-1,1]$ 定义

$$
d\mu_{q,\varepsilon}(x)=(1+\varepsilon H(x))\,d\mu_q(x).
$$

这些都是概率测度。任意两个不同参数给出不同测度，但对每个整数 $n\ge0$ 它们的 $n$ 次矩均为 $q^{-n^2/2}$。

**证明。** 因 $|H|\le1$，密度因子非负。对 $n\ge0$，先用 $y=\log x$，再配方并令 $z=y-n\sigma^2$，则

$$
\int_0^\infty x^n H(x)\,d\mu_q(x)
=\frac{e^{n^2\sigma^2/2}}{\sqrt{2\pi}\sigma}
\int_{\mathbb R}e^{-z^2/(2\sigma^2)}
\sin\left(\frac{2\pi z}{\sigma^2}+2\pi n\right)\,dz=0.
$$

最后一步用 $n$ 为整数，使正弦函数保持同一个周期相位，于是被积函数关于 $z$ 为奇函数。它绝对可积，因为正弦有界且正态密度可积。取 $n=0$ 得总质量为一，其余 $n$ 给出矩公式。对 $\varepsilon\ne\varepsilon'$，两测度对测试函数 $H$ 的读数之差为 $(\varepsilon-\varepsilon')\int H^2\,d\mu_q$。正态密度处处为正，且 $H$ 在非空区间严格不为零，故此差不为零。$\square$

这个证明也给出一个 Hilbert 空间结论。$H$ 有界且非零，因而是 $L^2(\mu_q)$ 中的非零元；它与每个整数次幂 $x^n$ 正交，故与所有多项式正交。于是多项式张成的子空间在这个 $L^2$ 中不稠密，即使按照次数构造出的正交多项式已经覆盖了每一个有限度数。

<a id="lognormal-discrete-lattice-measures"></a>

## 2.2 只在一串格点上保留质量

还可以构造在可数个点上取值的概率，而且矩仍完全相同。对任意实数 $c$，令

$$
y_k=c+k\sigma^2,\qquad x_k=e^{y_k},\qquad
Z_c=\sum_{k\in\mathbb Z}e^{-y_k^2/(2\sigma^2)} .
$$

对充分大的 $|k|$，有 $|y_k|\ge |k|\sigma^2/2$，故和式的尾部由 $\sum_{k\in\mathbb Z}e^{-k^2\sigma^2/8}$ 控制。由此 $Z_c$ 有限且严格为正。定义

$$
\eta_c=\frac{1}{Z_c}\sum_{k\in\mathbb Z}e^{-y_k^2/(2\sigma^2)}\delta_{x_k}.
$$

其中 $\delta_{x_k}$ 表示 $x_k$ 处的单位点质量。各 $x_k$ 从 $0$ 的右侧延至无穷，且相邻点满足 $x_{k+1}=q^{-1}x_k$。

**命题 2.2（几何格点上的同矩概率）。** 对任意 $c$ 及任意非负整数 $n$，有 $\int x^n\,d\eta_c=q^{-n^2/2}$。当 $c,c'\in[0,\sigma^2)$ 且 $c\ne c'$ 时，$\eta_c$ 与 $\eta_{c'}$ 集中在互不相交的可数集合上。

**证明。** 逐项配方，

$$
e^{ny_k-y_k^2/(2\sigma^2)}
=e^{n^2\sigma^2/2}
 \exp\left(-\frac{(c+(k-n)\sigma^2)^2}{2\sigma^2}\right).
$$

由于 $n$ 为整数，指标替换 $k\mapsto k-n$ 只是重排双侧和，仍得到同一个归一化常数 $Z_c$。于是矩就是 $e^{n^2\sigma^2/2}=q^{-n^2/2}$。若两组格点有交点，取对数得到 $c-c'=(j-k)\sigma^2$，$j,k\in\mathbb Z$。当参数位于一个半开基本区间且互异时，这个等式不可能成立。各概率在各自的可数格点集合上质量为一，故结论成立。$\square$

## 2.3 哪些结论只依赖矩

对 $(0,\infty)$ 上的概率测度，若给定同一全部非负整数矩能唯一确定测度，则称这组矩在正半轴上**确定**。若有两个不同的概率实现同一组矩，则称其**不确定**。定理 2.1 和命题 2.2 各给出 $m_n=q^{-n^2/2}$ 不确定的一个证明。

这些不同测度在多项式空间上定义同一个内积。确实，任何 $\int P Q$ 都只涉及有限个整数矩。因此它们有同一组首一 $P_n$、同样的 $h_n$ 和三项递推系数 $\alpha_n,\beta_n$。它们对一般有界测试函数的读数却可以不同。例如，$\eta_c$ 对自己的可数格点集合给出质量一，而 $\mu_{q,\varepsilon}$ 对同一集合给出质量零。

前一章的正交方程由矩完全决定，本章的对数周期和格点重排则给出两个办法，改变了多项式所用的矩以外的测度信息。

## 习题

<div data-mb-exercise="sw-02-many-orthogonal-functions">

**2.1** 对每个整数 $\ell\ge1$，令 $H_\ell(x)=\sin(2\pi\ell\log x/\sigma^2)$。证明所有 $H_\ell$ 都与所有多项式正交，并证明 $(H_\ell)_{\ell\ge1}$ 线性无关。

</div>

<div data-mb-exercise="sw-02-perturbation-positivity">

**2.2** 对定理 2.1 的两种不同参数，找一个固定的开区间，使它们对该区间给出的概率不同。再说明把参数范围扩大到 $|\varepsilon|>1$ 时，哪一步会失效。

</div>

<div data-mb-exercise="sw-02-lattice-weight-ratio">

**2.3** 若 $w_k$ 是 $\eta_c$ 在 $x_k$ 的质量，求 $w_{k+1}/w_k$。判断向右侧格点走时该比值如何变化，并解释调节参数 $c$ 对这串比值的影响。

</div>

<div data-mb-exercise="sw-02-continuous-discrete-mixtures">

**2.4** 固定 $c\in[0,\sigma^2)$，令 $\xi_\theta=\theta\mu_q+(1-\theta)\eta_c$，其中 $0\le\theta\le1$。证明所有 $\xi_\theta$ 都有相同矩，说明怎样用一个可数集合的测度读出 $\theta$，并判断它们的首一正交多项式是否相同。

</div>

<div data-mb-exercise="sw-02-no-bounded-support">

**2.5** 证明不存在支撑在某个有限区间 $[0,R]$ 上、且具有 $m_n=q^{-n^2/2}$ 的概率测度。提示把矩估计取 $n$ 次根。

</div>
