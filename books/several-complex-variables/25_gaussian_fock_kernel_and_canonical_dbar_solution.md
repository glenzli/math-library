# 第二十五章　在 Gaussian 权下，最小解可以精确到哪一项

上一章保证了带权非齐次方程有平方可积解，但没有标出最优的具体函数。Gaussian 权有一个特殊好处：整函数的单项式彼此正交，每个平方范数又都能直接积分。只要沿这些正交方向减掉解中可自由选择的整函数部分，就能把抽象的最小范数解写成明白的式子。对于整函数系数的右端，估计甚至变成等式；有时等式中的差属于平方可积空间，而看似组成它的两个项各自都不属于。

## 25.1 用单项式拼出 Gaussian 再生核

固定 $\alpha>0$，使用上一章的体积与内积约定，令
$$
 \mathcal F_\alpha^2=\left\{f\ {\text{整}}:\space
           \int_{\mathbb C^n}|f(z)|^2 e^{-\alpha |z|^2}dV(z)<\infty\right\}.
$$
这是加权平方空间的闭子空间。确切说，局部平方可积函数若在分布意义满足所有 $\partial_{\bar z_j}f=0$，则有整函数代表：在紧集附近卷积得到光滑解，Cauchy–Riemann 方程使它们全纯；局部 $L^2$ 收敛再由全纯函数的局部均值估计推出在稍小紧集上一致 Cauchy，故极限是原函数的全纯代表。这也说明上一章的 $\ker T$ 在此正是 $\mathcal F_\alpha^2$。

**定理 25.1（Fock 再生核）。** 对多重指标 $\gamma$，记 $z^\gamma=\prod_j z_j^{\gamma_j}$、$\gamma!=\prod_j\gamma_j!$。归一化单项式是 $\mathcal F_\alpha^2$ 的正交标准基，且
$$
 \|z^\gamma\|_\phi^2=\frac{\pi^n\gamma!}{\alpha^{n+|\gamma|}},
 \qquad
 K_\alpha(z,w)=\left(\frac\alpha\pi\right)^n
                   \exp\!\left(\alpha\sum_j z_j\overline{w_j}\right).
 \tag{25.1}
$$
对于整函数平方空间，点值泛函在 $w$ 的范数恰为 $K_\alpha(w,w)^{1/2}$。

**证明。** 先在一维分离极坐标。不同次数的单项式由角积分正交，同次数的范数平方是 $2\pi\int_0^\infty r^{2m+1}e^{-\alpha r^2}\,dr=\pi m!/\alpha^{m+1}$。多维按坐标取乘积。若 $f=\sum_\gamma a_\gamma z^\gamma$ 为整函数，对每组固定半径，在环面上用 Fourier 正交性积平方；对所得非负级数积分半径，Tonelli 给 $\|f\|_\phi^2=\sum_\gamma|a_\gamma|^2\|z^\gamma\|_\phi^2$。因此截取有限多项式在范数下逼近，不会丢掉整函数空间的任何方向。

令 $e_\gamma$ 为标准化单项式。由 (25.1) 的范数计算，级数 $\sum_\gamma e_\gamma(z)\overline{e_\gamma(w)}$ 分离成各坐标的指数级数，得到所示的 $K_\alpha$。固定 $w$ 后，$\sum_\gamma |e_\gamma(w)|^2=K_\alpha(w,w)<\infty$，所以 $K_\alpha(\cdot,w)$ 是平方空间的一个向量，且 $f(w)=\langle f,K_\alpha(\cdot,w)\rangle_\phi$。Cauchy–Schwarz 给范数上界，取与 $K_\alpha(\cdot,w)$ 成比例的函数使之取等号。$\square$

## 25.2 作用在整个函数系数上的解算子

令 $P_\alpha$ 是加权平方空间到 $\mathcal F_\alpha^2$ 的正交投影。若 $u$ 是一个 $\bar\partial u=f$ 的解，则 $u-P_\alpha u$ 是最小范数解。先对整多项式系数 $p_j$ 考察最简单的一个原解 $u_0=\sum_j\bar z_j p_j(z)$；它的非全纯部分只需要去掉一个解析导数修正。

**定理 25.2（最小解与等距常数）。** 对形式 $f=\sum_j p_j\,d\bar z_j$，每个 $p_j\in\mathcal F_\alpha^2$，其最小范数解满足
$$
 u(z)=\sum_{j=1}^n
             \left(\bar z_j p_j(z)-\alpha^{-1}\partial_{z_j}p_j(z)\right),
       \qquad \|u\|_\phi^2=\alpha^{-1}\sum_j\|p_j\|_\phi^2.
 \tag{25.2}
$$
公式中的全和有加权平方范数；对于一般系数，不能要求括号中的两种表达式各自有加权平方范数。

**证明。** 先设系数为多项式。由 (24.1)，右边的函数为 $\alpha^{-1}\sum_j D_j^*p_j$，它的 $\bar\partial$ 恰是 $f$，因为 $p_j$ 和 $\partial_{z_j}p_j$ 都全纯。这个 $f$ 在 $T^*$ 的定义域：形式伴随表达式是 Gaussian 可积的多项式，上一章已经验证该分布判据。于是 $u=\alpha^{-1}T^*f$ 正交于 $\ker T$，是最小解，并满足
$$
       \alpha\|u\|_\phi^2=\langle u,T^*f\rangle_\phi
                         =\langle Tu,f\rangle_\phi=\|f\|_\phi^2.
$$
对一般 $p_j$，以系数的有限展开逼近。多项式版本的范数等式用于差，说明对应的最小解在平方范数中收敛。$T$ 闭，极限仍解 $Tu=f$，并由正交闭性仍为最小解。与此同时，多项式逼近在每个紧集上一致：使用 (25.1) 中点值范数在紧集的一致有界性。其导数也由 Cauchy 公式局部一致收敛，于是 (25.2) 的整和逐点给这一解的代表。$\square$

当 $n=1$，例如 $p(z)=z^m$，得到 $P_\alpha(\bar z z^m)=\alpha^{-1}m z^{m-1}$，其中 $m=0$ 时右边理解为零。最小范数解的构造表明这个公式不是逐项猜出来的补丁，而是删去唯一不该出现在最小解中的解析分量。

## 25.3 极限中，分开的两项会怎样

在一维令 $p=\sum_{m\ge1}m^{-1}e_m$，其中 $e_m$ 是标准化单项式。系数平方和有限，所以 $p\in\mathcal F_\alpha^2$。但按角正交性，
$$
  \|\bar z p\|_\phi^2=\alpha^{-1}\sum_{m\ge1}\frac{m+1}{m^2}=\infty ,
  \qquad
  \|p'\|_\phi^2=\alpha\sum_{m\ge1}\frac{m}{m^2}=\infty .
$$
两个函数分别不在平方空间，而它们的指定差仍由 (25.2) 保证在平方空间中。区分点态公式和逐项在 Hilbert 范数下可积，恰是这一例子的要害。

历史来源可参看 [Bargmann 的原始论文](https://doi.org/10.1002/cpa.3160140303)。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1** 证明 $P_\alpha g$ 在 $w$ 的值为 $\langle g,K_\alpha(\cdot,w)\rangle_\phi$，即使 $g$ 不是全纯函数。求使 $(P_\alpha g)(w)=1$ 的最小范数 $g$。

</div>

<div data-mb-exercise="ch25-ex02">

**25.2** 在一维求 $P_\alpha(z^m\bar z^k)$，其中 $m,k$ 为非负整数。分别处理 $m\ge k$ 和 $m<k$，并注明所有常数。

</div>

<div data-mb-exercise="ch25-ex03">

**25.3** 在一维取 $f=(az+b)d\bar z$，其中 $a,b\in\mathbb C$。写出最小范数解并显式求其范数平方。解释为什么可以直接删掉 $az\bar z$ 的一个常量而不用删整个项。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4** 对各向异性 Gaussian 权 $\phi(z)=\sum_j\alpha_j|z_j|^2$，$\alpha_j>0$，令 $f=\sum_j p_j(z)d\bar z_j$，每个 $p_j$ 在此权下为整函数且平方可积。写出相应的最小解，证明其范数平方恰为 $\sum_j\alpha_j^{-1}\|p_j\|_\phi^2$。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5** 对固定 $\xi\in\mathbb C^n$，取 $p(z)=\exp(\sum_j\xi_j z_j)$。直接配方求 $\|p\|_\phi^2$，并求 $f=p\,d\bar z_\ell$ 的最小范数解及范数平方。

</div>

[本章习题解答](SOLUTIONS.md#第二十五章)
