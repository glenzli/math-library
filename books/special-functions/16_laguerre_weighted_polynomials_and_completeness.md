# 第十六章　Laguerre 多项式：半直线权重与完备性

前几章的正交多项式主要住在有限区间上。在半直线上，若仍用普通长度积分，多项式不再平方可积。乘上指数衰减的权重后，多项式又能比较，但问题随之改变：固定有限区间上的一致逼近，不能直接推到整条半直线。本章先用分部积分求 Laguerre 多项式的精确范数，再用矩和 Laplace 变换的唯一性证明它们没有漏掉任何平方可积方向。

## 16.1 指数尾部和允许的原点奇性

取 $\alpha>-1$，令 $w_\alpha(x)=x^\alpha e^{-x}$，$x>0$。对非负整数 $n$ 定义
$$
L_n^\alpha(x)=\frac{x^{-\alpha}e^x}{n!}\frac{d^n}{dx^n}(x^{n+\alpha}e^{-x}).
$$
这和[第十二章](12_jacobi_polynomials_and_rodrigues_orthogonality.md)一样是 Rodrigues 构造，但两个端点条件不同。Leibniz 展开给次数恰为 $n$ 的多项式，最高项系数为 $(-1)^n/n!$，常数项为 $\Gamma(n+\alpha+1)/[\Gamma(\alpha+1)n!]$。后面使用此归一化；其它常见归一化可与 [NIST 的正交多项式定义表](https://dlmf.nist.gov/18.3)对照。

**定理 16.1（正交、范数与微分方程）。** 对 $m,n\ge0$，
$$
\int_0^\infty L_m^\alpha(x)L_n^\alpha(x) w_\alpha(x)\,dx
=\frac{\Gamma(n+\alpha+1)}{n!}\,\delta_{mn}.
$$
并有
$$
x (L_n^\alpha)''+(\alpha+1-x)(L_n^\alpha)'+nL_n^\alpha=0.
$$

**证明。** 对次数至多 $n$ 的多项式 $p$，将 Rodrigues 公式乘 $p w_\alpha$ 积分，再分部 $n$ 次，得
$$
\int_0^\infty p L_n^\alpha w_\alpha
=\frac{(-1)^n}{n!}\int_0^\infty p^{(n)}(x)x^{n+\alpha}e^{-x}\,dx .
$$
每个边界项中 $x^{n+\alpha}e^{-x}$ 至多被求导 $n-1$ 次，故在原点至少有 $x^{\alpha+1}$ 的衰减，在无穷远则以指数衰减压过所有幂次。若 $\deg p<n$，右边为零；取 $p=L_n^\alpha$ 时，$p^{(n)}=(-1)^n$，由 Gamma 积分得范数。

为证微分方程，定义算子 $\mathcal Dp=-w_\alpha^{-1}(xw_\alpha p')'$。展开给 $\mathcal Dp=-xp''-(\alpha+1-x)p'$，保留每个有限次多项式空间，最高次 $x^n$ 的系数乘以 $n$。又因 $x w_\alpha=x^{\alpha+1} e^{-x}$ 在两端消失，$\mathcal D$ 在多项式上对加权内积对称。对任意 $\deg p<n$，$\langle \mathcal D L_n^\alpha,p\rangle=\langle L_n^\alpha,\mathcal Dp\rangle=0$。比较最高项知 $\mathcal D L_n^\alpha-nL_n^\alpha$ 属于低次空间，又与之正交，故为零。

## 16.2 在无界区间上，正交还要补哪一步

**定理 16.2（完备性）。** 多项式在 $L^2((0,\infty),w_\alpha dx)$ 中稠密，因此把各 $L_n^\alpha$ 归一化便得一组正交归一基。

**证明。** 若 $f\in L^2(w_\alpha dx)$ 与每个 $L_n^\alpha$ 正交，由各次数的最高项非零，$f$ 也与全部单项式正交。定义
$$
F(z)=\int_0^\infty f(x)w_\alpha(x)e^{zx}\,dx,\qquad \operatorname{Re}z<\tfrac12 .
$$
在此半平面的任一紧子集上，对任意固定阶数的导数，Cauchy–Schwarz 把被积项的绝对积分控制在 $\|f\|_{L^2(w_\alpha dx)}$ 乘 $x^j e^{a x}$ 的加权范数以内，其中 $a<1/2$ 可取为严格大于紧集上最大实部的常数。该范数有限，故 $F$ 全纯并可逐阶在积分内求导。$F$ 在零点的全部导数就是消失的矩，因此它在一个邻域为零，再由解析函数恒等定理在整个半平面为零。

把 $f w_\alpha$ 从半直线延成全直线上的零，Cauchy–Schwarz 与 $\int w_\alpha<\infty$ 说明这个延拓在 $L^1(\mathbb R)$。它的 Fourier 变换就是 $F$ 在虚轴上的值（频率符号任选其一），所以由 $L^1$ Fourier 变换的唯一性，延拓几乎处处为零。权重在 $(0,\infty)$ 严格为正，故 $f=0$。正交补只含零，这才得到稠密性。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 从 Rodrigues 公式算出 $L_0^\alpha,L_1^\alpha,L_2^\alpha$，并核对 $L_2^\alpha$ 的常数项。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 证明 $(L_n^\alpha)'=-L_{n-1}^{\alpha+1}$（$n\ge1$）。提示：在参数 $\alpha+1$ 的权重下积分一次。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 对 $s\ge0$ 求 $\int_0^\infty e^{-sx}L_n^\alpha(x)w_\alpha(x)\,dx$。在 $s=0$ 时单列零次项。

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 在 Laguerre 基中展开 $e^{-sx}$（$s>0$），写出 $L^2(w_\alpha dx)$ 系数，并完整核对 Parseval 等式。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 由正交性与最高两项系数推出 $xL_n^\alpha$ 的三项递推式，并用它计算 $\int_0^\infty x|L_n^\alpha(x)|^2w_\alpha(x)\,dx$。

</div>
