# 第九章　能不能只积半次，再把另半次补回来

第八章的 Abel 核用两次恰好得到一次通常的积分，只多一个常数。把常数整理掉，它就有理由叫半阶积分。再把根号换成别的幂，可以得到一整族这样的算子。关键不是把整数记号随意改成分数，而是验证两次作用的阶数相加，再决定怎样利用这个运算来给方程规定初值。

## 9.1 阶数相加，常数也要接得上

对 $a>0$ 写 $\Gamma(a)=\int_0^\infty z^{a-1}e^{-z}\,dz$。有 $\Gamma(1)=1$ 且分部积分给出 $\Gamma(a+1)=a\Gamma(a)$，端点项因 $a>0$ 而消失。另一个会用到的积分是
$$
B(a,b)=\int_0^1 u^{a-1}(1-u)^{b-1}\,du
=\frac{\Gamma(a)\Gamma(b)}{\Gamma(a+b)}\qquad(a,b>0).
$$
等式可在乘积 $\Gamma(a)\Gamma(b)$ 中用 $z=z_1+z_2,\ u=z_1/(z_1+z_2)$ 证明；两个正变量的换元 Jacobian 为 $z$，积分随即分成 $\Gamma(a+b)$ 与 $B(a,b)$。特别地，第八章的平方根核积分给出 $B(1/2,1/2)=\pi$，从而 $\Gamma(1/2)=\sqrt\pi$。

**定义 9.1（左端 Riemann–Liouville 分数阶积分）。** 对 $T>0$、$\alpha>0$、$f\in L^1(0,T)$，定义
$$
(I_\alpha f)(x)=\frac1{\Gamma(\alpha)}
  \int_0^x (x-t)^{\alpha-1}f(t)\,dt. \tag{9.1}
$$
$I_0$ 另记为恒等算子，不由上面的积分定义。$I_1$ 是通常的不定积分（初值零），而 $I_{1/2}=A/\sqrt\pi$。

**命题 9.2（范数、半群与幂函数）。** 对 $\alpha,\beta>0$，$I_\alpha$ 有界地作用在 $L^1(0,T)$ 和 $C[0,T]$ 上，其相应算子范数各不超过 $T^\alpha/\Gamma(\alpha+1)$。有
$$
I_\alpha I_\beta=I_{\alpha+\beta}\quad \text{在 } L^1(0,T) \text{ 及 } C[0,T] \text{ 上}. \tag{9.2}
$$
对 $q>-1$，
$$
I_\alpha(x^q)=\frac{\Gamma(q+1)}{\Gamma(q+\alpha+1)}x^{q+\alpha}
\qquad(0<x\le T). \tag{9.3}
$$

**证明。** 对 $|f|$ 换序，在 $L^1$ 上有
$$
\|I_\alpha f\|_1
\le \frac1{\Gamma(\alpha+1)}\int_0^T (T-t)^\alpha |f(t)|\,dt.
$$
若 $f$ 连续，直接用 $\|f\|_\infty$ 界住（9.1）即得一致范数界。为看连续性，可把积分写成
$$
\frac{x^\alpha}{\Gamma(\alpha)}\int_0^1(1-v)^{\alpha-1}f(xv)\,dv.
$$
对 $x>0$ 用支配收敛，在 $x=0$ 用一致范数估计，均得连续。对 $0\le t<x$，令 $s=t+(x-t)u$，于是
$$
\int_t^x (x-s)^{\alpha-1}(s-t)^{\beta-1}\,ds
=(x-t)^{\alpha+\beta-1} B(\beta,\alpha).
$$
对 $|f|$ 用 Tonelli 定理可知二重积分的绝对量正比于 $I_{\alpha+\beta}|f|$，它几乎处处有限，所以可交换顺序。配上刚证明的 Gamma 与 Beta 关系，得（9.2）。在连续函数的情形，两边连续，故几乎处处的等式处处成立。最后对 $x^q$ 在（9.1）中令 $t=xv$，用 $B(q+1,\alpha)$ 化简，即得（9.3）。

在下一节要取消一次分数阶积分。对 $0<\alpha<1$，若 $I_\alpha f=0$ 几乎处处，则再作用 $I_{1-\alpha}$ 得 $I_1 f=0$；由连续原函数和它的几乎处处导数可知 $f=0$。因此这种取消在 $L^1$ 中是合法的。

## 9.2 先求普通导数，再补足少掉的积分

**定义 9.3（Caputo 导数）。** 对 $0<\alpha<1$ 及 $u\in AC[0,T]$，定义
$$
D^\alpha_{\mathrm C}u=I_{1-\alpha}u'\quad\text{几乎处处}. \tag{9.4}
$$
这里 $AC[0,T]$ 指常规绝对连续函数，$u'\in L^1$。和普通一阶导数一样，常函数的 Caputo 导数为零。但这里不能看见“导数”两字就假设 $u$ 的导数连续；零点附近的可积尖峰完全允许出现。

**命题 9.4（原函数恒等式与初值）。** 若 $0<\alpha<1$ 且 $u\in AC[0,T]$，则
$$
I_\alpha D^\alpha_{\mathrm C}u=u-u(0).
$$
对 $f\in L^1(0,T)$，给出初值 $u(0)=u_0$ 后，方程 $D^\alpha_{\mathrm C}u=f$ 有绝对连续解当且仅当 $I_\alpha f$ 有零初值的绝对连续代表。若存在，解由 $u=u_0+I_\alpha f$ 唯一确定（取该代表）。

**证明。** 定义 9.3 与（9.2）给 $I_\alpha D^\alpha_{\mathrm C}u=I_1u'=u-u(0)$。这也立即给出必要条件与唯一性。反过来，若 $u=u_0+I_\alpha f$ 取到符合条件的绝对连续代表，则 $I_\alpha(D^\alpha_{\mathrm C}u-f)=0$；由上一节的单射性，$D^\alpha_{\mathrm C}u=f$ 几乎处处。

如果改成先作 $I_{1-\alpha}$ 再求导，常数上就不一样了：由（9.3），$(I_{1-\alpha}1)'=x^{-\alpha}/\Gamma(1-\alpha)\ne0$。这不是本节的 Caputo 定义。两种次序不可不加条件地互换，初值写法也由此不同。

## 9.3 有记忆的一阶型方程如何解

第二章的 Volterra 迭代中，连续核累积出 $n!$ 的分母。现在的核虽然在对角线处发散，但仍可逐次加阶；相应的分母变为 $\Gamma(n\alpha+1)$。

**定理 9.5（常系数 Caputo 初值问题）。** 对 $0<\alpha<1,\ \mu,u_0\in\mathbb R$，
$$
D^\alpha_{\mathrm C}u=\mu u,\qquad u(0)=u_0 \tag{9.5}
$$
在 $AC[0,T]$ 中有唯一解
$$
u(x)=u_0 E_\alpha(\mu x^\alpha),
\qquad E_\alpha(z)=\sum_{n=0}^\infty\frac{z^n}{\Gamma(n\alpha+1)}. \tag{9.6}
$$
这里的 $E_\alpha$ 称为一参数 Mittag–Leffler 函数。

**证明。** 先说明级数可用。对 $s\ge1$，Gamma 积分中只保留 $z\in[s,s+1]$，可得 $\Gamma(s+1)\ge s^s e^{-(s+1)}$。将 $s=n\alpha$ 代入，用根值判别可知 $\sum_n |\mu|^n T^{n\alpha}/\Gamma(n\alpha+1)$ 收敛。因此（9.6）在 $[0,T]$ 上绝对且一致收敛。对于 $n\ge1$，$x^{n\alpha}$ 绝对连续，导数的 $L^1$ 范数为 $T^{n\alpha}$。乘以级数系数后也是可求和的，所以非零阶项的导数级数在 $L^1$ 中收敛。每项是其自身导数的零初值不定积分，取和后仍为一个 $L^1$ 函数的不定积分；故 $u$ 绝对连续，且 $u(0)=u_0$。

用命题 9.2 的一致范数界把 $I_\alpha$ 移入级数，再用（9.3）把每项升 $\alpha$ 阶，就得到 $u=u_0+\mu I_\alpha u$。此时 $I_\alpha(\mu u)$ 已有零初值的绝对连续代表 $u-u_0$，用命题 9.4 得原方程成立。若 $u,v$ 是两个解，命题 9.4 使差 $w=u-v$ 满足 $w=\mu I_\alpha w$。利用（9.2）迭代，对任意整数 $n\ge1$ 得
$$
\|w\|_\infty\le \frac{|\mu|^n T^{n\alpha}}{\Gamma(n\alpha+1)}\|w\|_\infty.
$$
右侧因子趋于零，因此 $w=0$。

当 $\mu=0$，解当然保持初值；把级数中阶数 $\alpha$ 改成 $1$，系数退化为 $1/n!$，恢复普通方程的指数函数。对 $0<\alpha<1$ 时，首个非常数项通常是 $x^\alpha$，初始行为并不像指数。取 $\mu<0$ 可用这类方程描述带历史记忆的松弛，但本章的解法不依赖对具体物理系统的解释。

## 延伸阅读

积分半群记号可查 [NIST DLMF §1.15 的分数阶积分条目](https://dlmf.nist.gov/1.15#vi)。关于 Abel 方程、分数阶微分方程与 Mittag–Leffler 函数的进一步关系，参见 R. Gorenflo 与 F. Mainardi 的讲义 [Fractional Calculus: Integral and Differential Equations of Fractional Order](https://arxiv.org/abs/0805.3823)。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**9.1** 先算 $I_{3/4}(x^3)$，再作 $I_{1/4}$；不给第二步直接套（9.2），而是用 Gamma 因子逐项检查它确实等于 $I_1(x^3)$。

</div>

<div data-mb-exercise="ch09-ex02">

**9.2** 对 $q>0$ 求 $D^\alpha_{\mathrm C}(x^q)$，并比较 $q=0$ 的情况。取 $\alpha=1/2$ 时，求 $u(x)=7+\sqrt x$ 的 Caputo 导数。

</div>

<div data-mb-exercise="ch09-ex03">

**9.3** 由（9.6）证明 $u(x)-u_0=\mu u_0 x^\alpha/\Gamma(\alpha+1)+O(x^{2\alpha})$ 当 $x\downarrow0$。当 $\mu u_0\ne0$ 时，能否令 $u$ 在左端有有限的通常右导数？

</div>

<div data-mb-exercise="ch09-ex04">

**9.4** 解 $D^\alpha_{\mathrm C}u=\mu u+b,\ u(0)=u_0$，其中 $b,\mu,u_0$ 都为实常数，分别处理 $\mu=0$ 和 $\mu\ne0$。

</div>

<div data-mb-exercise="ch09-ex05">

**9.5** 令 $H(z)=E_{1/2}(z)$。按级数系数证明 $H'(z)=2zH(z)+2/\sqrt\pi$，并推出 $H(z)=e^{z^2}(1+\operatorname{erf}z)$，其中 $\operatorname{erf}z=(2/\sqrt\pi)\int_0^z e^{-s^2}\,ds$（实 $z$）。

</div>
