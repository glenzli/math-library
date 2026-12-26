# 习题解答

## 第一章　一个平坦接缝有多光滑

<div data-mb-solution="gevrey-01-analytic-factorials-answer" data-mb-for="gevrey-01-analytic-factorials">

**1.1** 逐次求导得到 $f^{(n)}(x)=n!(1-x)^{-n-1}$，其中 $n=0$ 对应原函数。在 $[-r,r]$ 上有 $1-x\ge1-r>0$，故

$$
\sup_{|x|\le r}|f^{(n)}(x)|\le (1-r)^{-1}\bigl((1-r)^{-1}\bigr)^n n!.
$$

因此可取 $C=A=(1-r)^{-1}$ 的阶一估计。

</div>

<div data-mb-solution="gevrey-01-flat-composition-answer" data-mb-for="gevrey-01-flat-composition">

**1.2** $\alpha=1/2$ 时，推论 1.4 给出 $F_{1/2}$ 的精确阶为 $1+1/(1/2)=3$。而对 $x\ne0$，

$$
F_{1/2}(x^4)=\exp\bigl(-(x^4)^{-1/2}\bigr)=e^{-1/x^2}.
$$

在 $x=0$ 两侧平坦延拓的值都是零。故复合函数在整个实轴上等于 $F_2(x)+F_2(-x)$，属于 $G^{3/2}$，且在零点平坦。若它在零点附近属于更小阶，它在正侧的值 $e^{-1/x^2}$ 仍必须服从引理 1.3 的更快衰减或恒零条件。推论 1.4 同样的正侧比较排除此事，所以其精确阶为 $3/2$。

</div>

<div data-mb-solution="gevrey-01-affine-rescale-answer" data-mb-for="gevrey-01-affine-rescale">

**1.3** 令 $g(x)=F_\alpha(\tau(x-b))$。链式法则给出 $g^{(n)}(x)=\tau^n F_\alpha^{(n)}(\tau(x-b))$。因此若 $F_\alpha$ 的上界常数为 $C,A$，则 $g$ 的常数可取 $C,\tau A$，阶不变。反过来，由 $F_\alpha(y)=g(b+y/\tau)$，如果 $g$ 在 $b$ 的某个邻域有阶 $s$ 的导数上界，则 $F_\alpha$ 在 $0$ 的对应邻域有同阶上界，常数 $A$ 乘 $1/\tau$。推论 1.4 因而排除低于 $1+1/\alpha$ 的阶。

</div>

<div data-mb-solution="gevrey-01-compact-exact-order-answer" data-mb-for="gevrey-01-compact-exact-order">

**1.4** 当 $x\le0$ 时第一因子为零，当 $x\ge1$ 时第二因子为零，而 $(0,1)$ 内两因子严格为正，故支撑是 $[0,1]$。第一章的乘积与反射性质给出阶 $1+1/\alpha$ 的上界。它在 $0$ 平坦，因为 Leibniz 公式中的每项都含 $F_\alpha$ 的某阶导数在 $0$ 的取值。

当 $0<x<1/2$ 时，$F_\alpha(1-x)=e^{-(1-x)^{-\alpha}}\ge e^{-2^\alpha}$，故

$$
G(x)\ge e^{-2^\alpha}\exp(-x^{-\alpha}).
$$

若它在 $0$ 附近属于 $1<s<1+1/\alpha$，引理 1.3 迫使它至多为 $C\exp(-c x^{-1/(s-1)})$，其指数的幂大于 $\alpha$，与上述下界在 $x\downarrow0$ 时冲突。阶一也由平坦和正侧非零排除，所以所求阶精确。

</div>

<div data-mb-solution="gevrey-01-derivative-stability-answer" data-mb-for="gevrey-01-derivative-stability">

**1.5** 在同一个紧区间上，

$$
\|(f')^{(n)}\|_\infty\le C A^{n+1}((n+1)!)^s=C A\,A^n(n+1)^s(n!)^s.
$$

对整数 $n\ge0$ 有 $n+1\le2^n$，所以右端至多 $C A(A2^s)^n(n!)^s$。因此可取 $C'=C A$、$A'=A2^s$，得到 $f'\in G^s(I)$。

</div>

## 第二章　导数界何时允许一个紧支撑函数

<div data-mb-solution="gevrey-02-two-boxes-answer" data-mb-for="gevrey-02-two-boxes">

**2.1** 在卷积积分中，需要同时满足 $|u|\le a$ 和 $|x-u|\le a$。相应的两个闭区间为 $[-a,a]$ 和 $[x-a,x+a]$，重叠长度是 $\max(2a-|x|,0)$。故

$$
(H_a*H_a)(x)=\frac{\max(2a-|x|,0)}{4a^2}.
$$

这是一种非负的连续三角形函数，支撑为 $[-2a,2a]$。直接积分得 $2\int_0^{2a}(2a-x)/(4a^2)\,dx=1$，与两个盒核的积分相乘一致。

</div>

<div data-mb-solution="gevrey-02-localize-supported-function-answer" data-mb-for="gevrey-02-localize-supported-function">

**2.2** 取 $x_0\in I$ 和 $r>0$ 使 $[x_0-r,x_0+r]\subset I$，再取 $\varepsilon>0$ 使 $\varepsilon B<r$。定义 $g(x)=\varepsilon^{-1}u((x-x_0)/\varepsilon)$。支撑包含在 $[x_0-\varepsilon B,x_0+\varepsilon B]$，用 $y=(x-x_0)/\varepsilon$ 换元可知积分保持为一。若 $\|u^{(n)}\|_\infty\le C M_n$，则

$$
\|g^{(n)}\|_\infty\le C\varepsilon^{-1}(\varepsilon^{-1})^n M_n.
$$

因此缩放后仍是相同 $M$ 的函数类，只需把允许的两个估计常数分别取为 $C\varepsilon^{-1}$ 与 $\varepsilon^{-1}$。

</div>

<div data-mb-solution="gevrey-02-logarithmic-threshold-answer" data-mb-for="gevrey-02-logarithmic-threshold">

**2.3** 当 $\beta\ge0$ 时，$n$ 与 $(\log(n+1))^\beta$ 均为正且随 $n$ 非降，故比值 $\mu_n$ 非降，$M$ 对数凸。对于 $n\ge2$，$\log n\le\log(n+1)\le2\log n$，所以倒数比值级数与 $\sum_{n\ge2}1/(n(\log n)^\beta)$ 有相同的敛散性。后一列对应的正函数在 $x\ge2$ 递减，故可用积分判别。令 $u=\log x$，得

$$
\int_2^\infty\frac{dx}{x(\log x)^\beta}=\int_{\log2}^\infty u^{-\beta}\,du,
$$

它恰在 $0\le\beta\le1$ 时发散。因此由定理 2.3，准解析的全部参数是 $0\le\beta\le1$，其余参数允许非零紧支撑函数。

</div>

<div data-mb-solution="gevrey-02-gevrey-weight-series-answer" data-mb-for="gevrey-02-gevrey-weight-series">

**2.4** 对 $M_n=(n!)^s$，有 $\mu_j=j^s$，所以可取 $a_j=j^{-s}$ 对 $j\ge1$，另取 $a_0=1$。当 $s>1$ 时，$\sum_j a_j<\infty$。定理 2.1 的导数界为

$$
\|u^{(n)}\|_\infty\le\frac1{2a_0}\prod_{j=1}^n a_j^{-1}=\tfrac12(n!)^s.
$$

当 $s=1$ 时，$\sum_j a_j$ 是发散的调和级数，定理 2.3 给出准解析性。任何紧支撑光滑函数在支撑以外的实点都平坦，故若它还属于阶一类，准解析性会令它在全实轴恒零。

</div>

<div data-mb-solution="gevrey-02-accumulating-zeros-answer" data-mb-for="gevrey-02-accumulating-zeros">

**2.5** 先从不同零点中取一列严格单调、从同一侧趋近 $x_0$ 的子列。连续性给出 $f(x_0)=0$。对每两个相邻零点之间用 Rolle 定理，得到一列 $f'$ 的不同零点，也趋向 $x_0$，故 $f'(x_0)=0$。依次对每阶导数重复此论证，所有点都选在先前相邻零点之间，所得序列仍趋向 $x_0$。于是 $f^{(n)}(x_0)=0$ 对所有 $n\ge0$ 成立。由定理 2.3 的准解析性，$f$ 在整个连通区间 $I$ 上恒零。

</div>
