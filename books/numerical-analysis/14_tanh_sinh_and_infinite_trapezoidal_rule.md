# 第十四章　双指数变量代换与无限梯形求积

上一章通过幂函数代换改善端点光滑性。对两端均有奇异性的被积函数，还可采用将有限区间映至实线的代换，使变换后函数在两侧快速衰减。该方法需分别控制无限梯形求积的离散化误差及有限点求和的截尾误差；两项随参数变化的规律不同。

## 14.1　tanh–sinh 代换与双指数衰减

取 $\alpha,\beta>-1$，假设 $w$ 是整函数，考虑
$$
I=\int_{-1}^1 (1-x)^\alpha(1+x)^\beta w(x)\,dx .
$$
实区间上的幂取正底数的实幂。双指数变量替换是
$$
x=\tanh y(t),\qquad y(t)=\tfrac{\pi}{2}\sinh t,\qquad -\infty<t<\infty .
$$
该映射严格递增，将实线双射到开区间 $(-1,1)$。利用 $1\pm\tanh y=e^{\pm y}/\cosh y$，并计入 Jacobi 因子，得到
$$
I=\int_{\mathbb R} g(t)\,dt,\qquad
g(t)=\frac{\pi}{2}\cosh t\,e^{(\beta-\alpha)y(t)}
       [\cosh y(t)]^{-(\alpha+\beta+2)}w(\tanh y(t)).
\tag{14.1}
$$
该表达式在解析上合并了原权函数与变换导数。若 $t$ 很大，直接算 $x=\tanh y(t)$ 可能把它舍入为端点；分别计算奇异幂函数与趋零的导数可能产生无定义的浮点运算。式（14.1）避免了该形式上的不定乘积。双指数求积的原始构造见 [Takahasi 与 Mori](https://doi.org/10.2977/PRIMS/1195192451)。

**引理 14.1（解析条带内的一致双指数衰减）。** 对任意 $0<d<\pi/2$，$g$ 可解析延拓到包含 $|\operatorname{Im}z|\le d$ 的开带状域，并存在 $A,B>0$ 使
$$
|g(s+iv)|\le A e^{-B e^{|s|}},\qquad s\in\mathbb R,\ |v|\le d.
\tag{14.2}
$$

**证明。** 若 $|\operatorname{Im}z|<\pi/2$，则 $\operatorname{Re}y(s+iv)=(\pi/2)\sinh s\cos v$。$\cosh y$ 的零点都在纯虚轴上，且距原点最近的为 $\pm i\pi/2$。若 $y(s+iv)$ 取任一零点 $(k+1/2)i\pi$（$k\in\mathbb Z$），必有 $s=0$，但这时 $|\operatorname{Im}y|=(\pi/2)|\sin v|<\pi/2$，矛盾。故 $\cosh y$ 在开带状域无零点，在这个单连通区域上选取与实轴正值一致的解析对数，便给（14.1）的实幂一个解析延拓。

记 $\mu=\min(\alpha+1,\beta+1)>0$。当 $|s|$ 大且 $|v|\le d$，$|\operatorname{Re}y|$ 有 $e^{|s|}$ 的正倍数下界，且
$|\cosh y|\ge (e^{|\operatorname{Re}y|}-e^{-|\operatorname{Re}y|})/2$。因为幂指数实，解析幂的模就是相同的模幂。将这个不等式与指数项合并，得到常数乘 $e^{-2\mu|\operatorname{Re}y|}$；其中 $\operatorname{Re}y$ 为正和为负时，分别留下指数 $\alpha+1$ 与 $\beta+1$。同时 $\tanh y$ 在实部的两侧尾部一致趋于 $\pm1$，在剩余的紧矩形区域上也有界，故 $w(\tanh y)$ 有统一上界。最后 $\cosh z$ 的增长至多为 $e^{|s|}$，可通过减小双指数衰减常数吸收该增长因子。适当增大常数处理中央紧区间，即得（14.2）。

## 14.2　离散化误差与截尾误差

记 $M_d=\max_{\pm}\int_{\mathbb R}|g(s\pm id)|\,ds$，由（14.2）有限。令 $h>0$ 为变换后网格步长。采用 $\widehat g(\omega)=\int_{\mathbb R} g(s)e^{-i\omega s}\,ds$ 的 Fourier 约定。

**定理 14.2（步长误差与截尾误差）。** 对正整数 $N\ge1$，取 $Q_{h,N}=h\sum_{j=-N}^N g(jh)$，则
$$
|I-Q_{h,N}|
\le \frac{2M_d}{e^{2\pi d/h}-1}
     +\frac{2A}{B e^{Nh}}e^{-B e^{Nh}} .
\tag{14.3}
$$

**证明。** 对 $\omega>0$，在宽度 $d$ 的矩形中把 Fourier 积分线向下移至 $\operatorname{Im}z=-d$，得到 $|\widehat g(\omega)|\le M_d e^{-d\omega}$；对 $\omega<0$ 向上移，得 $M_d e^{-d|\omega|}$。闭合矩形的竖边积分趋零，是因为（14.2）对整个竖边一致成立，且这里 $\omega$ 固定。

周期化 $G_h(s)=\sum_{j\in\mathbb Z}g(s+jh)$，级数在 $[0,h]$ 上一致绝对收敛；换序和换元给其第 $\ell$ 个 Fourier 系数为 $h^{-1}\widehat g(2\pi\ell/h)$。这些系数绝对可和，所以其 Fourier 级数一致收敛到 $G_h$（所得连续函数具有相同系数，由 Fourier 系数唯一性可知相等）。在 $s=0$ 求和并乘 $h$，$\ell=0$ 项正是 $I$；剩余项由两侧几何级数控制，得到（14.3）的第一项。第一项由此控制无限梯形和的离散化误差。

被截去的 $|j|>N$ 项可用（14.2）逐项取绝对值。对每一侧，单调性给
$$
h\sum_{j=N+1}^\infty e^{-B e^{jh}}\le
\int_{Nh}^\infty e^{-B e^s}\,ds=\int_{B e^{Nh}}^\infty \frac{e^{-u}}{u}\,du
\le \frac{e^{-B e^{Nh}}}{B e^{Nh}} .
$$
两侧相加，得到第二项。

## 14.3　步长和截断节点数的选择

若 $N$ 固定，缩小 $h$ 会使第一项变小，但积分窗口 $[-Nh,Nh]$ 也跟着缩短，第二项不因此改善。实际上，固定 $N$ 令 $h\to0$ 时，因 $g$ 在零点附近连续，$Q_{h,N}\to0$，故若 $I\ne0$ 并不收敛到原积分。一种满足所需估计的参数选取是 $h=(\log N)/N$、$N\ge2$，于是 $e^{Nh}=N$；（14.3）给误差至多 $C\exp(-cN/\log N)$（常数依赖所选函数和带宽）。第一种指数衰减来自复带状域，第二种双指数衰减来自无穷远处的实轴尾部。称它为“双指数”是指变换后尾部，不是说总误差关于采样点数具有双指数衰减；若被积函数在更近的复位置有奇点，第一项也必须另行估计。

## 14.4　习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**习题 14.1（反平方根权的 tanh–sinh 代换）。** 取 $f(x)=(1-x^2)^{-1/2}$。写出变换后的 $g(t)$，用另一种变量替换核对精确积分值，并直接估计两端的双指数衰减。

</div>

<div data-mb-exercise="ch14-ex02">

**习题 14.2（解析带边界的零点）。** 找出 $\cosh((\pi/2)\sinh z)$ 在 $z=\pm i\pi/2$ 的值，比较它与（14.1）分子的 $\cosh z$。为什么不能在引理 14.1 的证明中直接把 $d$ 取成 $\pi/2$？

</div>

<div data-mb-exercise="ch14-ex03">

**习题 14.3（对数形式的稳定求值）。** 对练习 14.1 的实轴 $g(t)$，写一种用 $\log\cosh$ 计算其对数的公式。用 $|y|$ 和 $e^{-2|y|}$ 重写 $\log\cosh y$，说明如何避免先算舍入成端点的 $\tanh y$ 再乘奇异幂。

</div>

<div data-mb-exercise="ch14-ex04">

**习题 14.4（两项误差的显式参数条件）。** 已知（14.3）的 $M_d,A,B,d$，给定误差目标 $\varepsilon>0$。写一对关于 $h,N$ 的显式充分条件，使两项误差分别不超过 $\varepsilon/2$。

</div>

<div data-mb-exercise="ch14-ex05">

**习题 14.5（对称截断的奇函数精确性）。** 设 $\alpha=\beta>-1$，$w(x)=x$。不用估计（14.3），证明对于任意 $h,N$，对称截断的 $Q_{h,N}$ 已与精确积分相等。若 $\alpha\ne\beta$，指出该论证中的哪一步通常失效。

</div>
