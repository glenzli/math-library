# 第二十一章　圆盘真的变形了，二阶亏量会记住哪一种波纹

在等面积类中，圆盘的一阶域导数为零，但这不等于给它的每一段边界同样的自由。把圆盘向右挪一点、把轮廓捏成椭圆、把轮廓变成细波纹，都可以在一阶保持面积；三种操作的二阶刚度却不同。本章不先引用一般的二阶形状导数公式，而是把边界条件按阶展开，用两个明确的调和函数校正圆盘解。结果表明，二阶量只看一阶轮廓的 Fourier 频率，并且精确把平移从真正的形变中分出来。

## 21.1　面积固定须算到二阶

以半径 $R$ 的圆盘为基准，在极坐标中写
$$
r_\varepsilon(\theta)=R\left[1+\varepsilon f(\theta)+\varepsilon^2 g(\theta)
                             +O(\varepsilon^3)\right].
\tag{21.1}
$$
假定括号的误差对 $\theta$ 一致，轮廓对小 $\varepsilon$ 光滑且为正，$f,g$ 为实的三角多项式。令 $\langle f\rangle=(2\pi)^{-1}\int_0^{2\pi}f\,d\theta$。由面积 $\frac12\int_0^{2\pi}r_\varepsilon^2\,d\theta$，若要求面积至少到二阶不变，必须且只需
$$
\langle f\rangle=0,\qquad
\langle g\rangle=-\tfrac12\langle f^2\rangle .
\tag{21.2}
$$
例如只写 $R(1+\varepsilon f)$ 且 $\langle f\rangle=0$，面积仍会在二阶增加。把此半径除以 $\sqrt{\langle(1+\varepsilon f)^2\rangle}$ 能使面积严格保持；它只在二阶补上空间常数，并不改动 $f$ 的任何非零频率。

## 21.2　两个调和校正与一个亏量系数

设 $f(\theta)=\sum_{n\in\mathbb Z} f_n e^{\mathrm i n\theta}$，$|D| f=\sum_n |n| f_n e^{\mathrm i n\theta}$。$\frac1R|D|$ 是圆盘边界数据的调和延拓的外法向导数算子：第 $n$ 项由 $(r/R)^{|n|}$ 延拓，边界求径向导数就有 $|n|/R$。

**定理 21.1（固定面积的圆盘扭转刚度二阶亏量）。** 在 (21.1)–(21.2) 的条件下，
$$
\mathcal T(\Omega_\varepsilon)=\frac{\pi R^4}{8}
    -\varepsilon^2\frac{R^4}{4}\int_0^{2\pi}
                       f(|D|-1)f\,d\theta+O(\varepsilon^3).
\tag{21.3}
$$
若将二阶变分理解成沿参数求两次导数，右边的二次项系数还需乘二。沿这个固定变形的余项常数可以依赖 $f,g$ 与边界的余项界，不是对任意频率的统一剩余估计。

**证明。** 令 $u_0=(R^2-r^2)/4$，并令 $u_1,u_2$ 为在基准圆盘有以下边界数据的调和多项式：
$$
u_1(R,\theta)=\tfrac12 R^2 f,\qquad
u_2(R,\theta)=\tfrac12 R^2 g+\tfrac14 R^2 f^2
                                    -Rf\,\partial_r u_1(R,\theta).
\tag{21.4}
$$
把 $u_{\rm app}=u_0+\varepsilon u_1+\varepsilon^2u_2$ 代到 $r_\varepsilon$，常数项、一阶项和二阶项都为零，残差 $O(\varepsilon^3)$；两项调和所以 $-\Delta u_{\rm app}=1$ 精确成立。三角多项式的调和延拓是整个平面上的调和多项式，可在靠近并略超出基准圆周的部分使用。由最大值原理，真实解与 $u_{\rm app}$ 在新域的差一致为 $O(\varepsilon^3)$。

计算积分时，$u_0$ 在 $r=R$ 为零；径向原函数 $\int_0^r u_0(s)\,s\,ds$ 的二阶导数在 $R$ 为 $-R^2/2$，所以换到新域使 $u_0$ 积分的二次项减少 $(R^4/4)\int f^2$。$\varepsilon u_1$ 的主积分一阶项为零，由调和函数圆平均与 (21.2) 得到；边界上移动的二次项为 $R^2\int f\,u_1(R)=(R^4/2)\int f^2$。对 $\varepsilon^2u_2$，只需在旧圆盘积分，值是 $\varepsilon^2(R^2/2)\int u_2(R)$。用 (21.2) 代入 (21.4)，该积分里的 $g$ 与 $f^2$ 项互相抵消，余下 $-\varepsilon^2(R^3/2)\int f\partial_r u_1(R)$。由 $u_1$ 的边界数据，$\partial_r u_1(R)=(R/2)|D|f$。三项合并恰给 (21.3)。证毕。

## 21.3　平移消去，余下的频率确实受罚

Parseval 等式将 (21.3) 中的积分写为
$$
\int_0^{2\pi} f(|D|-1)f\,d\theta
           =2\pi\sum_{n\ne0}(|n|-1)|f_n|^2 .
\tag{21.5}
$$
$n=0$ 由面积约束排除，$n=\pm1$ 的亏量权重恰为零，它们对应任意平移的一阶极径变分。若选定坐标使一阶中心没有移位（即 $f_{\pm1}=0$），则 (21.5) 至少为 $\int f^2$；若所有 $|n|\geq2$ 的系数均为零，该二阶亏量等于零而不能推出有限变形仍是圆盘。权重 $|n|-1$ 不像逐段的点乘：给相同的轮廓均方起伏，不同角频率受罚不同。更一般的形状 Hessian 稳定性与高阶余项的范数要求，可参照 [Dambrine–Lamboley 的原始研究](https://arxiv.org/abs/1410.2586)。

**例 21.1（椭圆校对二阶系数）。** 等面积椭圆轴长参数取 $a=Re^\varepsilon$、$b=Re^{-\varepsilon}$，由其极径在 $\varepsilon=0$ 求导得 $f=\cos 2\theta$。式 (21.3) 预言刚度减少 $\pi R^4\varepsilon^2/4$。用 (8.6) 的独立显式式，$\mathcal T=\pi R^4/(8\cosh 2\varepsilon)$，展开给同一二次项。这个核对同时用到了二阶面积修正与 Fourier 权重，若只按 $|n|$ 罚分或未扣面积变化，两边不会对齐。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1（面积不只看均值一次）。** 令 $\langle f\rangle=0$。比较 $R(1+\varepsilon f)$ 与按严格面积修正后的极径到二阶。说明修正为什么不改变一阶的非零模态。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2（两个不同频率怎样加起来）。** 取 $f=\cos2\theta+2\sin3\theta$ 并严格固定面积，求刚度的二次亏量。若换成与其均方相同的单一二阶波纹，亏量会变成多少？

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3（平移圆盘的二阶极径）。** 将圆心沿横轴移 $\varepsilon R$，保持半径 $R$ 不变，从圆方程展开得到 $f,g$。用 (21.2) 和 (21.5) 分别检验面积与刚度。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4（只固定一阶面积会误读什么）。** 本题保持 $f$ 无均值但取 $g=0$。重新保留 (21.4) 中本来会被面积修正抵消的项，给出此路径的刚度二次变化。为 $f=\cos2\theta$ 算出具体数值，并与严格等面积的结果比较。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5（共形波纹的角坐标不是原参数）。** 用 (20.3) 的映射 $\phi(z)=s(z+\varepsilon z^{m+1})$，固定面积。证明把轮廓按像域的实际极角表示时，$f=\cos m\theta$ 仍是一阶项，再用 (21.3) 核对 (20.3) 的二次系数。

</div>
