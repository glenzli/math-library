# 第七十八章 Jacobi 三重积与 theta 函数的乘积和零点

前两章通过 $q$-Pochhammer 积建立了基本 $q$-级数及 $q$-Gamma 函数。这些公式大多涉及单边非负指标的级数；在椭圆函数、模形式及 Gaussian 周期化中，更重要的对象是双向整数级数。本章证明 Jacobi 三重积，将一个双边二次幂级数精确分解为三个无限乘积。常数项不是用特殊值硬猜，而是通过整数分拆的 Durfee 正方形分解得到。随后将三重积应用到 Jacobi theta 函数，直接识别其零点并算出零点导数。

## 78.1 Laurent 递推决定系数形状

固定 $0<q<1$。令

$$
F(z)=(z;q)_\infty(q/z;q)_\infty,\qquad z\in\mathbb C\setminus\{0\}.
$$

由第76章的乘积收敛结论，$F$ 在穿孔平面全纯，且在其任意紧环带上的乘积一致收敛。有限移位关系给

$$
F(qz)=(qz;q)_\infty(1/z;q)_\infty
=(qz;q)_\infty(1-1/z)(q/z;q)_\infty=-z^{-1}F(z).
$$

末式先在 $z\ne1$ 由约去因子得到，再由全纯性延伸至 $z=1$。设其 Laurent 级数为 $\sum_{n\in\mathbb Z}c_nz^n$，比较系数得

$$
q^n c_n=-c_{n+1},\qquad
c_n=c_0(-1)^nq^{n(n-1)/2}\quad(n\in\mathbb Z).
$$

这里递推对正负整数都成立。右侧的双向级数在任何紧环带上绝对一致收敛，因为二次指数衰减控制了正负两方向。因此只需确定 $c_0$。

## 78.2 Durfee 正方形恒等式与常数

利用第76章 Euler 的整函数展开，

$$
(z;q)_\infty=\sum_{n\ge0}\frac{(-1)^nq^{n(n-1)/2}z^n}{(q;q)_n},\qquad
(q/z;q)_\infty=\sum_{j\ge0}\frac{(-1)^jq^{j(j+1)/2}z^{-j}}{(q;q)_j}.
$$

两级数在给定环带上绝对一致收敛，故常数项可由逐项乘积求得：

$$
c_0=\sum_{n=0}^\infty\frac{q^{n^2}}{(q;q)_n^2}.
$$

下面用一个分拆恒等式证明这个和等于 $1/(q;q)_\infty$。整数分拆是有限非增正整数序列，其大小是各项之和，以 Ferrers 图表示为各行对应的方格。全部分拆以 $q^{|\lambda|}$ 为权重的生成函数为

$$
\sum_{\lambda}q^{|\lambda|}=\prod_{j=1}^\infty(1-q^j)^{-1}.
$$

因为每个大小为 $j$ 的部分可出现任意非负次数，对应几何级数；正项保证可作单调极限。对于一个分拆图，定义 Durfee 正方形的边长 $n$ 为图中左上角最大正方形的边长。去掉此 $n\times n$ 方阵后，右侧的剩余分拆最多有 $n$ 行，下方的剩余分拆每一行长度至多 $n$。两部分彼此独立选择，并与原分拆一一对应；右侧通过转置也化为最大部分不超过 $n$ 的分拆。两部分各自的生成函数都是 $\prod_{j=1}^n(1-q^j)^{-1}$，方阵贡献 $q^{n^2}$。因此

$$
\prod_{j=1}^\infty(1-q^j)^{-1}
=\sum_{n=0}^\infty\frac{q^{n^2}}{(q;q)_n^2}.
$$

这正好确定 $c_0=(q;q)_\infty^{-1}$。代回 Laurent 展开，得到 Jacobi 三重积

$$
\boxed{(q;q)_\infty(z;q)_\infty(q/z;q)_\infty
=\sum_{n\in\mathbb Z}(-1)^nq^{n(n-1)/2}z^n,
\qquad z\ne0.}
$$

这个证明明确给出常数，而不只是验证乘积和级数满足同一个函数方程后就声称它们相等。

## 78.3 Jacobi theta 函数的乘积

仍采用实 nome $0<q<1$，定义 Jacobi theta 函数

$$
\theta_3(z;q)=\sum_{n\in\mathbb Z}q^{n^2}e^{2inz},
\qquad
\theta_1(z;q)=2\sum_{n=0}^\infty(-1)^n q^{(n+1/2)^2}\sin((2n+1)z).
$$

二次指数衰减使它们在 $z$ 的紧复集上一致绝对收敛，故均为整函数。对三重积采用基数 $q^2$ 和变量 $-qe^{2iz}$，得到

$$
\theta_3(z;q)=\prod_{n=1}^\infty(1-q^{2n})
(1+2q^{2n-1}\cos 2z+q^{4n-2}).
$$

对 $\theta_1$，先把单边正弦级数写成双边指数形式：

$$
i\theta_1(z;q)=\sum_{n\in\mathbb Z}(-1)^nq^{(n+1/2)^2}e^{i(2n+1)z}.
$$

验证时把 $n$ 与 $-n-1$ 两项配对即可。将 $q^{1/4}e^{iz}$ 提出，余下正好对应三重积的基数 $q^2$、变量 $q^2e^{2iz}$。利用 $e^{iz}(1-e^{-2iz})=2i\sin z$，得到

$$
\boxed{\theta_1(z;q)=2q^{1/4}\sin z\prod_{n=1}^\infty
(1-q^{2n})(1-2q^{2n}\cos 2z+q^{4n}).}
$$

对于 $\theta_3$ 在 $z=\pi/2$ 的特殊值，可得 $\theta_4(0;q)=\sum_n(-1)^nq^{n^2}$ 及其乘积 $\prod_{n\ge1}(1-q^{2n})(1-q^{2n-1})^2$。另有 $\theta_2(0;q)=\sum_nq^{(n+1/2)^2}=\theta_1(\pi/2;q)$，其积为 $2q^{1/4}\prod_{n\ge1}(1-q^{2n})(1+q^{2n})^2$。

## 78.4 零点与导数

写 $q=e^{i\pi\tau}$、$\tau=i|\log q|/\pi$，其虚部为正。$\theta_1$ 的乘积因子可分解为 $(1-q^{2n}e^{2iz})(1-q^{2n}e^{-2iz})$。因而其零点恰为

$$
z=k\pi+\ell\pi\tau,\qquad k,\ell\in\mathbb Z.
$$

具体来说，$\sin z=0$ 贡献 $\ell=0$；当 $\ell\ne0$，恰有一个相应 $n=|\ell|$ 的指数因子为零。非零因子的无限乘积在给定 $z$ 处不为零，由第76章的绝对尾积收敛可知。每个零点都是单零点，因为在该处恰有一个零因子且其导数非零，其他因子积非零。特别在零点零，

$$
\theta_1'(0;q)=2q^{1/4}\prod_{n=1}^\infty(1-q^{2n})^3.
$$

这条导数公式把 theta 函数的局部线性行为编码为 $q$-乘积，下一章将借助相应 theta 常数的模变换获得 $q\uparrow1$ 时的精确乘积渐近。

## 78.5 习题

<div data-mb-exercise="ch78-ex01">

从 $F(qz)=-z^{-1}F(z)$ 求解全部 Laurent 系数递推，并证明给出的双边级数在紧环带绝对一致收敛。

</div>

<div data-mb-exercise="ch78-ex02">

通过整数分拆图说明 Durfee 正方形边长恰为 $n$ 的一一对应，并证明对应权重生成函数为 $q^{n^2}/(q;q)_n^2$。

</div>

<div data-mb-exercise="ch78-ex03">

在 Jacobi 三重积中代入适当参数，重新推导 $\theta_3(z;q)$ 与 $\theta_4(0;q)$ 的乘积表达。

</div>

<div data-mb-exercise="ch78-ex04">

证明双边指数形式确实等于 $i\theta_1(z;q)$，并由三重积得到其乘积公式。

</div>

<div data-mb-exercise="ch78-ex05">

从 $\theta_1$ 的乘积确定所有零点，并证明其为单零点。再独立求 $\theta_1'(0;q)$。

</div>

[本章习题解答](SOLUTIONS.md#第七十八章)
