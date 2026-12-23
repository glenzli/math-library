# 第三十一章　全纯离散级数的正频率模型

圆盘上的单项式先数旋转权，从最低权开始一格一格往上；在上半平面，另一种自然的观察方式是沿水平方向平移。全纯性把每个水平频率和随高度变化的指数绑在一起：正频率随高度衰减，负频率则会增长。我们把这个事实写成一条等距变换，再计算平移和正对角矩阵各自做什么。这将把下一章所需的带角色泛函变成对变换结果取一个点值。

## 31.1　圆盘模型搬到上半平面

取整数 $\ell\ge2$，令 $c(z)=(z-i)/(z+i)$，$z=x+iy\in\mathbb H$。对 $g=\left(\begin{smallmatrix}\alpha&\beta\\\gamma&\delta\end{smallmatrix}\right)\in\operatorname{SL}_2(\mathbb R)$，写 $j(g,z)=\gamma z+\delta$。在半平面取全纯空间 $\mathcal B_\ell$，范数为
$$
 \|f\|_{\mathcal B_\ell}^2
 =\int_{\mathbb H}|f(x+iy)|^2 y^{\ell-2}\,dx\,dy .
$$
从[第三十章的圆盘模型](30_holomorphic_discrete_series_and_disk_model.md)送一个 $F$ 来，令
$$
 f(z)=(z+i)^{-\ell}F(c(z)).
\tag{31.1}
$$
直接计算得 $1-|c(z)|^2=4y/|z+i|^2$、$|c'(z)|^2=4/|z+i|^4$，故圆盘范数平方为半平面范数平方的 $(\ell-1)4^{\ell-1}/\pi$ 倍。两空间可以互转，因为 $c$ 双全纯而 $(z+i)^{-\ell}$ 从不为零。

在这个对应下，群作用为
$$
 (\pi_\ell(g)f)(z)=j(g^{-1},z)^{-\ell}f(g^{-1}z).
\tag{31.2}
$$
可用 Cayley 矩阵作用于列 $(z,1)^{\mathsf T}$ 检查：其像是 $(z+i)(c(z),1)^{\mathsf T}$。比较先乘 $g$ 或先作 Cayley 变换两条路的末坐标，圆盘的分母因子等于 $j(g,z)(gz+i)/(z+i)$；代入第三十章的逆元约定便得式（31.2）。因此 $\mathcal B_\ell$ 是同一个酉表示，并且从圆盘单项式来的 $f(z)=(z+i)^{-\ell}c(z)^j$ 张成稠密子空间。

## 31.2　一次 Fourier–Laplace 变换给出精确范数

采用 Fourier 逆变换的指数 $e^{2\pi i x\xi}$，让实数轴的 Plancherel 常数为一。取正半轴上的系数函数 $a(\xi)$，满足
$$
 \int_0^\infty |a(\xi)|^2 \xi^{1-\ell}\,d\xi<\infty .
$$

**定理 31.1（正频率模型）。** 变换
$$
 f(z)=\int_0^\infty a(\xi)e^{2\pi i \xi z}\,d\xi
\tag{31.3}
$$
给出上述加权平方可积空间到 $\mathcal B_\ell$ 的线性双射，且
$$
 \|f\|_{\mathcal B_\ell}^2
 =\frac{\Gamma(\ell-1)}{(4\pi)^{\ell-1}}
       \int_0^\infty |a(\xi)|^2\,\xi^{1-\ell}\,d\xi .
\tag{31.4}
$$

**证明。** 固定任意 $y_0>0$。Cauchy–Schwarz 将 $\int|a(\xi)|\xi^m e^{-2\pi y_0\xi}d\xi$ 控制在加权范数乘 $\bigl(\int_0^\infty \xi^{2m+\ell-1}e^{-4\pi y_0\xi}d\xi\bigr)^{1/2}$，所得积分对每个非负整数 $m$ 都有限。故在 $y\ge y_0$ 可以局部一致积分、逐次求复导，式（31.3）全纯。

对每个 $y>0$，$a(\xi)e^{-2\pi y\xi}$ 在正半轴属于普通 $L^2$，因为 $\xi^{\ell-1}e^{-4\pi y\xi}$ 有界。在负半轴补零，用 Plancherel 得
$$
 \int_{\mathbb R}|f(x+iy)|^2dx=\int_0^\infty |a(\xi)|^2 e^{-4\pi y\xi}\,d\xi .
$$
再以 $y^{\ell-2}$ 积分，非负量可交换积分，内层 Gamma 积分恰给式（31.4）的因子。这证明单射及像为闭子空间，因为系数空间完备。

为证满射，只需把前一节的稠密产生元放进像。对任意整数 $m\ge\ell$，由初等 Gamma 积分（复参数实部为正，先在正实数轴上作变量代换，再用全纯性）有
$$
 (z+i)^{-m}
 =\frac{(-2\pi i)^m}{\Gamma(m)}
   \int_0^\infty \xi^{m-1}e^{-2\pi \xi}e^{2\pi i\xi z}\,d\xi .
$$
这些系数在所需加权空间内。又 $c(z)=1-2i/(z+i)$，所以 $(z+i)^{-\ell}c(z)^j$ 是有限个上述函数的线性组合，都在像内。由像闭且含有稠密子空间，所求满射成立。

这个证明也说明「只用正频率」不是预先删掉整个空间一半后的假设，而是给出所有加权平方可积全纯函数的具体表示。

## 31.3　正半轴上的两个作用

为了使用乘法 Haar 测度，把系数改记为 $F_f(\xi)=\xi^{1-\ell/2}a(\xi)$。则式（31.4）的右侧等于常数 $\Gamma(\ell-1)/(4\pi)^{\ell-1}$ 乘 $\int_0^\infty |F_f(\xi)|^2d\xi/\xi$。记
$$
 n(b)=\begin{pmatrix}1&b\\0&1\end{pmatrix},\qquad
 g_t=\begin{pmatrix}\sqrt t&0\\0&1/\sqrt t\end{pmatrix}\quad(t>0).
$$

**命题 31.2（平移与膨胀）。** 在正半轴坐标中，两个作用分别为
$$
 F_{\pi_\ell(n(b))f}(\xi)=e^{-2\pi i b\xi}F_f(\xi),
 \qquad
 F_{\pi_\ell(g_t)f}(\xi)=F_f(t\xi).
\tag{31.5}
$$

**证明。** 由式（31.2），$n(b)$ 作用为 $f(z-b)$，直接得到相位的负号。对于 $g_t$，作用为 $t^{-\ell/2}f(z/t)$；在式（31.3）中用旧频率等于 $t$ 倍的新频率，得新系数 $t^{1-\ell/2}a(t\xi)$。乘上 $\xi^{1-\ell/2}$ 后恰是 $F_f(t\xi)$。第一算子的相位绝对值一，第二算子保持 $d\xi/\xi$，与表示酉性相符。

在这个模型里，「选择一份加法角色」可以通过读取频率点来实现；半轴的正性和式（31.5）的负号都来自同一套约定，不应各自更改。[下一章](32_archimedean_whittaker_and_gamma_integrals.md)将把这个读取操作只定义在有确定点值的稠密子空间。

## 习题

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 取 $\ell=2$、圆盘函数 $F=1$。不用搬移圆盘面积，而在半平面直接积分 $f(z)=(z+i)^{-2}$ 的范数平方，再和式（31.1）给出的常数比较。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 对 $f(z)=(z+2i)^{-\ell}$ 写出变换系数 $a(\xi)$，并求其范数平方与 $(z+i)^{-\ell}$ 的范数平方之比。再利用变量缩放直接复核该比值。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 取 $b=1/4,t=3$。分别将 $n(b)g_t$、$g_tn(b)$ 作用到同一个半轴函数上，求频率点 $1$ 处的结果，并核对两种次序的群关系。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 对 $\ell=2$ 与 $a(\xi)=\mathbf 1_{[1,2]}(\xi)$，求式（31.3）的显式全纯函数及其范数平方。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 把积分定义改为让系数为负频率指示函数 $\mathbf 1_{[-2,-1]}$。验证仍得到全纯函数，却不在 $\mathcal B_\ell$ 内；用逐层 Plancherel 找出发散的原因。

</div>

[核对本章题解](SOLUTIONS.md#第三十一章)
