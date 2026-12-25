# 第二十七章　计数特征函数怎样读出一维费米海的纠缠熵

上一章的独立模式把粒子数方差和纠缠熵联系了起来，但是对一段很长的费米链，一个方差还不能给精确的熵系数。本章反过来利用完整的粒子数特征函数：整数阶的 Rényi 熵恰好可以用几个特定的计数相位拼起来。对零温的一维费米海，每个相位对应一个带两个跳点的 Toeplitz 行列式；由这些跳点的幂次就能推到区间长度的对数律，而且不用把所有子系统本征值逐个求出来。

## 27.1　区间限制给出 Toeplitz 型压缩投影

考虑无限一维格，晶格间距取 $1$，零温时填满波数区间 $[-q_F,q_F]$，固定 $0<q_F<\pi$。保留长度 $L$ 的相邻格点。区域单粒子矩阵 $C_L$ 的元素为
$$
 (C_L)_{ij}=\int_{-q_F}^{q_F}e^{iq(i-j)}\frac{dq}{2\pi}
 =\begin{cases}
 q_F/\pi,&i=j,\\
 \sin(q_F(i-j))/(\pi(i-j)),&i\ne j .
 \end{cases}
 \tag{27.1}
$$
它只依赖 $i-j$，是 Toeplitz 矩阵。上一章从有限纯 Slater 态得到的约化谱公式也适用到这个有限区间：先取更大的有限周期链上的零温 Slater 态，固定区间长度 $L$，链长趋无穷时有限块的矩阵元素按 Riemann 和趋于 (27.1)。有限块的约化态由这些元素通过 Wick 行列式矩唯一决定，因而 (26.1) 可在这个极限使用。这里的 $L\to\infty$ 是随后才取的另一个极限。

记 $N_L$ 为区域粒子数，计数相位为 $\theta$。由 (26.2)，
$$
 \chi_L(\theta)=\mathbb E e^{i\theta N_L}=
         \det\!\left(I+(e^{i\theta}-1)C_L\right).
 \tag{27.2}
$$
它是符号 $f_\theta(q)=1+(e^{i\theta}-1)\mathbf1_{[-q_F,q_F]}(q)$ 的 Toeplitz 行列式；符号在填满区内取 $e^{i\theta}$，区外取 $1$。费米动量边界没有圆滑过渡，所以正好保留两个相位跳点。关于用 Toeplitz 行列式处理这类零温全计数统计的具体研究，见 [Abanov、Ivanov 与 Qian](https://doi.org/10.1088/1751-8113/44/48/485001)。

## 27.2　固定整数阶时，只要取有限个计数相位

**命题 27.1（整数 Rényi 的计数因式分解）。** 对任意整数 $n\ge2$，设
$$
 \Theta_n=\left\{\frac{(2j-n+1)\pi}{n}:j=0,\ldots,n-1\right\}.
$$
若 $\varrho_L$ 为区间的约化密度算子，则
$$
             \operatorname{tr}\varrho_L^n
                   =\prod_{\theta\in\Theta_n}\chi_L(\theta).
 \tag{27.3}
$$
特别地，$S_2(L)=-2\log|\chi_L(\pi/2)|$。

**证明。** $e^{i\theta}$ 在这个有限集合恰跑遍 $z^n=(-1)^{n-1}$ 的根。于是对 $a,b\ge0$，$\prod_{\theta\in\Theta_n}(a+b e^{i\theta})=a^n+b^n$，直接把根式分解后代入 $z=-a/b$ 即见；$b=0$ 另由连续性或直算。对每个占据概率 $\lambda_j$ 取 $a=1-\lambda_j,b=\lambda_j$，再按模式相乘，即得 (27.3)。对偶的相位 $\pm\theta$ 给共轭对，故全乘积为正实数；$n=2$ 只取 $\pm\pi/2$。$\square$

这里得到的是精确恒等式，不需要令 $L$ 很大。它也解释为什么不能只用 $\theta$ 接近零时的方差展开：除非改变问题，固定整数 $n$ 所用的几种角度并未随着 $L$ 增大而趋近零。

## 27.3　两个跳点一共贡献多大的对数项

使用 [Deift、Its 与 Krasovsky 的 Fisher–Hartwig 定理](https://doi.org/10.4007/annals.2011.174.2.12) 的纯跳点特例。令 $\beta=\theta/(2\pi)$、$\nu=q_F/\pi$，对每个固定 $|\theta|<\pi$，有
$$
 \chi_L(\theta)=e^{i\theta\nu L}(2L\sin q_F)^{-2\beta^2}
       \big[G(1+\beta)G(1-\beta)\big]^2\big(1+o(1)\big).
 \tag{27.4}
$$
这里 $G$ 是 Barnes $G$ 函数，满足 $G(1)=1$、$G(z+1)=\Gamma(z)G(z)$。核对定理参数：在两个跳点上，纯跳跃指数互为相反数 $\beta,-\beta$，幅度不产生根式指数；它们的差的绝对值小于一，落在单一领先表示的范围。连续对数部分的平均为 $i\theta\nu$。两个跳点在单位圆上的距离为 $2\sin q_F$，互作用项的指数为 $2(\beta)(-\beta)$，与 (27.4) 的尺度相合。这里调用该定理，不是在本章证明其一般 Toeplitz 渐近。

**定理 27.2（一维费米海的整数阶 Rényi 对数律）。** 固定 $0<q_F<\pi$ 和整数 $n\ge2$，则
$$
 S_n(L)=\frac{1+n^{-1}}6\log(2L\sin q_F)+c_n+o(1)
 \quad(L\to\infty),
 \tag{27.5}
$$
其中仅依赖阶数的常数为
$$
 c_n=-\frac{2}{n-1}\sum_{\theta\in\Theta_n}
                  \log\!\big[G(1+\theta/(2\pi))G(1-\theta/(2\pi))\big].
$$

**证明。** 每个 $\Theta_n$ 的相位严格在 $(-\pi,\pi)$ 内，所以可以逐个使用 (27.4)。相位集合的和为零，$e^{i\theta\nu L}$ 全部抵消；把乘积取自然对数，再除以 $1-n$，得到对数系数 $(n-1)^{-1}\sum_{\theta\in\Theta_n}2(\theta/(2\pi))^2$。计算等差中心化平方和
$$
 \sum_{j=0}^{n-1}(2j-n+1)^2=\frac{n(n^2-1)}{3}
$$
即得 $(1+n^{-1})/6$；余下的有限乘积给所写常数。$\square$

例如 $n=2$ 的系数为 $1/4$。$q_F$ 影响有效长度 $2L\sin q_F$，但在固定 $q_F$ 的前提下不改 $\log L$ 的系数。这个证明不允许把只对整数阶建立的公式直接延拓到 $n=1$，也不覆盖 $q_F$ 随 $L$ 逼近空带或满带的极限；两个跳点如果正在合并，单独的跳点渐近需重做。关于 von Neumann 熵有独立的 Toeplitz/轮廓积分推导，见 [Jin 与 Korepin 的工作](https://arxiv.org/abs/quant-ph/0304108)。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　相关矩阵为什么只记位置差。** 从费米海的动量投影求 (27.1)，写出 $\chi_L$ 的 Toeplitz 符号，并说明两个角度上的跳跃值。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　二阶、三阶各要哪些计数相位。** 写出 $\Theta_2,\Theta_3$，对单模式 $x$ 直接展开三阶的三个因子，核对 $x^3+(1-x)^3$。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　两个边界怎样给出二阶对数系数。** 在 $\theta=\pi/2$ 时读出 (27.4) 的行列式衰减指数和跳点距离因子，推导 $S_2$ 的 $\log L$ 系数及 Barnes $G$ 常数。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　半填充形成的常数差。** 对两个固定的填充端点 $q_F=\pi/2,\pi/6$，证明其固定 $n$ 的 $S_n(L)$ 渐近差趋于一个有限常数，并写出它。为何不能用同一个结论令第二个 $q_F$ 等于零？

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　数方差与二阶熵在长区间如何比较。** 用第九章的方差首项与 (27.5) 求 $S_2(L)/\operatorname{Var} N_L$ 的极限，并核对它落在第二十六章的两个常数之间。

</div>

[查看习题解答](SOLUTIONS.md#第二十七章)
