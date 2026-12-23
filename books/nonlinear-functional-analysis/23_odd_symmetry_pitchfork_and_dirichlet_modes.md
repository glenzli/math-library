# 第二十三章　正与负两条解同时出现，三次项决定它们长在哪一侧

某些方程把未知量整体换号以后，只会把残差也换号。于是非零解如果存在，通常要成正负一对。上一章的分岔定理告诉我们解曲线可以按振幅写出，眼下更具体的问题是：参数从零往哪边走，才会出现这一对解？在区间上的方程里，这个侧向判断只需把三次项投影到失去可逆的那一个正弦模态上。

## 23.1　奇对称让分支参数成为偶函数

沿用[上一章](22_simple_kernel_reduction_and_local_bifurcation.md)的分解和 $\beta\ne0$ 的横截条件，现假定 $F$ 至少为 $C^3$，并对邻域内的参数满足
$$
 F(\lambda,-u)=-F(\lambda,u).
$$
由值域方程的局部唯一性，$W(\lambda,-s)=-W(\lambda,s)$，所以 $g(\lambda,s)$ 为奇函数，$h(\lambda,s)$ 为偶函数。由标量方程对 $\lambda$ 的唯一性，$\Lambda(-s)=\Lambda(s)$。这比只从分支斜率等于零知道的信息更多，因为它把两边振幅的参数精确地配对了。

**定理 23.1（奇对称分岔的开口方向）。** 令
$$
 \gamma=\frac16\,\psi\bigl(D_{uuu}^3F(0,0)[\phi,\phi,\phi]\bigr),\qquad
 c=-\gamma/\beta .
$$
则 $\Lambda(s)=c s^2+o(s^2)$。若 $c\ne0$，在充分小的局部参数范围内，$c\lambda>0$ 的那侧有恰好两个非零小解，$c\lambda<0$ 的那侧没有非零小解；两解互为相反数。这里的计数不涉及远离原点的分支。

**证明。** 由 $h(\lambda,s)=\int_0^1 g_s(\lambda,ts)\,dt$，得 $h_{ss}(0,0)=g_{sss}(0,0)/3$。对 $g$ 的复合式求三次导数，$W_s(0,0)=0$，奇性又给 $W_{ss}(0,0)=0$，余下的 $L W_{sss}$ 被 $\psi$ 消掉，故 $g_{sss}(0,0)=\psi(D_{uuu}^3F[\phi,\phi,\phi])=6\gamma$。由 $\Lambda$ 为偶函数知 $\Lambda'(0)=0$，再对 $h(\Lambda(s),s)=0$ 求两次导数得 $\beta\Lambda''(0)+2\gamma=0$，所以 $\Lambda(s)=c s^2+o(s^2)$。若 $c\ne0$，$C^2$ 正则性还给 $\Lambda'(s)=2cs+o(s)$，故在足够小的正振幅区间中严格单调；偶对称提供完全相同的负振幅解。这样的局部曲线描述只判断静态零点个数，不自动给出时间演化中的稳定性。

## 23.2　Dirichlet 问题的第一正弦模态

**例 23.2（从零长出小振幅的驻点图）。** 取实空间 $X=H^2(0,\pi)\cap H_0^1(0,\pi)$、$Y=L^2(0,\pi)$，研究
$$
 F(\lambda,u)=u''+(1+\lambda)u-u^3 .
\tag{23.1}
$$
一维零边界给 $\|u\|_\infty\le\sqrt{\pi}\,\|u'\|_2$，故三重乘积从 $X^3$ 到 $Y$ 连续，$F$ 具有所需的光滑性。线性化是 $L=u''+u$，正弦展开把它化为乘子 $1-k^2$，所以核由 $\phi(x)=\sin x$ 张成。对只含 $k\ge2$ 的任何 $L^2$ 输入，除以 $1-k^2$ 后所得系数的 $k^4$ 加权平方和仍有限，故可在 $X$ 中求逆。于是值域恰是 $\phi^\perp$；用 $X_1=X\cap\phi^\perp$ 及
$$
 \psi(f)=\frac{\int_0^\pi f(x)\sin x\,dx}{\int_0^\pi\sin^2x\,dx}
$$
作为分解。参数项是 $\lambda u$，故 $\beta=1$。三次投影为
$$
 \gamma=-\frac{\int_0^\pi\sin^4x\,dx}{\int_0^\pi\sin^2x\,dx}=-\frac34 .
$$
因此 $\lambda=\tfrac34 s^2+o(s^2)$，非零小解在 $\lambda>0$ 一侧出现，主项为 $\pm |s|\sin x$。这个计算同时解释了为何只解第一模态还不能给出精确解：$\sin^3x$ 还含第三正弦分量，须由值域方程中的 $W$ 承担。

## 23.3　不是整体奇对称时，二次修正也会改变三次投影

即使 $h_s(0,0)=0$，也不能在没有额外条件时只看 $F$ 自己的三次项。若 $W_{ss}(0,0)$ 非零，链式法则给
$$
 \frac{g_{sss}(0,0)}6
 =\psi\left(
 \frac{D^3_{uuu}F[\phi,\phi,\phi]}6+
 \frac{D^2_{uu}F[\phi,W_{ss}(0,0)]}2\right).
$$
而 $L W_{ss}(0,0)=-P D^2_{uu}F[\phi,\phi]$ 来自值域方程的二次导数。所以一个看似完全落在可解值域内的二次项，先改变 $W$，再经混合二次项反馈到标量方程。下列二维例子能把这种反馈算成一个精确的三次多项式。

## 习题

<div data-mb-exercise="ch23-ex01">

**习题 23.1。** 对标量 $F(\lambda,u)=\lambda u+u^3$，算 $\beta,\gamma$ 和分支方向，给出同一参数下的全部非零小解。

</div>

<div data-mb-exercise="ch23-ex02">

**习题 23.2。** 对 $F(\lambda,(s,w))=(\lambda s+sw,\ w+s^2)$，先做精确的值域消去，再用 23.3 节的混合二次项核对三次投影。为什么不能根据 $D_{uuu}^3F=0$ 就宣布三阶项缺失？

</div>

<div data-mb-exercise="ch23-ex03">

**习题 23.3。** 比较标量方程 $F_\pm(\lambda,u)=\lambda u\pm u^5$。在 $\beta\ne0$、$\gamma=0$ 的相同情形下，两个方程的分支开口方向和振幅随参数的尺度分别怎样？

</div>

<div data-mb-exercise="ch23-ex04">

**习题 23.4。** 在例 23.2 中，证明沿非零分支的补空间修正满足
$$
 W(\Lambda(s),s)=\frac{s^3}{32}\sin(3x)+o(s^3)\qquad\text{在 }X\text{ 中}.
$$
提示：先用值域方程取得 $W=O(s^3)$，再用 $\sin^3x$ 的三倍角展开。

</div>

<div data-mb-exercise="ch23-ex05">

**习题 23.5。** 在 (23.1) 的右端另加 $\eta u^2$，其中 $\eta\ne0$ 是固定实数。核及横截量是否改变？计算新的 $\Lambda'(0)$，解释两条正负振幅是否仍在同一个参数侧。

</div>

[本章习题解答](SOLUTIONS.md#第二十三章)
