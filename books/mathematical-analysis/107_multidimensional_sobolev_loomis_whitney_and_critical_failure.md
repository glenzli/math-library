# 第一百零七章　多维 Sobolev 不等式及临界端点反例

本章通过坐标方向的一维积分与 Loomis–Whitney 型积分不等式证明多维 Sobolev 嵌入。由 $W^{1,1}$ 型估计及幂函数变换得到 $1<p<d$ 时的临界积分指数，并考察闭包与局部估计；最后构造 $p=d$ 时上确界范数嵌入失败的反例。

## 107.1　Loomis–Whitney 型积分不等式

对 $d\ge2$、$x=(x_1,\ldots,x_d)\in\mathbb R^d$，记 $\widehat x_j$ 为删去 $x_j$ 的 $d-1$ 维坐标。若各 $g_j:\mathbb R^{d-1}\to[0,\infty)$ 可测且可积，则有
$$
\boxed{
\int_{\mathbb R^d}\prod_{j=1}^d g_j(\widehat x_j)^{1/(d-1)}dx
\le\prod_{j=1}^d\|g_j\|_1^{1/(d-1)}.
}
$$
这是 Loomis–Whitney 类型的积分不等式。下面给出归纳证明。

当 $d=2$ 时左边为 $\int_{\mathbb R^2}g_1(x_2)g_2(x_1)\,dx$，由 Fubini 等于两积分乘积。设结论在维数 $d-1\ge2$ 成立。先对 $x_d$ 积分，其中 $g_d(\widehat x_d)$ 不含 $x_d$，其余 $d-1$ 项应用等指数 $d-1$ 的 Hölder：
$$
\int_{\mathbb R}\prod_{j<d} g_j(\widehat x_j)^{1/(d-1)}\,dx_d
\le \prod_{j<d}G_j^{1/(d-1)},
$$
其中 $G_j=\int_\mathbb R g_j(\widehat x_j)\,dx_d$，是 $x_1,\ldots,x_{d-1}$ 删去 $x_j$ 后的函数，且 $\|G_j\|_1=\|g_j\|_1$（Tonelli）。记 $y=(x_1,\ldots,x_{d-1})$，剩余积分至多
$$
\int_{\mathbb R^{d-1}}g_d(y)^{1/(d-1)}
\prod_{j<d} G_j(\widehat y_j)^{1/(d-1)}dy.
$$
对此用指数 $d-1$ 和 $(d-1)/(d-2)$ 的 Hölder，得到
$$
\|g_d\|_1^{1/(d-1)}
\left(\int_{\mathbb R^{d-1}}\prod_{j<d}G_j(\widehat y_j)^{1/(d-2)}dy\right)^{(d-2)/(d-1)}.
$$
由归纳假设，括号内的积分不超过 $\prod_{j<d}\|G_j\|_1^{1/(d-2)}$，整理即证。所有积分为非负，可用 Tonelli；若某个 $g_j$ 几乎处处为零，结论亦为零，其他情形中的几乎处处有限性由右侧积分保证。

## 107.2　一阶 L¹ Sobolev 估计

**定理。** 设 $f\in C_c^1(\mathbb R^d)$ 为实函数、$d\ge2$，则
$$
\boxed{
\|f\|_{d/(d-1)}
\le \prod_{j=1}^d\|\partial_j f\|_1^{1/d}
\le \frac1d\sum_{j=1}^d\|\partial_j f\|_1 .
}
$$
证明：固定 $x$，沿第 $j$ 坐标从负无穷积分，因紧支撑，
$$
|f(x)|\le\int_\mathbb R|\partial_j f(x_1,\ldots,t,\ldots,x_d)|dt=:g_j(\widehat x_j).
$$
将各坐标方向的估计相乘，得
$$
|f(x)|^{d/(d-1)}\le \prod_{j=1}^d g_j(\widehat x_j)^{1/(d-1)}.
$$
积分并运用 107.1，右边不超过 $\prod_j\|\partial_j f\|_1^{1/(d-1)}$。取 $(d-1)/d$ 次幂得到乘积上界，再用算术几何平均得到求和界。证毕。

该证明只用一维基本定理、Tonelli 和 Hölder，因此不依赖卷积核、Fourier 变换或分数积分。这里所得常数不主张最佳性；估计给出了临界指数及各方向导数范数的依赖关系。对各向异性问题，乘积形式比求和形式更有信息，因为每一个方向的导数分别出现。

## 107.3　次临界梯度指数的 Sobolev 嵌入

设 $1<p<d$，定义 Sobolev 指数与幂次
$$
p^*=\frac{dp}{d-p},\qquad \beta=\frac{p(d-1)}{d-p}>1.
$$
令 $h=|f|^\beta$，由于 $\beta>1$ 且 $f\in C_c^1$，$h$ 也在 $C_c^1$ 内，导数满足 $|\partial_j h|\le\beta|f|^{\beta-1}|\partial_j f|$，在 $f=0$ 时导数为零。有关指数满足
$$
\beta\frac{d}{d-1}=p^*,\qquad(\beta-1)\frac{p}{p-1}=p^*.
$$
于是对 $h$ 用上一节乘积界，右端每个方向再用指数 $p,p'=p/(p-1)$ 的 Hölder：
$$
\begin{aligned}
\|f\|_{p^*}^{\beta}
&\le\prod_{j=1}^d\|\partial_j h\|_1^{1/d}\\
&\le\beta \|f\|_{p^*}^{\beta-1}\prod_{j=1}^d\|\partial_j f\|_p^{1/d}.
\end{aligned}
$$
由于 $f$ 紧支撑连续，左端范数有限。若非零可以除以 $\|f\|_{p^*}^{\beta-1}$；零函数的情形显然成立，得到
$$
\boxed{
\|f\|_{p^*}\le\frac{p(d-1)}{d-p}
\prod_{j=1}^d\|\partial_j f\|_p^{1/d}
\le\frac{p(d-1)}{d-p}\|\nabla f\|_p.
}
$$
最后 $\|\nabla f\|_p$ 使用逐点欧氏长度：每个坐标绝对值不超过它。这里的常数是有效上界，并非最佳常数。$p=1$ 一般直接使用上一节；$p=d$ 在当前代入中不再有有限 $\beta$，下文将构造反例，说明该端点不能直接改为上确界范数估计。

## 107.4　尺度变换、闭包与局部估计

对 $f_\lambda(x)=f(\lambda x)$，有 $\|f_\lambda\|_q=\lambda^{-d/q}\|f\|_q$，$\|\nabla f_\lambda\|_p=\lambda^{1-d/p}\|\nabla f\|_p$。在本节 $1<p<d$ 的情形，若要全空间上的齐次梯度估计 $\|f\|_q\le C\|\nabla f\|_p$（$1\le q\le\infty$，约定 $1/\infty=0$） 对所有非零紧支撑光滑函数及其缩放成立，则指数必须满足 $1/q=1/p-1/d$；这与上节推出的 $p^*$ 相同。若加入 $\|f\|_p$ 的非齐次型右侧，尺度必要性需要另行分析，不能直接照搬齐次论证。

对 $W^{1,p}(\mathbb R^d)$ 的闭包版本，可以把空间定义为 $C_c^\infty$ 在范数 $\|f\|_p+\|\nabla f\|_p$ 下的完备化。对于范数 Cauchy 序列 $f_n$，上节作用于差 $f_n-f_m$，保证它在 $L^{p^*}$ 中同样 Cauchy，得到极限嵌入。其 $L^{p^*}$ 极限与 $L^p$ 极限几乎处处相同：例如在有限测度球上两种收敛都蕴含依测度收敛，极限唯一，再取球的可数并。因此上界保持到完备化中的元素。若从任意弱导数定义的 Sobolev 空间出发，证明与这一完备化定义相同需要相应稠密性定理，此处不预先引用它来回避闭包论证。

同理可得局部估计：若 $R>0$ 且 $f$ 在开球 $B_{2R}$ 内光滑，并且 $f,\nabla f\in L^p(B_{2R})$，取光滑截断 $\chi$ 支撑在 $B_{2R}$、于 $B_R$ 等于一并满足 $|\nabla\chi|\le C/R$。将全局式应用于 $\chi f$ 的零延拓，得到
$$
\|f\|_{L^{p^*}(B_R)}\le C_{d,p}\big(\|\nabla f\|_{L^p(B_{2R})}+R^{-1}\|f\|_{L^p(B_{2R})}\big).
$$
缩放固定光滑径向截断即可产生这样的 $\chi$。局部估计中的额外低阶项是截断函数的导数所产生的项；该低阶项允许局部函数含非零常量部分。

## 107.5　临界梯度指数的上确界范数嵌入反例

取 $d\ge2$，对整数 $n\ge1$，在 $\mathbb R^d$ 定义径向函数
$$
f_n(x)=
\begin{cases}
n^{-1/d}\min(n,\log(1/|x|)),&0<|x|<1,\\
n^{1-1/d},&x=0,\\
0,&|x|\ge1.
\end{cases}
$$
它在 $|x|\le e^{-n}$ 上常值，在 $e^{-n}<|x|<1$ 的圆环上为缩放的对数函数，边界处连续。对每个固定 $n$，函数皆为全局 Lipschitz 连续且紧支撑，在该圆环上几乎处处有梯度模 $n^{-1/d}|x|^{-1}$，其余区域几乎处处为零。所以
$$
\|\nabla f_n\|_d^d
=n^{-1}|\mathbb S^{d-1}|\int_{e^{-n}}^1 r^{-d}r^{d-1}dr
=|\mathbb S^{d-1}|.
$$
同时 $|f_n(x)|^d\le n^{-1}(\log(1/|x|))^d$ 在单位球内，因此
$$
\|f_n\|_d^d\le \frac{|\mathbb S^{d-1}|}{n}
\int_0^\infty u^d e^{-du}du=O(n^{-1}),
$$
换元为 $u=\log(1/r)$。但 $\|f_n\|_\infty=n^{1-1/d}\to\infty$。

![二维临界 Sobolev 对数径向函数的三条折线剖面](figures/107_critical_sobolev_logarithmic_profiles.svg)

图中仅取 $d=p=2$ 和 $n=1,4,9$，横坐标为 $y=\log(1/r)$ 而非径向距离 $r$，从左至右趋向球心。折线在 $y=n$ 进入平台；其梯度平方积分等于 $2\pi\int_0^n n^{-1}dy=2\pi$，而平台高度为 $\sqrt n$。这说明临界梯度能量保持不变时，峰值仍可增长。

要把反例变成紧支撑光滑函数，取非负的 $\varphi\in C_c^\infty(B_1)$，使 $\int_{\mathbb R^d}\varphi=1$。令 $\varphi_\epsilon(x)=\epsilon^{-d}\varphi(x/\epsilon)$，并取 $F_n=f_n*\varphi_{\epsilon_n}$，其中 $0<\epsilon_n<e^{-n}/2$。核的支撑位于 $B_{\epsilon_n}$，完全落在 $f_n$ 的常值平台内，所以 $F_n(0)=f_n(0)$。若 $|x|\ge 1+\epsilon_n$，对于核支撑中的每个 $y$ 都有 $|x-y|>1$，故 $F_n(x)=0$。这样 $F_n$ 光滑且支撑在固定的 $B_2$ 内。

局部 Lipschitz 函数的分布导数等于几乎处处导数，可沿坐标直线分部积分并应用 Fubini 定理证明。于是 $\nabla F_n=(\nabla f_n)*\varphi_{\epsilon_n}$，由 Minkowski 积分不等式及核的单位质量得到 $\|\nabla F_n\|_d\le\|\nabla f_n\|_d$、$\|F_n\|_d\le\|f_n\|_d$。因此即使在 $C_c^\infty(B_2)$ 中，也不存在由 $\|f\|_d+\|\nabla f\|_d$ 统一控制 $\|f\|_\infty$ 的有限常数。更精细的临界指数可积性需要另一套不等式。

## 107.6　习题

<div data-mb-exercise="ch107-ex01">

**习题 107.1（Loomis–Whitney 型积分不等式）。** 通过归纳与两次 Hölder 严格证明 Loomis–Whitney 型乘积积分不等式，核对每一步的指数与维数。

</div>
<div data-mb-exercise="ch107-ex02">

**习题 107.2（一阶 L¹ Sobolev 估计）。** 从沿坐标的积分基本定理及乘积积分不等式推出 $W^{1,1}$ 临界指数界及其乘积形式。

</div>
<div data-mb-exercise="ch107-ex03">

**习题 107.3（次临界 Sobolev 嵌入）。** 通过 $|f|^\beta$ 的代入证明 $1<p<d$ 的完整 Sobolev 估计，准确计算两个幂次关系。

</div>
<div data-mb-exercise="ch107-ex04">

**习题 107.4（尺度、闭包和局部估计）。** 由尺度换元证明齐次 Sobolev 指数的必要性，并证明紧支撑光滑类的完备化嵌入与局部截断估计。

</div>
<div data-mb-exercise="ch107-ex05">

**习题 107.5（临界对数径向反例）。** 计算临界对数径向函数的两种 $L^d$ 能量与上确界范数，证明临界嵌入的失败可由同一固定球内的光滑紧支撑函数实现。

</div>

[本章习题解答](SOLUTIONS.md#第一百零七章)
