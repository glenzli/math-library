# 第一章　Grushin 向量场与半阶能量估计

把振荡限制在 $x=0$ 附近，$x\partial_y$ 对它的反应会变弱。可是一旦把它限制得更窄，$\partial_x$ 对它的反应就会变强。这两种代价能彼此抵消到什么程度？一个圆周 Fourier 模态就能看清这个问题。它把原本在一点退化的系数变成一维势能，把能量还能控制的导数阶数变成可计算的数。

## 1.1 退化方向和它的交换子

取圆柱 $M=\mathbb R\times\mathbb T$，其中 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$，坐标记为 $(x,y)$。积分使用 $dx\,dy/(2\pi)$，$L^2(M)$ 取复值函数，其内积对第一变量线性。测试函数空间 $\mathcal D(M)=C_c^\infty(M;\mathbb C)$ 中的函数在 $x$ 方向紧支撑，在 $y$ 方向光滑且周期。未注明区域的函数范数取 $M$ 上的 $L^2$ 范数，一维模态的范数则取 $\mathbb R$ 上的 $L^2$ 范数。

设 $X=\partial_x$、$Y=x\partial_y$，并定义 Grushin 算子和它的能量

$$
P=-X^2-Y^2=-\partial_x^2-x^2\partial_y^2,\qquad
Q(u)=\|Xu\|_2^2+\|Yu\|_2^2.
$$

在 $\mathcal D(M)$ 上分部积分，有 $\langle Pu,u\rangle=Q(u)$。$X$ 的分部积分没有无穷端点项，$Y$ 的分部积分只用到圆周周期性及 $x$ 与 $y$ 无关。主符号为 $\xi^2+x^2\eta^2$，其中 $(\xi,\eta)\in\mathbb R^2$ 是局部余切坐标。在 $x=0$ 上，它对 $\xi=0$、$\eta\ne0$ 取零，因而 $P$ 在线上失去椭圆性。

不过先后作用两个向量场，其差给出一个额外方向。对测试函数直接计算

$$
[X,Y]u\coloneqq X(Yu)-Y(Xu)=\partial_y u.
$$

所以处处有 $X$ 与 $[X,Y]$ 张成两个坐标方向。这个代数关系提示 $y$ 振荡仍有代价。定量估计还需落实到能量 $Q$，其中只出现一次的 $X$ 和 $Y$。

## 1.2 一个圆周频率对应一个振子

**外部输入定理（Fourier 正交分解和 Plancherel）。** 在归一化测度 $dy/(2\pi)$ 下，$(e^{iny})_{n\in\mathbb Z}$ 是 $L^2(\mathbb T)$ 的正交归一基，Fourier 系数给出 Parseval 等式和 $L^2$ 反演。在实线上，$\widehat v(\xi)=(2\pi)^{-1/2}\int_{\mathbb R}v(x)e^{-ix\xi}\,dx$ 从 Schwartz 函数延拓为 $L^2(\mathbb R)$ 上的酉算子。本书用前者拆开圆周模态，用后者在 $x$ 方向度量 Sobolev 阶数。把标准 Fourier 理论作为先修，具体可见 [Tao《245C, Notes 2》定理 21、推论 22 与定理 43](https://terrytao.wordpress.com/2009/04/06/the-fourier-transform/)，频率归一化按上述公式换算。

对 $u\in\mathcal D(M)$ 令

$$
u_n(x)=\int_0^{2\pi}u(x,y)e^{-iny}\,\frac{dy}{2\pi},\qquad n\in\mathbb Z.
$$

微分可移入积分，因为在任何紧 $x$ 区间上 $x$ 导数有连续的有界被积函数。$\partial_y$ 对应乘子 $in$，由对 $y$ 的分部积分得到。由 Parseval 和 Tonelli 得

$$
Q(u)=\sum_{n\in\mathbb Z}\bigl(\|u_n'\|_2^2+n^2\|x u_n\|_2^2\bigr),\qquad
(Pu)_n=H_n u_n,
\qquad H_n=-\frac{d^2}{dx^2}+n^2x^2. \tag{1.1}
$$

对 $v\in C_c^\infty(\mathbb R;\mathbb C)$ 令 $q_n(v)=\|v'\|_2^2+n^2\|xv\|_2^2$。展开一个平方并用 $2\operatorname{Re}(v'\overline v)=(|v|^2)'$，得到

$$
\|v'+|n|xv\|_2^2=q_n(v)+|n|\int_{\mathbb R}x(|v|^2)'\,dx
=q_n(v)-|n|\|v\|_2^2. \tag{1.2}
$$

因此 $q_n(v)\ge |n|\|v\|_2^2$。$n=0$ 时，式 (1.2) 回到 $q_0(v)=\|v'\|_2^2$。非零模态的势能会把函数压向 $x=0$，同时横向导数阻止它压缩得过窄。

**例 1.1。** 令 $m=|n|>0$，取 $v(x)=e^{-mx^2/2}$。它满足 $v'+m x v=0$，又有 $H_n v=mv$。因为 $v$ 及带任意多项式因子的各阶导数在无穷处都指数衰减，分部积分给 $q_n(v)=m\|v\|_2^2$。若只许紧支撑测试函数，取固定光滑截断 $\chi$，其在 $[-1,1]$ 为一，在 $[-2,2]$ 外为零，再令 $v_R(x)=\chi(x/R)v(x)$。随 $R\to\infty$，$v_R$、$v_R'$、$xv_R$ 分别在 $L^2$ 中趋于 $v$、$v'$、$xv$。其中导数的额外项为 $R^{-1}\chi'(x/R)v$，范数趋于零。因此紧支撑函数的商 $q_n(v_R)/\|v_R\|_2^2$ 也逼近 $m$，下界中的系数 $|n|$ 是准确的。

## 1.3 半阶为何刚好够用

对 $u\in L^2(M)$，Fubini 定理保证同样的圆周系数公式对几乎每个 $x$ 有定义。对 $s\ge0$，用乘积 Fourier 分解定义 Sobolev 范数

$$
\|u\|_{H^s(M)}^2=\sum_{n\in\mathbb Z}\int_{\mathbb R}(1+\xi^2+n^2)^s|\widehat{u_n}(\xi)|^2\,d\xi,
$$

并令 $H^s(M)$ 由该量有限的函数组成。在此记号下，常系数梯度通常提供一阶控制，当前的退化梯度留下的是半阶。

<a id="grushin-half-order-energy"></a>

**定理 1.2（尖锐半阶能量估计）。** 对任意 $u\in\mathcal D(M)$，有

$$
\sum_{n\in\mathbb Z}|n|\|u_n\|_2^2\le Q(u),\qquad
\|u\|_{H^{1/2}(M)}^2\le \|u\|_2^2+2Q(u). \tag{1.3}
$$

若 $s>1/2$，则不存在常数 $C$ 使对所有 $u\in\mathcal D(M)$ 都有 $\|u\|_{H^s}^2\le C(\|u\|_2^2+Q(u))$。即使只对支撑在任一固定带 $(-\delta,\delta)\times\mathbb T$ 内的测试函数要求该估计，其中 $\delta>0$，也不能提高这个阶数。

**证明。** 把 (1.2) 的下界代入 (1.1)，得到第一条不等式。因 $\sqrt{1+\xi^2+n^2}\le 1+\xi^2+|n|$，由实线 Plancherel 与分部积分得

$$
\|u\|_{H^{1/2}}^2\le\|u\|_2^2+\|\partial_x u\|_2^2+\sum_n|n|\|u_n\|_2^2\le\|u\|_2^2+2Q(u).
$$

为检验能否提高阶数，固定非零 $\phi\in C_c^\infty(\mathbb R)$，对正整数 $N$ 取 $u^{(N)}(x,y)=N^{1/4}\phi(\sqrt N x)e^{iNy}$。令 $z=\sqrt N x$ 换元，得到

$$
\|u^{(N)}\|_2^2=\|\phi\|_2^2,\qquad
Q(u^{(N)})=N\bigl(\|\phi'\|_2^2+\|z\phi\|_2^2\bigr).
$$

另一方面，只有 $n=N$ 的 Fourier 模态出现，所以 $\|u^{(N)}\|_{H^s}^2\ge(1+N^2)^s\|\phi\|_2^2$。当 $2s>1$，这个下界除以 $\|u^{(N)}\|_2^2+Q(u^{(N)})$ 趋于无穷。且 $u^{(N)}$ 的支撑在 $x$ 方向随 $N$ 缩向零，故同一族也排除固定带内的改进。$\square$

给圆周频率乘上 $|n|^{1/2}$ 后，所得函数的 $L^2$ 范数受 $Q(u)^{1/2}$ 控制。若进一步知道 $Pu$ 已经在 $L^2$，可以在每个模态使用整个二阶方程，取得比 (1.3) 更强的控制。这需要核对把二阶项平方时产生的混合项，正是[第二章](02_grushin_resolvent_and_energy_solution_regularity.md)的起点。

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 改取 $Y_2=x^2\partial_y$，计算 $[X,Y_2]$ 和 $[X,[X,Y_2]]$。令 $Q_2(u)=\|Xu\|_2^2+\|Y_2u\|_2^2$，用 $u^{(N)}=N^{1/6}\phi(N^{1/3}x)e^{iNy}$ 排除统一的 $\|u\|_{H^s}^2\le C(\|u\|_2^2+Q_2(u))$ 在 $s>1/3$ 时成立。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 对 $m=|n|>0$ 和 $v(x)=e^{-mx^2/2}$，求 $H_n(xv)$。由此计算 $xv$ 的能量商 $q_n(xv)/\|xv\|_2^2$，并说明分部积分在这个非紧支撑函数上为何合法。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 证明对圆周零模，不能用 $Q$ 统一控制 $\|u\|_2^2$。可取非零 $\phi\in C_c^\infty(\mathbb R)$，令 $u_R(x,y)=R^{-1/2}\phi(x/R)$，并计算 $R\to\infty$ 的范数与能量。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 若 $u\in\mathcal D(M)$ 的支撑包含在 $\{|x|\ge\delta\}$ 中，其中 $\delta>0$，证明 $\|u\|_{H^1}^2\le\|u\|_2^2+\max(1,\delta^{-2})Q(u)$。指出哪一步会在靠近 $x=0$ 时失去一致性。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 对整数 $N\ge1$，设 $u_n=0$ 当 $|n|<N$。证明 $Q(u)\ge N\|u\|_2^2$，并在此频率类内为任意 $N$ 证明常数 $N$ 的尖锐性。

</div>

[本章习题解答](SOLUTIONS.md#第一章)
