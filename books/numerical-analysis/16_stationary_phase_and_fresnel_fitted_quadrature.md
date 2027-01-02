# 第十六章　驻相主项与 Fresnel 拟合求积

在相位的一阶导数消失处，局部振荡速率下降，积分可能出现显著不同的渐近尺度。直接使用非驻点相位的估计不能保证覆盖此处的主贡献；除以相位导数的代换在其零点处也失效。本章先求二次相位积分的渐近主项，再将单个非退化驻点化为二次标准形，并在此坐标中构造保留 Fresnel 权重的求积公式。

## 16.1　二次相位的 Fresnel 积分

取 $A,B>0$、$\omega>0$，并令 $\kappa\in\{-1,1\}$。写
$$
F_{\kappa,\omega}(A,B)=\int_{-A}^B e^{i\kappa\omega u^2/2}\,du.
$$
若考虑全实线上的积分，必须把它理解为两侧分别收敛的反常积分，而不是绝对可积的普通积分。

**命题 16.1（截断 Fresnel 矩）。** 有
$$
\left|F_{\kappa,\omega}(A,B)-
e^{i\kappa\pi/4}\sqrt{2\pi/\omega}\right|
\le \frac{2}{\omega}\left(\frac1A+\frac1B\right).
$$

**证明。** 先引入衰减因子 $e^{-\eta u^2}$，$\eta>0$。在半无限区间 $[L,\infty)$ 上对 $e^{-(\eta-i\kappa\omega/2)u^2}$ 分部积分，用它的导数等于 $-(2\eta-i\kappa\omega)u$ 乘原函数，得到尾积分绝对值不超过
$$
\frac{1}{\omega L}+\frac1\omega\int_L^\infty \frac{du}{u^2}
=\frac{2}{\omega L}.
$$
同一估计在 $\eta=0$ 时仍成立：先在有限区间积分，右端边界项随端点趋无穷而消失，剩下的 $u^{-2}$ 积分绝对收敛。因此振荡尾部收敛，且得到关于 $\eta$ 一致的界。整条直线上的带衰减积分为 $\sqrt\pi\,(\eta-i\kappa\omega/2)^{-1/2}$，平方根选从右半平面延拓的分支。该等式从实的高斯积分推广得到：两边在参数实部为正的半平面解析，且对正实参数相等。于是先在有限区间令衰减参数趋于零，再利用统一尾界交换该极限与无穷区间积分。令 $\eta\downarrow0$，所得值为 $e^{i\kappa\pi/4}\sqrt{2\pi/\omega}$。减去从 $A,B$ 开始的两条尾部即得所求。

**定理 16.2（二次驻点的主项及余项）。** 设 $\psi\in C^2([-A,B])$，令
$$
J_\omega=\int_{-A}^B\psi(u)e^{i\kappa\omega u^2/2}\,du .
$$
则 $J_\omega=e^{i\kappa\pi/4}\sqrt{2\pi/\omega}\,\psi(0)+R_\omega$，且
$$
|R_\omega|\le
\frac{2|\psi(0)|(A^{-1}+B^{-1})+2\|\psi'\|_\infty+(A+B)\|\psi''\|_\infty/2}{\omega}.
$$

**证明。** 写 $\psi(u)=\psi(0)+u\,g(u)$，其中 $g(u)=\int_0^1\psi'(vu)\,dv$，在零点也适用。于是 $\|g\|_\infty\le\|\psi'\|_\infty$、$\|g'\|_\infty\le\|\psi''\|_\infty/2$。常数部分用命题 16.1。对余下部分，利用 $(e^{i\kappa\omega u^2/2})'=i\kappa\omega u e^{i\kappa\omega u^2/2}$，将因子 $u$ 与相位指数合并为导数：
$$
\int_{-A}^B u g(u)e^{i\kappa\omega u^2/2}\,du
=\frac{[g(u)e^{i\kappa\omega u^2/2}]_{-A}^B
-\int_{-A}^B g'(u)e^{i\kappa\omega u^2/2}\,du}{i\kappa\omega}.
$$
取绝对值即得余下两项的上界。这里没有直接除以 $u$，因为先减掉了中心值，所以 $g$ 在整个区间都可微。

与非驻点相位的 $O(\omega^{-1})$ 尺度不同，令 $v=\sqrt\omega\,u$ 将二次相位归一化，并引入积分测度的比例因子 $\omega^{-1/2}$。因此当 $\psi(0)\ne0$ 时，驻点带来一个 $\omega^{-1/2}$ 级的主项；若中心振幅为零，则该主项消失。

## 16.2　单个非退化驻点的相位变换

**定理 16.3（一般单驻点的主项）。** 设 $x_-<x_+$，实相位 $\phi\in C^5([x_-,x_+])$ 只有一个驻点 $x_*$，它在区间内部且 $\phi''(x_*)\ne0$；区间端点也不是驻点。若 $f\in C^2([x_-,x_+])$，则当 $\omega\to+\infty$，
$$
\int_{x_-}^{x_+} f(x)e^{i\omega\phi(x)}\,dx
=e^{i\omega\phi(x_*)+i\kappa\pi/4}
  f(x_*)\sqrt{\frac{2\pi}{\omega|\phi''(x_*)|}}
 +O(\omega^{-1}),\qquad
\kappa=\operatorname{sgn}\phi''(x_*).
$$

**证明。** 在 $x_*$ 两侧，$\phi'$ 的符号分别是 $-\kappa,\kappa$，因为在驻点邻域内符号由二阶导数确定，且两侧没有其他零点。令
$$
u(x)=(x-x_*)\sqrt{\chi(x)},\qquad
\chi(x)=2\kappa\int_0^1(1-r)\phi''(x_*+r(x-x_*))\,dr.
$$
Taylor 的积分余项给 $\phi(x)-\phi(x_*)=\kappa u(x)^2/2$。对 $x\ne x_*$，$\kappa(\phi(x)-\phi(x_*))>0$，故 $\chi(x)>0$；在 $x_*$，$\chi(x_*)=|\phi''(x_*)|>0$。$\phi$ 的正则性给 $u\in C^3$。在驻点处 $u'=\sqrt{|\phi''(x_*)|}>0$；其余位置用 $\kappa u u'=\phi'(x)$ 得 $u'>0$。所以它有 $C^3$ 的反函数 $x=x(u)$，新区间为 $[-A,B]$，其中 $A=-u(x_-)>0$、$B=u(x_+)>0$。

变量代换后把 $e^{i\omega\phi(x_*)}$ 提出来，剩下定理 16.2 的积分，振幅是 $\psi(u)=f(x(u))x'(u)\in C^2$。在零点 $\psi(0)=f(x_*)/\sqrt{|\phi''(x_*)|}$。代入定理 16.2，便得到主项与余项。

这里没有在 $\phi'(x_*)=0$ 处做除法。更高阶的驻点、恰落在边界的驻点，或多个驻点靠得很近时，需要另行论证，不能沿用这里的常数和参数一致性。

## 16.3　Fresnel 权重与拟合误差

在二次变量中，可用仿射函数 $\psi(0)+\psi'(0)u$ 代替振幅。其积分由两种权重组成：
$$
Q_\omega^{\mathrm{F}}=
\psi(0)F_{\kappa,\omega}(A,B)
+\psi'(0)\,
\frac{e^{i\kappa\omega B^2/2}-e^{i\kappa\omega A^2/2}}{i\kappa\omega}.
$$
若从一般相位变换而来，还要乘回 $e^{i\omega\phi(x_*)}$。第一个权重是有限区间上的 Fresnel 矩，可以用 $v=\sqrt\omega\,u$ 换成固定相位的特殊函数值；用整线主项代替它则会额外引入命题 16.1 的尾部误差。保留这个区别与 [Iserles 和 Nørsett 对带驻点 Filon 方法的研究](https://www.damtp.cam.ac.uk/user/na/NA_papers/NA2004_03.pdf) 的方向一致；这里推导的是单个二次驻点的简单拟合。

**命题 16.4（驻点拟合的显式误差）。** 在定理 16.2 的振幅与区间条件下，取 $M=\|\psi''\|_\infty$，则
$$
|J_\omega-Q_\omega^{\mathrm{F}}|
\le M\min\left\{\frac{A^3+B^3}{6},\frac{A+B}{\omega}\right\}.
$$

**证明。** Taylor 余项可直接界为 $Mu^2/2$，取绝对值积分得到第一条。也可写余项为 $u\,q(u)$，其中
$$
q(u)=\int_0^1(\psi'(vu)-\psi'(0))\,dv,\qquad
|q(u)|\le M|u|/2,\quad |q'(u)|\le M/2 .
$$
与定理 16.2 一样，将 $u$ 吸收到相位指数的导数里，分部积分后的两端合计至多 $M(A+B)/2$，剩下的积分绝对值也至多同样的量，最后除以 $\omega$。给出的界只量化拟合振幅的误差；若使用特殊函数的近似值计算权重，还须单独计入相应误差。

## 16.4　习题

[查看本章习题解答](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**习题 16.1（截断 Fresnel 积分及尾界）。** 对 $\int_{-1}^2 e^{i\omega u^2/2}\,du$，写出整线主项并用命题 16.1 给出明确的尾部误差界。若相位的符号反过来，主项和界怎样变？

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2（非退化极大驻点的主项）。** 取 $[x_-,x_+]=[0,4]$、$\phi(x)=3-2(x-1)^2$、$f(x)=1+x$。求驻点、相位弯曲方向和定理 16.3 的主项。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3（仿射振幅与对称性）。** 取 $\psi(u)=3+2u$，区间 $[-1,2]$、$\kappa=1$。用 $F_{1,\omega}(1,2)$ 写出实际积分；若把区间换成 $[-2,2]$，线性振幅项为何不再贡献？

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4（中心振幅消失的余项）。** 取 $\psi(u)=u^2$、区间 $[-1,1]$、$\kappa=1$。求拟合规则的值及其误差上界。直接分部积分，求实际积分的首个非零渐近项。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5（四次退化相位的主项）。** 对退化相位 $\phi(x)=x^4$，计算
$$
\int_{-1}^1 e^{i\omega x^4}\,dx
$$
在 $\omega\to+\infty$ 时的主项，并解释为什么不能套用二次驻点的 $\omega^{-1/2}$。提示：先令 $v=\omega x^4$，再用带正实衰减的 Gamma 积分求极限。

</div>
