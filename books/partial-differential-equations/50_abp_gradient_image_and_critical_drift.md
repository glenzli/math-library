# 第五十章　最大值不靠系数连续：由支撑斜率数出内峰

最大值原理告诉我们，没有外力时，一个合适的椭圆方程不会在内部凭空长出高峰。现在把问题倒过来：如果内部比边界高出一截，而且外力并不处处小，那么至少得有多少外力？可以把平面从上往下压，并给它不同的斜率；凡是斜率不太大的平面，都绕不过这个内峰。斜率所扫出的体积，由接触点的 Hessian 行列式计量，最终把峰高与方程的积分尺度连起来。

## 50.1 先从高度找到一整球接触斜率

设 $\Omega\subset\mathbb R^n$ 是非空有界开集，$D=\operatorname{diam}\Omega$，$\omega_n=|B_1(0)|$。令 $u\in C^2(\Omega)\cap C(\overline\Omega)$，定义上接触集
$$
 E=\{x\in\Omega:\ u(y)\le u(x)+\nabla u(x)\cdot(y-x)
                  \text{ 对每个 }y\in\overline\Omega\}.
 \tag{50.1}
$$
接触集上的切平面托住整个图形，不只是托住一个小邻域。记 $m=\max_{\overline\Omega}u-\max_{\partial\Omega}u$。

**引理 50.1（接触斜率与面积）。** 若 $m>0$，则 $B_{m/D}(0)\subset\nabla u(E)$，且 $D^2u(x)\preceq0$ 对 $x\in E$ 成立。特别地，对非负 Borel 权重 $W$ 有
$$
 \int_{B_{m/D}(0)} W(p)\,dp
     \le \int_E W(\nabla u(x))\det(-D^2u(x))\,dx.
 \tag{50.2}
$$

**证明。** 取最高点 $x_0\in\Omega$。对 $|p|<m/D$，函数 $u(y)-p\cdot(y-x_0)$ 在边界上严格低于它在 $x_0$ 处的值；它在闭包上取到最大值，故某个最大点 $x$ 落在内部，并给出 $\nabla u(x)=p$ 及 (50.1)。二阶极值条件给 $D^2u(x)\preceq0$。应用梯度映射的面积公式：右边是其像上按原像个数计重的积分，梯度覆盖的每个斜率至少计一次。严谨地说，$E$ 在 $\Omega$ 相对闭，而梯度局部 Lipschitz；可按内部紧集排成可数的局部 Lipschitz 片分块使用面积公式，得到 (50.2)。$\square$

## 50.2 二阶系数进的是行列式，而不是导数

记 $Lu=\operatorname{tr}(A(x)D^2u)$，其中 $A$ 可测、几乎处处正定对称；记 $g^-=\max(-g,0)$。下面只讨论 $u$ 为前述经典正则性、方程不等式几乎处处成立的情形。

**定理 50.2（Aleksandrov–Bakelman–Pucci 估计）。** 有
$$
 m\le
 \frac{D}{n\omega_n^{1/n}}
 \left(\int_E\frac{[(Lu)^-]^n}{\det A}\,dx\right)^{1/n}.
 \tag{50.3}
$$
若 $A\ \succeq\lambda I$ 几乎处处，可把右边再上界为
$D\|(Lu)^-\|_{L^n(E)}/(n\omega_n^{1/n}\lambda)$。

**证明。** $m\le0$ 时无需证明。否则在接触集上令 $H=-D^2u\succeq0$，则
$$
 \det A\,\det H=\det(A^{1/2}HA^{1/2})
 \le \left(\frac{\operatorname{tr}(AH)}{n}\right)^n
 =\left(\frac{(Lu)^-}{n}\right)^n.
$$
中间是半正定矩阵特征值的算术—几何平均不等式，包含零特征值的情况。将其代入 (50.2) 并取 $W=1$，左边为 $\omega_n(m/D)^n$。若 $A\succeq\lambda I$，则 $\det A\ge\lambda^n$，给出第二式。整个证明未对 $A$ 求导。$\square$

这不仅推出 $Lu\ge0$ 时的最大值原理，也说明外力的负部只需要在上接触点处控制。如果把 $L$ 改成相反号，就要把受控制的正负部一起反过来。可参看 [Pucci 的原始积分估计](https://www.bdim.eu/item?id=BUMI_1966_3_21_3_228_0)。

## 50.3 漂移的临界范数如何进入最大值原理

带漂移时，设 $L_bu=\operatorname{tr}(AD^2u)+b\cdot\nabla u$，且 $A\succeq\lambda I$。在接触点，漂移会多出 $|b||p|$。如果一律用最大的斜率代替它，估计往往只能在漂移很小时吸收。改用随着斜率增大而衰减的权重，就不需要小性条件。

**定理 50.3（临界 $L^n$ 漂移，无小性条件）。** 设 $b\in L^n(\Omega;\mathbb R^n)$，$L_bu\ge f$ 几乎处处，$f^-\in L^n(\Omega)$。置 $C_n=2^{n-1}/(n^n\omega_n)$，则
$$
 m\le \frac{D}{\lambda}\|f^-\|_{L^n(E)}
 \left[\exp\!\left(C_n[1+(\|b\|_{L^n(E)}/\lambda)^n]\right)-1\right]^{1/n}.
 \tag{50.4}
$$

**证明。** 只需管 $m>0$。在接触集上，
$\operatorname{tr}(A(-D^2u))\le f^-+|b|\,|\nabla u|$。以
$W(p)=1/(s^n+|p|^n)$ 代入 (50.2)，利用上一节的矩阵不等式和 $(r+t)^n\le2^{n-1}(r^n+t^n)$，可得
$$
 \omega_n\log\!\left(1+\left(\frac{m}{Ds}\right)^n\right)
 \le \frac{2^{n-1}}{(n\lambda)^n}
       \left[\frac{\|f^-\|_{L^n(E)}^n}{s^n}+\|b\|_{L^n(E)}^n\right].
$$
左边由极坐标直接积分；右边分别用 $s^n+|p|^n\ge s^n$ 及 $s^n+|p|^n\ge|p|^n$。若 $\|f^-\|_{L^n(E)}>0$，取 $s=\|f^-\|_{L^n(E)}/\lambda$，指数化并开方即可。若这个范数为零而 $m>0$，令 $s\downarrow0$，左边发散、右边不变，矛盾。$\square$

临界指的是尺度：若把一个半径 $r$ 的块缩到单位尺度，方程中的漂移变为 $r b$，但 $L^n$ 范数恰好不变。这里没有把该点解释成外力或系数具有连续性；证明读的是支撑斜率的分布。

## 习题

<div data-mb-exercise="ch50-ex01">

**50.1** 对 $u(x)=1-|x|^2/R^2$、$\Omega=B_R(0)$、$A=I$，求接触集、梯度像和 $m$。算出 (50.3) 给出的上界，指出损失是在何处引入的。

</div>

<div data-mb-exercise="ch50-ex02">

**50.2** 证明若 $Lu\ge Lv$ 几乎处处且 $u\le v$ 在边界成立，则 $u\le v$ 在内部成立。若只知道 $(Lu-Lv)^-\in L^n(\Omega)$，用 (50.3) 写出误差上界。

</div>

<div data-mb-exercise="ch50-ex03">

**50.3** 对常系数正定对称矩阵 $A$，令 $y=A^{-1/2}x$，把 (50.3) 应用于变换后的 Laplace 方程。求得到的上界，明确区域的变换直径和体积 Jacobian 应各以什么幂出现。

</div>

<div data-mb-exercise="ch50-ex04">

**50.4** 取 $n=1$、$\Omega=(0,1)$、$A=1$、$b=M>0$ 常数，解 $u''+Mu'=-1$ 且两端为零的方程。判断解的符号，并说明定理 50.3 为什么不需要 $M$ 足够小。

</div>

<div data-mb-exercise="ch50-ex05">

**50.5** 在 $x=x_0+ry$、$\widetilde u(y)=u(x_0+ry)$ 下写出变换后的 $A,b,f$。验证漂移的 $L^n$ 范数不变，而右端负部的范数乘以 $r$，从而 (50.4) 的量纲相容。

</div>

[本章习题解答](SOLUTIONS.md#第五十章)
