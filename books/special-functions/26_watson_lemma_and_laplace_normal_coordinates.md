# 第二十六章　指数把积分压向一点以后，哪些局部系数还留得住

当 $\lambda$ 很大时，$\exp(-\lambda\phi)$ 会让不靠近相位最小值的部分迅速变小。不过，压缩的尺度要由最小值的形状决定：若端点的相位一阶升高，要看宽度 $\lambda^{-1}$；若内部的相位在最低点只作二次升高，则要看宽度 $\lambda^{-1/2}$。本章分别用 Gamma 和 Gaussian 矩把这两种局部形状变成定量积分，尤其把尾部丢掉的理由和局部余项的大小明确分开。

## 26.1 端点的一串 Gamma 矩：Watson 引理

设 $\beta>0$，$a$ 在 $0<t\le\delta$ 上满足
$$
 a(t)=\sum_{j=0}^{N-1}a_jt^j+\rho_N(t),\qquad
 |\rho_N(t)|\le C t^N .
$$
再假定对某个 $\lambda_0\ge0$，$\int_\delta^\infty e^{-\lambda_0t}t^{\beta-1}|a(t)|\,\mathrm dt<\infty$。记
$$
 I(\lambda)=\int_0^\infty e^{-\lambda t}t^{\beta-1}a(t)\,\mathrm dt .
$$

**定理 26.1（有着可控尾部的 Watson 展开）。** 当 $\lambda\to+\infty$，
$$
 I(\lambda)=\sum_{j=0}^{N-1}a_j\Gamma(\beta+j)\lambda^{-\beta-j}
                 +O(\lambda^{-\beta-N}).
 \tag{26.1}
$$

**证明。** 在 $0<t<\delta$ 代入展开；局部余项的绝对值至多 $C\Gamma(\beta+N)\lambda^{-\beta-N}$，其中直接用[第一章](01_gamma_function_and_factorials.md)的 Gamma 积分作上界。把每个多项式项从 $\delta$ 延伸到 $\infty$，付出的尾部代价是指数阶小；原振幅的尾部也由给定的带权积分控制，因为对 $\lambda\ge2\lambda_0$、$t\ge\delta$ 有 $e^{-\lambda t}\le e^{-\lambda\delta/2}e^{-\lambda_0t}$。最后按 $s=\lambda t$ 换元，逐项积分给所列系数。$\square$

若端点相位不是 $t$ 而是光滑的 $\phi(t)$，只要 $\phi'(0)>0$ 且没有别的同等深度最低点，可以在端点附近改用 $y=\phi(t)-\phi(0)$。例如 $\phi(t)=t+c t^2$，振幅为 $t^{\beta-1}(1+b t+O(t^2))$，则 $t=y-cy^2+O(y^3)$，新的振幅密度在 $y^{\beta-1}$ 后的一阶系数是 $b-(\beta+1)c$。系数改变来自振幅与 Jacobian 两部分，不能只把相位的二次项删掉再用旧系数。

## 26.2 内部最低点的二次标准坐标

考虑 $J(\lambda)=\int_A^B e^{-\lambda\phi(t)}\psi(t)\,\mathrm dt$，$\phi,\psi$ 在闭有限区间上光滑，$\phi$ 的唯一全局最小值在 $t_0\in(A,B)$，且 $a=\phi''(t_0)>0$。记 $\psi_j=\psi^{(j)}(t_0)$、$\phi_j=\phi^{(j)}(t_0)$。在 $t_0$ 附近取带符号的坐标
$$
 y=\operatorname{sgn}(t-t_0)\sqrt{2(\phi(t)-\phi(t_0))}.
 \tag{26.2}
$$
它是正向光滑坐标：令 $u=t-t_0$，根号中的量为 $u^2$ 乘一个近处正的光滑函数，其在零点的值为 $a$。在该坐标里，指数恰好是 $e^{-\lambda\phi(t_0)}e^{-\lambda y^2/2}$，没有需要在不定长区间里展开的小指数项。

**定理 26.2（内部峰的首个修正）。** 在上述假设下，
$$
 \begin{aligned}
 J(\lambda)
 &=e^{-\lambda\phi(t_0)}\sqrt{\frac{2\pi}{\lambda a}}
      \left[\psi_0+\frac{C_1}{\lambda}+O(\lambda^{-2})\right],\\
 C_1&=\frac{\psi_2}{2a}
      -\frac{\phi_3\psi_1}{2a^2}
      +\left(\frac{5\phi_3^2}{24a^3}-\frac{\phi_4}{8a^2}\right)\psi_0 .
 \end{aligned}
 \tag{26.3}
$$

**证明。** 截取一个固定的对称 $y$ 邻域，其他点有严格相位间隙，给指数小误差。由 (26.2) 的反函数逐次比较系数，
$$
 u=A_1y+A_2y^2+A_3y^3+O(y^4),\quad
 A_1=a^{-1/2},\quad A_2=-\frac{\phi_3}{6a^2},\quad
 A_3=\frac{5\phi_3^2}{72a^{7/2}}-\frac{\phi_4}{24a^{5/2}}.
$$
将 $\psi(t(y))t'(y)$ 展开到三次。偶常数项为 $\psi_0 A_1$，偶二次项系数为 $3\psi_0A_3+3\psi_1A_1A_2+(\psi_2/2)A_1^3$；一次和三次项在对称区间积分为零。将两个偶项的 Gaussian 积分延到实线，零次矩为 $\sqrt{2\pi}\lambda^{-1/2}$、二次矩是它除以 $\lambda$。局部四次余项积分为 $O(\lambda^{-5/2})$（暂不计公共指数），所以整理得 (26.3)。$\square$

若存在有限个同深度的非退化最低点、其外仍有相位间隙，可分别截取邻域后把各点展开相加。振幅有正有负时，领先系数也可能相消；不能简单取其中一个峰算完。实变量端点及内部渐近展开的更多形式可见 [NIST DLMF §2.3](https://dlmf.nist.gov/2.3)。[下一章](27_endpoint_peak_coalescence_and_error_function_transition.md)关注最低点和端点相距只有一个 Gaussian 宽度时这两套规则如何交接。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　代数端点权与有限截断。** 对 $\beta>0$，求 $\int_0^1e^{-\lambda t}t^{\beta-1}(1+bt)\,\mathrm dt$ 的两项式，并说明截在一而不积分到无穷的误差是怎样控制的。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　先改相位坐标再算系数。** 对 $c\ge0$，求 $\int_0^1e^{-\lambda(t+ct^2)}t^{\beta-1}(1+bt)\,\mathrm dt$ 的前两项，并把 $c=0$ 的结果与上一题比较。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　展开式能否直接求参数导数。** 在定理 26.1 的假设下证明每个固定非负整数 $m$ 的 $\partial_\lambda^m I$ 也有 Watson 展开，具体写出其系数。为什么这不是只凭 $O$ 记号对 (26.1) 求导？

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　平得没有 Taylor 系数，也不意味着积分为零。** 将 $a(t)$ 取为在零附近的 $e^{-1/t}$、在远处光滑非负紧支截断。证明 $I(\lambda)>0$，但对每个 $M>0$ 都有 $I(\lambda)=O(\lambda^{-M})$。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　两个同深峰各算一次。** 对 $\phi(t)=(t^2-1)^2$、区间 $[-2,2]$，求振幅一时积分的领先项及首个相对修正。若振幅换成 $t$，发生什么？

</div>
