# 第三十二章　实处 Whittaker 函数怎样给出 Gamma 因子

第十四章把模形式沿虚轴做 Mellin 变换，已经出现了 Gamma 函数。这一章不再直接拿全局模形式来积分，而是先在一个实离散级数里找出带指定加法角色的局部函数。最低旋转权给出一条确切的指数曲线；更高的旋转权会在曲线上添多项式。这样便能从局部表示读出同一个 Gamma 因子，并区分哪一部分依赖于所选向量。

## 32.1　点值可以读角色，但需先指定定义域

沿用[第三十一章](31_fourier_laplace_and_positive_frequency_discrete_series.md)的全纯作用和半轴坐标 $F_f$。取 $\mathcal S_\ell$ 为所有 $(z+\zeta)^{-m}$ 的有限线性组合，其中 $\Im\zeta>0$，整数 $m\ge\ell$。它含从圆盘各个单项式搬过来的函数，故在 $\mathcal B_\ell$ 稠密。每项的半轴系数有光滑代表：上一章相同的 Gamma 积分把 $e^{-2\pi\xi}$ 换成 $e^{2\pi i\xi\zeta}$，而后者因 $\Im\zeta>0$ 衰减。光滑代表若几乎处处相等，就处处相等。

**引理 32.1（定义域与 Whittaker 泛函）。** $\mathcal S_\ell$ 对 $\pi_\ell(g)$ 稳定。在其上可定义 $\mathcal L(f)=F_f(1)$，并有
$$
 \mathcal L(\pi_\ell(n(b))f)=e^{-2\pi i b}\mathcal L(f).
\tag{32.1}
$$

**证明。** 写 $g^{-1}=\left(\begin{smallmatrix}\alpha&\beta\\\gamma&\delta\end{smallmatrix}\right)$。式（31.2）把 $(z+\zeta)^{-m}$ 变为
$$
 (\gamma z+\delta)^{m-\ell}(\alpha+\gamma\zeta)^{-m}(z+\zeta')^{-m},
 \qquad
 \zeta'=\frac{\beta+\delta\zeta}{\alpha+\gamma\zeta}.
$$
分母不为零，并且 $\Im\zeta'=\Im\zeta/|\alpha+\gamma\zeta|^2>0$。把分子的多项式改从 $z+\zeta'$ 展开，最高次数 $m-\ell$，所以表达式是 $(z+\zeta')^{-r}$ 的线性组合，$\ell\le r\le m$。故所选空间稳定。频率点值有意义，由式（31.5）直接给出式（32.1）。这里并未将点值定义在整个 $L^2$ 等价类空间上。

所以对 $f\in\mathcal S_\ell$，函数 $W_f(g)=\mathcal L(\pi_\ell(g)f)$ 满足 $W_f(n(b)g)=e^{-2\pi i b}W_f(g)$，并且 $W_f(g_t)=F_f(t)$。若 $f$ 有旋转权 $m$，则 $W_f(gk_\theta)=e^{im\theta}W_f(g)$。两个变换律使用不同侧；这是一个具体的 Whittaker 实现，不需要先假设一般的唯一性。

## 32.2　最低权曲线的 Mellin 积分

选择特定标量的最低权向量
$$
 f_0(z)=\Gamma(\ell)(-2\pi i)^{-\ell}(z+i)^{-\ell}.
$$
由上一章的 Gamma 积分，$F_{f_0}(t)=t^{\ell/2}e^{-2\pi t}$。这里归一的是幂次前的系数为 $1$，不是令 $W_{f_0}(1)=1$。

**定理 32.2（局部 Gamma 积分）。** 将 $\ell$ 固定，令 $S=s+(\ell-1)/2$，用 $dt/t$ 为正半轴乘法测度，则
$$
 Z_\infty(s,f_0):=\int_0^\infty W_{f_0}(g_t)t^{s-1/2}\frac{dt}{t}
 = (2\pi)^{-S}\Gamma(S)
 \qquad(\Re S>0).
\tag{32.2}
$$

**证明。** $W_{f_0}(g_t)=t^{\ell/2}e^{-2\pi t}$，故被积函数在 $dt$ 测度下就是 $t^{S-1}e^{-2\pi t}$。在原点绝对收敛等价于 $\Re S>0$；在无穷处指数衰减压过任何固定幂。代换 $v=2\pi t$ 即得式（32.2）。

这与[第十四章](14_eigenforms_and_l_series.md)中的 $(2\pi)^{-S}\Gamma(S)$ 一致，那里用的是经典参数 $S$，而这里写了表示论里常见的中心位移 $s+(\ell-1)/2$。若另定义 $\Gamma_{\mathbb C}(S)=2(2\pi)^{-S}\Gamma(S)$，这里的正半轴积分是 $\Gamma_{\mathbb C}(S)/2$；倍数来自测度与归一约定，并不是第二个 Gamma 因子。证明只覆盖这个实离散级数的指定向量与正半轴积分，没有推出一般局部因子或全局函数方程。左幺幂变换与 Fourier 展开的关系可对照 [Didier Lesesvre 的 Whittaker 模型讲义](https://lesesvre.perso.math.cnrs.fr/lecture8.pdf)。

## 32.3　高一个旋转权以后，多的是哪一个多项式

令 $f_j=f_0\,c(z)^j$，它来自圆盘中的 $j$ 次单项式，旋转权为 $\ell+2j$。对复数 $q$ 与整数 $h\ge0$，用 $(q)_h=q(q+1)\cdots(q+h-1)$ 表示上升乘积，空积为 $1$。

**定理 32.3（高权多项式及其反演）。** 在 $\Re S>0$，
$$
 Z_\infty(s,f_j)=(2\pi)^{-S}\Gamma(S)P_j(S),
 \qquad
 P_j(S)=\sum_{h=0}^j \binom{j}{h}\frac{(-2)^h(S)_h}{(\ell)_h}.
\tag{32.3}
$$
且 $P_j(\ell-S)=(-1)^j P_j(S)$。

**证明。** 展开 $c(z)^j=(1-2i/(z+i))^j$。第 $h$ 项增加 $h$ 次极点阶数；用第三十一章的相同公式变换，新增系数为
$(-2i)^h(-2\pi i)^h\Gamma(\ell)/\Gamma(\ell+h)=(-4\pi)^h/(\ell)_h$，并新增 $t^h$。所以正半轴上的函数是
$$
 F_{f_j}(t)=t^{\ell/2}e^{-2\pi t}
    \sum_{h=0}^j\binom{j}{h}\frac{(-4\pi t)^h}{(\ell)_h}.
$$
逐项使用 Gamma 积分，原来的因子乘上 $\Gamma(S+h)/\Gamma(S)\,(2\pi)^{-h}$，得到式（32.3）。

先取实数 $0<S<\ell$，Beta 积分给另一写法：
$$
 P_j(S)=\frac{\Gamma(\ell)}{\Gamma(S)\Gamma(\ell-S)}
 \int_0^1 (1-2v)^j v^{S-1}(1-v)^{\ell-S-1}\,dv .
$$
确实，把 $(1-2v)^j$ 展开，$v^h$ 的积分与 $h=0$ 时之比即 $(S)_h/(\ell)_h$。Beta 积分本身可由两个 Gamma 积分作 $r=x+y,v=x/(x+y)$ 的代换得到，Jacobian 为 $r$，在这一实参数范围内绝对收敛。令 $v$ 换成 $1-v$，积分中的幂次交换并多出 $(-1)^j$；前面 Gamma 归一不变。由于双方是关于 $S$ 的多项式，恒等式在所有复数上成立。

例如 $P_1(S)=1-2S/\ell$，所以高一级向量的 Mellin 积分在中心 $S=\ell/2$ 为零。这不是 Gamma 因子的零点，也不是说最低权曲线的中心积分消失；零点来自给定向量添上的多项式。

## 习题

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 取 $\ell=4,s=1/2$，计算式（32.2）。若改为 $W_{f_0}(1)=1$ 的归一，积分应乘多少？

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 将 $\mathcal L$ 改为在 $\eta>0$ 处取值。求新的加法角色与 $W_{f_0}(g_t)$，并比较两个 Gamma 积分；取 $\eta=2,s=3/2$ 给出明确比值。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 逐项算出 $P_1(S),P_2(S)$，并在中心 $S=\ell/2$ 取值。指出哪个零点是由反演的奇偶性强制的。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 对任意固定 $j$，说明为什么 $Z_\infty(s,f_j)$ 在原点一端的绝对收敛范围仍恰为 $\Re S>0$；若只延拓到 $S=0$ 的邻域，计算留数，不需要使用 Gamma 函数的整个延拓理论。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 考察共轭的离散级数与共轭向量。说明加法角色和旋转权为什么都变号，以及在正 $t$ 上的最低绝对权 Gamma 积分为什么仍相同。不要把复变量 $s$ 自动取共轭。

</div>

[核对本章题解](SOLUTIONS.md#第三十二章)
