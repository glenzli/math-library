# 第十五章　共振处是没有解，还是解不再唯一

上章的误差证书在逆算子变大时变得较难满足。对连续核，这种放大也许几乎全来自一个方向，而不是所有形状都同样危险。本章用左右两个本征方向把简单共振从其余方程里剥开，并确切指出共振点能接收哪些右端。最后用一个仍是连续核的二维 Jordan 例子说明：只有一条本征向量，并不能排除二阶极点。

## 15.1 分开共振方向与正常方向

令 $X=C([a,b];\mathbb C)$，$K:X\to X$ 为有界积分算子。设 $\sigma\ne0$，有 $u\in X$ 与有界线性泛函 $\ell$ 满足
$$
Ku=\sigma u,\qquad \ell\circ K=\sigma\ell,\qquad \ell(u)=1 .
$$
令 $P f=u\ell(f)$、$Y=\ker\ell$。于是 $P$ 是投影，$X=\operatorname{span}\{u\}\oplus Y$，且 $KP=PK$，所以 $Y$ 不会在 $K$ 的作用下混入共振方向。记 $K_Y$ 为在 $Y$ 上的限制，令 $\lambda_0=1/\sigma$。本节另假设 $I_Y-\lambda_0 K_Y$ 可逆；单有一个右本征向量，不足以得到这一假设。

**简单极点与相容性。** 当 $\lambda$ 充分靠近 $\lambda_0$ 且不等于它，
$$
(I-\lambda K)^{-1}
 =\frac{P}{1-\lambda\sigma}+(I_Y-\lambda K_Y)^{-1}(I-P).
\tag{15.1}
$$
第二项有界并解析延拓过 $\lambda_0$。在 $\lambda=\lambda_0$ 时，$(I-\lambda_0 K)f=g$ 有解当且仅当 $\ell(g)=0$；一旦有解，所有解只差一个 $u$ 的倍数。

**证明。** 分解输入 $f=Pf+(I-P)f$，第一块的方程就是乘 $1-\lambda\sigma$，第二块是 $I_Y-\lambda K_Y$。令 $S_0=(I_Y-\lambda_0K_Y)^{-1}$。第二块可写为 $(I_Y-\lambda_0 K_Y)[I_Y-(\lambda-\lambda_0)S_0K_Y]$；小邻域内逆由范数收敛的幂级数给出，故第二项在中心也有界且解析。分别解两块得 (15.1)。在中心，第一块左边恒零，恰要求 $Pg=0$；第二块始终给唯一正常方向的解。第一块的未知系数任意，得所述解集。

式中 Laurent 极点的系数为 $-P/\sigma$。若固定 $g$ 的 $\ell(g)\ne0$，解的共振分量恰是 $u\ell(g)/(1-\lambda\sigma)$，所以其范数会按 $|\lambda-\lambda_0|^{-1}$ 发散。若 $\ell(g)=0$，从非共振参数一侧求得的解却有有限极限，是共振解集中唯一落在 $Y$ 的那个。这两种情形使用同一个逆算子，差别只在右端。

## 15.2 一条本征方向也可能带来二阶极点

假设今有有界分解 $X=E\oplus Y$，两块都对 $K$ 不变，且 $E$ 是由 $u,v$ 张成的二维空间。令
$$
Ku=\sigma u,\qquad Kv=\sigma v+u .
$$
仍假设 $I_Y-\lambda_0K_Y$ 在 $\lambda_0=1/\sigma$ 可逆。记 $N:E\to E$ 满足 $Nu=0$、$Nv=u$。则 $K|_E=\sigma I_E+N$、$N^2=0$。

**Jordan 极点。** 在二维块，参数逆为
$$
(I_E-\lambda K|_E)^{-1}
 =\frac{I_E}{1-\lambda\sigma}
  +\frac{\lambda N}{(1-\lambda\sigma)^2},
\tag{15.2}
$$
而在 $\lambda=\lambda_0$ 时，右端的 $E$ 分量必须位于 $\operatorname{span}\{u\}$，这也是整个方程可解的充分条件。

**证明。** 把右边乘以 $(1-\lambda\sigma)I_E-\lambda N$。含一次 $N$ 的交叉项抵消，剩余的二次项因 $N^2=0$ 消失，故积是 $I_E$。共振点的二维块左算子就是 $-\lambda_0 N$，其值域只能是 $\operatorname{span}\{u\}$、核也是 $\operatorname{span}\{u\}$。余块仍可逆，所以恰得到所述相容条件。对右端 $g_E=au+bv$，公式中的二阶项是 $\lambda b u/(1-\lambda\sigma)^2$，只要 $b\ne0$ 就不会被其他仅一阶或有界的项抵消。

这一例子可以来自真正的积分核。取 $[0,1]$ 上的实函数 $u=1$、$v=\sqrt3(2x-1)$，它们在 $L^2$ 内正交归一。在连续函数空间取
$$
(Kf)(x)=\sigma u(x)\int_0^1u(y)f(y)\,dy+
      [\sigma v(x)+u(x)]\int_0^1v(y)f(y)\,dy .
$$
两个积分读数都为零的闭子空间是 $Y$，其上 $K=0$；在二维块上正是上述 Jordan 式。核是连续的，且不对称的交叉项 $u(x)v(y)$ 恰好把 $v$ 的影响送入了 $u$。

## 习题

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 在 $[0,1]$ 令 $Kf=\int_0^1 f$，输出看成常函数。比较右端 $1+x$ 与 $x-1/2$ 在 $\lambda=1$ 的可解性，并求第二个右端的全部解。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 在简单极点的设置里取 $\sigma=2$、$g(\lambda)=(1-2\lambda)u+h$，其中 $\ell(h)=0$。求非共振解在 $\lambda\to1/2$ 时的极限，并说明这个极限作为共振解是否唯一。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 在本章末的连续 Jordan 核例子中取 $\sigma=1$。若右端是 $g=au+bv+h$、$h\in Y$，按 $a,b$ 的情形分别判断极点阶数。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 在练习 15.3 的 $\lambda=1$ 处，分别以 $u$、$v$、$u+h$（$h\in Y$）为右端，验算相容性与可解时的全部解。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 取 $K=\sigma P$，扰动成 $K_\varepsilon=(\sigma+\varepsilon)P$，仍以 $g=u$ 为右端。求两解之差，并说明当 $|\lambda\varepsilon|\le|1-\lambda\sigma|/2$ 时，它对离共振距离的依赖。

</div>

[本章习题解答](SOLUTIONS.md#第十五章)
