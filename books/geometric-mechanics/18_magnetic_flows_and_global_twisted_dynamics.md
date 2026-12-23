# 第十八章　不改变速率的力，怎样只让轨迹转向

普通势能能把运动的速率改快或改慢，除此之外也可能有一类力始终垂直于速度。它不直接做功，却能把原本的直线轨迹弯成圆，并且让反向走过同一条路不再满足原方程。本章从一个线性于速度的作用量项推导这种转向，比较机械动量与共轭动量，再用匀强模型和少一个变量的化简检查符号。最后看见，即使不能选一个全局势一形式，轨迹方程本身仍可全局定义。

## 18.1　速度项的导数是二形式，而不是新的势能

设 $(Q,g)$ 为黎曼流形，$V$ 是光滑势函数，$A$ 是一张开集上的一形式。考虑
$$
L_A(q,v)=\frac12|v|_g^2+A_q(v)-V(q),\qquad \sigma=dA.
$$
本文用二形式 $\sigma$ 定义反对称线性映射 $Y_\sigma$，约定
$$
g(Y_\sigma(v),w)=\sigma(w,v)
\quad\text{对每个 }w .
\tag{18.1}
$$
右边必须先放试验向量 $w$；如果反过来定义 $Y_\sigma$，随后出现的磁项符号也必须反过来。

**命题 18.1（磁方程与能量）。** 固定端点的 $L_A$ 作用量临界曲线满足
$$
\nabla^g_v v=Y_\sigma(v)-\operatorname{grad}_g V,\qquad v=\dot q .
\tag{18.2}
$$
沿解，$\frac12|v|_g^2+V(q)$ 保持不变。把 $A$ 换成 $A+d\phi$ 只改变作用量的端值，不改变方程。

**证明。** 对一个端点为零的变分场 $W$，动能变分是 $\int g(v,\nabla_tW)\,dt$，分部积分给 $-\int g(\nabla_t v,W)\,dt$。在任意坐标中，$\delta(A_i\dot q^i)$ 含 $\partial_j A_i\,W^j\dot q^i$ 和 $A_i\dot W^i$，积分后第二项可转为 $-\partial_i A_j\,\dot q^i W^j$，故一形式项的变分为 $\int \sigma(W,v)\,dt$。再减去 $\int dV(W)\,dt$，便得到（18.2）。将方程与 $v$ 配对时 $\sigma(v,v)=0$，所以能量导数为零。若换以 $A+d\phi$，作用量只多 $\phi(q_{\rm end})-\phi(q_{\rm start})$。$\square$

## 18.2　把转向写进二形式，而不是添进 Hamilton 量

记 $\vartheta$ 为标准余切一形式，$\omega_0=-d\vartheta$，$\pi:T^*Q\to Q$ 为投影。对任何全局闭二形式 $\sigma$，不论它是否全局等于 $dA$，都可定义
$$
\omega_\sigma=\omega_0-\pi^*\sigma,\qquad
H(q,p)=\tfrac12|p|_{g^*}^2+V(q).
\tag{18.3}
$$
这里的 $p=g(v,\cdot)$ 是机械动量。在有 $A$ 的开集内，共轭动量反而是 $p_{\mathrm{can}}=p+A_q$，不能用同一个字母混称。

**定理 18.2（全局磁流）。** $\omega_\sigma$ 是辛形式，且按第二章的约定 $\omega_\sigma(X_H,\cdot)=dH$ 得到的基面轨迹正满足（18.2）。特别地，$\sigma$ 无全局原函数时，轨迹和能量仍能全局定义。

**证明。** 闭性来自 $d\sigma=0$。若一个切向量与所有方向的辛配对为零，先试验纯余切纤维方向，$\sigma$ 不参与配对，而 $\omega_0$ 强迫其基面分量为零；再试验任意基面方向，强迫余切分量为零。故 $\omega_\sigma$ 不退化。

局部取 $dA=\sigma$，令 $T_A(q,p)=(q,p+A_q)$。标准一形式满足 $T_A^*\vartheta=\vartheta+\pi^*A$，所以 $T_A^*\omega_0=\omega_\sigma$。$L_A$ 的速度 Hessian 等于 $g$，Legendre 变换的逆将 $p_{\mathrm{can}}$ 减去 $A_q$ 再用 $g$ 升指标。其标准 Hamilton 量因而是
$$
H_{\mathrm{can}}(q,p_{\mathrm{can}})
  =\tfrac12|p_{\mathrm{can}}-A_q|_{g^*}^2+V(q),
\qquad H_{\mathrm{can}}\circ T_A=H .
$$
由第二章的 Hamilton 与 Lagrange 对应，标准坐标得到（18.2）。每个点附近都有这样的局部原函数；同一闭二形式已经给出唯一的全局辛向量场，因此这些局部描述自动相容。$\square$

第十一章通过圆束约化得到的 $\omega_0-\mu\pi^*F$ 是同一形式，所对应的磁二形式为 $\sigma=\mu F$；本章从任意给定的闭二形式开始，并不要求构造圆束。例如平直二维环面上 $\sigma=b\,dx\wedge dy$ 且 $b\ne0$ 时，$\int_{\mathbb T^2}\sigma=b$，Stokes 排除全局 $A$，但（18.3）仍有效。一般闭二形式的磁流背景可参见 [Burns 与 Paternain](https://doi.org/10.1088/0951-7715/15/2/305)。

## 18.3　一种显式转向和一种单变量化简

**例 18.3（平面匀强场）。** 在欧氏平面记 $J(v_x,v_y)=(-v_y,v_x)$，取 $V=0$、$\sigma=b\,dx\wedge dy$。由（18.1）得 $\dot v=-bJv$，所以 $v$ 以角速度 $-b$ 转动。若 $b\ne0$，
$$
\frac{d}{dt}\left(q-\frac1bJv\right)=0.
$$
非零速轨迹是以该恒定点为圆心、半径 $|v|/|b|$ 的圆；$b>0$ 对应顺时针。若 $b=0$ 则返回匀速直线，而零速时位置不动。

**例 18.4（平移坐标的有效势）。** 在平面中取 $A=a(x)\,dy$、$V=V(x)$。因为作用量不显含 $y$，共轭动量 $\ell=\dot y+a(x)$ 保持不变。从（18.2）或 Euler–Lagrange 方程得
$$
\ddot x=a'(x)(\ell-a(x))-V'(x),\qquad
U_\ell(x)=V(x)+\tfrac12(\ell-a(x))^2 .
$$
所以 $\ddot x=-U_\ell'(x)$，而 $\dot y=\ell-a(x)$ 可最后积分重建。守恒能量是 $\frac12\dot x^2+U_\ell$。这里固定的是共轭动量 $\ell$；若错把 $\dot y$ 定成常数，就会把随 $x$ 变的转向项抹掉。

## 18.4　习题

<div data-mb-exercise="ch18-ex01">

**1.** 在平面比较 $A_1=\frac b2(x\,dy-y\,dx)$ 与 $A_2=bx\,dy$。算两份作用量的端值差，并写出同一条轨迹在两种表示中的共轭动量差。

</div>

<div data-mb-exercise="ch18-ex02">

**2.** 匀强场 $b>0$、$V=0$，给初值 $q(0)=(0,0)$、$v(0)=(u,0)$，其中 $u>0$。写出完整位置解、圆心、半径与最短正周期。

</div>

<div data-mb-exercise="ch18-ex03">

**3.** 把非零匀强场放到标准平直环面上，证明没有全局 $A$，并证明每一条非零速相空间轨迹仍周期回到初值。是否需要沿底环面的两个坐标发生非零绕行？

</div>

<div data-mb-exercise="ch18-ex04">

**4.** 欧氏平面取 $V(q)=k|q|^2/2$，$k>0$，磁场仍为 $b\,dx\wedge dy$。将 $q(t)=r(\cos\omega t,\sin\omega t)$ 代入方程，算两种有向角速度以及相应的能量。

</div>

<div data-mb-exercise="ch18-ex05">

**5.** 在例 18.4 中令 $V=0$、$a(x)=kx^2/2$，$k>0$，固定 $\ell>0$。求有效势的平衡点，判断在 $x$ 方向是极小还是极大，并指出每种平衡所对应的原二维运动。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
