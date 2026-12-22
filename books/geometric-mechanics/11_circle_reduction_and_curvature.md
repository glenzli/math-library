# 第十一章　转角只能在局部读出时，什么还能化为全局方程

在平面上，可以给附加转角选一个统一零点。把形状空间换成球面，可能在北半边与南半边各用一套零点，绕赤道时两套读数会相差整整一圈。此时第十章的速度项 $\mu A(v)$ 不是一个全局函数，运动方程却能拼起来。本章直接从余切空间的一形式推出约化二形式，再用球面的曲率通量证明：局部都能选正则动量，并不表示有一套全局的标准辛结构。

## 11.1 从两种转角读法得到同一个形状动量

令 $M$ 是形状流形，$\rho:Q\to M$ 是主圆束：在基底的一张图 $U_\alpha$ 上，纤维用角度 $\theta_\alpha\in\mathbb R/(2\pi\mathbb Z)$ 表示；圆作用给各角同时加一个常数。重叠处设
$$
\theta_\beta=\theta_\alpha+\chi_{\beta\alpha}(q)\pmod{2\pi}.
$$
转接函数 $\chi_{\beta\alpha}$ 可取局部实值提升，两个提升只差局部常数 $2\pi k$，所以其微分是确定的。一组局部一形式 $A_\alpha$ 若满足
$$
A_\beta=A_\alpha-d\chi_{\beta\alpha},
$$
就把 $\Theta=d\theta_\alpha+\rho^*A_\alpha$ 拼成 $Q$ 上全局的**圆束联络一形式**。它在沿纤维单位角速度方向取值一。局部的 $dA_\alpha$ 也拼成 $M$ 上全局的闭二形式 $F$，称为曲率；即 $d\Theta=\rho^*F$。

$T^*Q$ 上的标准一形式 $\lambda_Q$ 在局部读作 $p_\alpha\,dq+J\,d\theta_\alpha$，其中 $p_\alpha\,dq$ 代表形状坐标项这个基底余切向量，$J$ 是沿圆方向的动量。固定 $J=\mu$ 后，由相同的一形式在重叠处取同值，
$$
p_\beta\,dq=p_\alpha\,dq-\mu\,d\chi_{\beta\alpha}.
$$
这里即使两图用不同基底坐标，等式仍可作为同一点的两个余切向量之间的等式来读。于是
$$
\xi=p_\alpha\,dq-\mu A_\alpha
\tag{11.1}
$$
不依赖于 $\alpha$，也不依赖于纤维角。给定 $(q,\xi)$，可以在任一图里反求形状坐标动量，并任取纤维角；所有这些纤维角的差别恰好是一整个圆作用。因此动量层 $J^{-1}(\mu)$ 除以圆作用得到 $T^*M$；商映射 $P_\mu$ 就是取 $(q,\xi)$。局部乘积坐标里这个映射是光滑满秩的，且其逆在商上由刚给出的局部公式构造。

## 11.2 余切空间上的二形式多出一个曲率项

以 $\lambda_M$ 表示 $T^*M$ 上的标准一形式，$\Omega_M=-d\lambda_M$。令 $\tau:T^*M\to M$ 是余切丛投影，$i_\mu:J^{-1}(\mu)\hookrightarrow T^*Q$ 是包含。保持第二章的约定 $\iota_X\Omega=dH$，其中 $\iota_X\Omega(Y)=\Omega(X,Y)$。

**定理 11.1（固定圆动量的辛约化）。** 原标准辛形式 $\Omega_Q=-d\lambda_Q$ 在动量层的限制等于 $P_\mu^*\Omega_\mu$，其中约化辛形式为
$$
\Omega_\mu=\Omega_M-\mu\,\tau^*F .
\tag{11.2}
$$
若原 Hamilton 量圆不变，运动保持 $J=\mu$，在商空间上的运动由 $\Omega_\mu$ 和限制后下降的 Hamilton 量 $h$ 给出。

**证明。** 在动量层上，原标准一形式等于 $P_\mu^*\lambda_M+\mu\Theta$，末项理解为从 $Q$ 拉回到动量层。这是把 (11.1) 代入 $p_\alpha\,dq+\mu d\theta_\alpha$ 的结果。取负外微分，得到 $i_\mu^*\Omega_Q=P_\mu^*(\Omega_M-\mu\tau^*F)$。约化形式闭，因为 $F$ 闭；若切向量与一切纯纤维方向的辛配对为零，曲率项不参与配对，标准项迫使该向量的基底分量为零；再与任意基底方向配对，迫使它的纤维分量也为零。因此 (11.2) 不退化。圆不变性在局部就是 Hamilton 量不含 $\theta_\alpha$，故 $\dot J=0$，且限制后有 $H=h\circ P_\mu$。对任意动量层切向量 $Y$，原方程给 $\Omega_\mu((P_\mu)_*X_H,(P_\mu)_*Y)=dh((P_\mu)_*Y)$。由于 $(P_\mu)_*$ 满射，辛形式的不退化性唯一识别了商空间上的向量场。

对第十章的动能 (10.3)，$\xi=g_q(v,\cdot)$，因为 $\partial_v L=g_q(v,\cdot)+J A_\alpha$。其约化 Hamilton 量为
$$
h(q,\xi)=\tfrac12 g_q^{-1}(\xi,\xi)+V_\mu(q),
$$
其中 $g_q^{-1}$ 是余切向量上的对偶内积。用坐标读 (11.2)，可得 $\dot q^i=\partial_{\xi_i}h$ 及
$$
\dot\xi_i=-\partial_i h+\mu\sum_j F_{ij}\dot q^j,\qquad F_{ij}=\partial_i A_j-\partial_j A_i .
\tag{11.3}
$$
具体地，将 $X=(\dot q,\dot\xi)$ 配对测试向量 $(\delta q,\delta\xi)$，曲率项贡献 $-\mu F(\dot q,\delta q)=\mu\sum_{i,j}F_{ij}\dot q^j\delta q^i$，因此符号与第十章一致。这是把转向效应写进二形式，而非把它添到能量里。更一般的情形见 [Marsden 关于余切丛约化的讲义](https://www.cambridge.org/core/books/abs/lectures-on-mechanics/cotangent-bundle-reduction/8DD3398F1CC278A5065C044EEFB25DAB)。

## 11.3 为什么球面上不能选一份全局正则动量

**命题 11.2（消掉曲率项的整体判据）。** 约化形式 $\Omega_\mu$ 是恰当的（某个全局一形式的外微分），当且仅当 $\mu F$ 是 $M$ 上的恰当形式。若 $d\beta=\mu F$，纤维平移 $T_\beta(q,\xi)=(q,\xi+\beta_q)$ 满足 $T_\beta^*\Omega_M=\Omega_\mu$；若 $\mu F$ 不恰当，则没有任何把 $\Omega_\mu$ 拉回自标准形式的全局微分同胚。

**证明。** 若 $d\beta=\mu F$，有 $T_\beta^*\lambda_M=\lambda_M+\tau^*\beta$，取负外微分即得结论。反过来，零截面 $s(q)=(q,0)$ 上 $s^*\lambda_M=0$，所以 $s^*\Omega_\mu=-\mu F$；若 $\Omega_\mu$ 恰当，则拉回仍恰当，故 $\mu F$ 恰当。由微分同胚拉回 $\Omega_M$ 必然得到恰当形式，所以这种整体障碍无法通过换坐标消除。

**例 11.3（球面上的两张势图）。** 在单位球 $S^2$ 上，用 $u$ 为余纬、$\phi$ 为经度，坐标极点用北、南图分别补上。在北图（去南极）与南图（去北极）取
$$
A_N=\tfrac12(1-\cos u)\,d\phi,\qquad
A_S=-\tfrac12(1+\cos u)\,d\phi .
$$
虽然 $d\phi$ 本身不能延伸过极点，但 $X\,dY-Y\,dX=\sin^2u\,d\phi$，其中 $(X,Y,Z)$ 为笛卡尔坐标。这使两式分别化为 $(X\,dY-Y\,dX)/(2(1+Z))$ 与 $-(X\,dY-Y\,dX)/(2(1-Z))$，可延伸到各自的极点。重叠处 $A_N-A_S=d\phi$，用 $\theta_S=\theta_N+\phi$ 粘两张圆束坐标，就满足联络转接式。共用的曲率为
$$
F=\tfrac12\sin u\,du\wedge d\phi,\qquad
\int_{S^2}F=2\pi
$$
（取外向定向）。所以 $F$ 不可能是同一个全局一形式的外微分，否则 Stokes 定理给积分零。每个局部 $A_\alpha$ 都能通过 (11.1) 恢复该图的正则动量；可是当 $\mu\ne0$ 时，由命题 11.2 不可能把整套约化形式全局改成标准形式。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 某二维形状区域有 $A_\alpha=x\,dy$，角度转接 $\theta_\beta=\theta_\alpha+xy$。取 $\mu=2$、$q=(1,3)$、$p_\alpha\,dq=5\,dx-dy$。求 $A_\beta$、该点的 $p_\beta\,dq$ 与 $\xi$，并直接核对两图给的 $F$ 一致。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 在 $M=\mathbb R^2$ 令 $\mu=2$、$F=3\,dx\wedge dy$，$h=(\xi_x^2+\xi_y^2)/4$。不直接套用 (11.3)，用约化二形式配对纯纤维与纯基底方向分别求四条运动方程。初始 $\xi=(8,0)$ 时，形状轨迹初始向哪边弯？

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 对例 11.3，计算北极到纬圈 $u=u_0$（$0<u_0<\pi$）的球冠曲率通量，并验证它等于沿正向纬圈的 $\int A_N$。计算南北两个半球各自的通量，解释为什么沿各自边界积分后并不彼此抵消。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 同一个圆束联络在每一图同时改为 $A'_\alpha=A_\alpha+C$，其中 $C$ 是 $M$ 上同一个全局一形式。证明转接未变，求 $F'$。写出一个全局纤维平移把 $\Omega_\mu(F')$ 与 $\Omega_\mu(F)$ 互相对应，并给明拉回方向。解释这个变换为什么不能把例 11.3 非零动量时的二形式变成标准形式。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 若 $M$ 的维数是 $d\ge1$，证明体积形式 $(\Omega_\mu)^d/d!$ 与标准的 $(\Omega_M)^d/d!$ 相同，即使曲率不恰当。用局部微分形式数出为什么每一个含至少一份曲率的顶阶项都消失，再说明该体积相等是否足以推出两套辛形式等价。

</div>
