# 第四十一章　比较正解的上下界，怎样逼出连续的普通点值

有界可测的系数允许解的梯度跨材料界面跳变，但解本身不能在越来越小的球中继续大幅摆动。理由并不需要再求一次导数：用外球的上、下界分别平移同一个解，就会得到两个非负解。一个约束靠近峰值的地方，另一个约束靠近谷值的地方；把两次 Harnack 比较合并，剩下的振荡只能是原来的一定比例。重复缩球，才能把几乎处处的弱解，变成有明确点值的 Hölder 连续代表。

## 41.1 先用正部和负部控制局部上界

设 $A$ 满足[第三十八章](38_elliptic_moser_iteration_and_soft_power_tests.md)的有界与一致椭圆条件，$u\in H^1_{\rm loc}(\Omega)$ 为实值齐次散度方程弱解，不要求同号。为对它作上、下平移，先需要局部本质有界性。若 $F$ 光滑凸且 $F',F''$ 有界，用 $F'(u)\varphi$ 测试方程等式，可得
$$
 \int A\nabla(F(u))\cdot\nabla\varphi
   =-\int \varphi F''(u)A\nabla u\cdot\nabla u\le0
   \quad(\varphi\ge0).
 \tag{41.1}
$$
取 $F_\epsilon(s)=\tfrac12(s+\sqrt{s^2+\epsilon^2})$，当 $\epsilon\downarrow0$，它局部一致趋于 $s_+$，其导数有统一界并逐点收敛。因 $\nabla u$ 局部平方可积，链式梯度由支配收敛在局部 $L^2$ 收敛，而函数本身也在局部 $L^2$ 收敛，所以极限梯度正是 $\nabla u_+$。由 (41.1) 得 $u_+$ 是弱次解；对 $-u$ 同理得 $u_-$。在任一内球上用 Moser 上界，便得 $u$ 局部本质有界。这个步骤没有假设弱解早已连续。

## 41.2 两次正解比较把振荡压下一个比例

对含在 $\Omega$ 中的球 $B_R(x)$，记 $M_R=\operatorname*{ess\,sup}_{B_R(x)}u$、$m_R=\operatorname*{ess\,inf}_{B_R(x)}u$，以及 $\omega_x(R)=M_R-m_R$。对固定的紧含球这两个数均有限。

**定理 41.1（本质振荡的几何衰减）。** 取[第四十章](40_elliptic_harnack_via_log_bmo_and_reciprocal.md)的 Harnack 常数 $H$，必要时增大使 $H\ge3$。置 $\theta=(H-1)/(H+1)\in[1/2,1)$、$\alpha=-\log\theta/\log2$。则
$$
 \omega_x(R/2)\le\theta\,\omega_x(R),\qquad
 \omega_x(r)\le 2^\alpha (r/R)^\alpha\,\omega_x(R)
 \quad(0<r\le R,\ \overline{B_R(x)}\subset\Omega).
 \tag{41.2}
$$

**证明。** 在 $B_R$，$u-m_R$ 与 $M_R-u$ 都是非负弱解，因为常数的梯度为零且方程齐次线性。对第一份用 Harnack，
$$
 M_{R/2}-m_R\le H(m_{R/2}-m_R)
 \quad\Rightarrow\quad
 \omega_x(R/2)\le(H-1)(m_{R/2}-m_R).
$$
对第二份同样有 $\omega_x(R/2)\le(H-1)(M_R-M_{R/2})$。将二式相加，右边是 $(H-1)(\omega_x(R)-\omega_x(R/2))$，整理得第一结论。对二进制半径迭代，$\theta^j=2^{-j\alpha}$；再对任意 $r$ 取 $R2^{-j-1}<r\le R2^{-j}$，用振荡的单调性给第二式。$\square$

这里本质上下界的使用至关重要：在证明连续代表之前，给弱解在一个零测集上任意改值不会改变方程，所以不能用随手选的逐点上、下确界替代。

## 41.3 从平均定义代表，再读出 Hölder 指数

**定理 41.2（内部 Hölder 代表）。** 式 (41.2) 的弱解有唯一连续代表 $\widetilde u$。若 $\overline{B_{2R}(x_0)}\subset\Omega$，则对任意 $x,y\in B_R(x_0)$，
$$
 |\widetilde u(x)-\widetilde u(y)|
 \le C\left(\frac{|x-y|}{R}\right)^\alpha
       \left(\operatorname*{ess\,sup}_{B_{2R}(x_0)}u
               -\operatorname*{ess\,inf}_{B_{2R}(x_0)}u\right),
 \tag{41.3}
$$
其中 $C,\alpha$ 只依赖维数和椭圆常数。

**证明。** 对每个 $x\in\Omega$，置
$$
 \widetilde u(x)=\lim_{r\downarrow0}|B_r(x)|^{-1}\int_{B_r(x)}u.
$$
较小球的平均总落在较大球的本质上、下界之间，而 (41.2) 使这个区间长度趋零，所以极限存在。若 $x$ 是 Lebesgue 点，极限等于 $u(x)$，故它是代表。对 $x,y\in B_R(x_0)$，设 $d=|x-y|$。若 $0<d\le R/4$，则 $B_{2d}(x)$ 同时含有 $x$ 和 $y$ 的小邻域，所以 $\widetilde u(x)$ 与 $\widetilde u(y)$ 均落在这个球的本质值区间内。用 (41.2) 从 $B_R(x)$ 缩到该球，并用 $B_R(x)\subset B_{2R}(x_0)$，得到 (41.3)。若 $d>R/4$，直接用整个外球的本质振荡，只须把常数再增大一倍量级；$d=0$ 显然。故 $\widetilde u$ 连续，而两个连续函数若几乎处处相等，在任何开邻域都不能有非零差，从而连续代表唯一。$\square$

在有意义的尺度上，也能把 (41.3) 的外球振荡换成平方平均。若 $\overline{B_{4R}(x_0)}\subset\Omega$，用 $u_+,u_-$ 的局部上界得到
$$
 \omega_{x_0}(2R)\le C R^{-n/2}\|u\|_{L^2(B_{4R}(x_0))}.
$$
因此即使没有一开始给出局部最大值，弱解的积分能量也足以定量控制 Hölder 代表的振荡。

作为另一结果，连通区域上的非负弱解，若它的连续代表在内部一点为零，那么 (40.5) 迫使该点周围的小内球全为零；零点集开闭，因而解恒零。反过来说，非零非负解的这个代表在每个内部点都严格为正。这里的连续性和强最小值原理都不要求系数光滑；但它们也不声称梯度连续，分段材料的例子仍可有导数跳跃。

## 习题

<div data-mb-exercise="ch41-ex01">

**41.1　从 Harnack 常数读一个指数。** 假定 $H=7$，算出 (41.2) 的 $\theta$ 和 $\alpha$；若外球振荡是 $1$，给出在 $R/8$ 上的振荡上界。只用对 $u-m_R$ 的那一次比较，能否直接得到同样的 $\theta$？

</div>

<div data-mb-exercise="ch41-ex02">

**41.2　Hölder 不等于梯度连续。** 取 $A=a(x_1)I$，其中 $a_+\ne a_->0$ 分别是两半空间的系数。证明 $u=x_1/a(x_1)$ 是弱解并有 Lipschitz 连续代表，但不是 $C^1$。说明这与 (41.3) 是否冲突。

</div>

<div data-mb-exercise="ch41-ex03">

**41.3　接出唯一的点值。** 设连续函数 $f,g$ 在一个开集内几乎处处相等。用一个小球证明它们逐点相等。再说明若非负弱解的代表在 $x$ 为零，为何 $B_r(x)$ 的本质下界也是零。

</div>

<div data-mb-exercise="ch41-ex04">

**41.4　整空间的 Liouville 结论。** 若 $u$ 是全空间一致椭圆散度方程的实值有界弱解，证明它必为常数。若只知道 $u\ge0$ 而不先假设有界，如何用 Harnack 先得到一个全空间上界？

</div>

<div data-mb-exercise="ch41-ex05">

**41.5　从局部平方平均估计两点差。** 设 $\overline{B_{4R}(x_0)}\subset\Omega$，将 (41.3) 与 $u_\pm$ 的 (38.4) 合并，写出 $|\widetilde u(x)-\widetilde u(y)|$ 的 $L^2$ 版本，并用 $x=x_0+Rz$ 的缩放检查两个 $R$ 因子的指数。

</div>

[本章习题解答](SOLUTIONS.md#第四十一章)
