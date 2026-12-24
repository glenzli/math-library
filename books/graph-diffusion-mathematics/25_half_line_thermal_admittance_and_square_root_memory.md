# 第二十五章　热链伸向无穷远，边界为什么出现平方根导纳

把一排原先温度相同的小物体连成一条热链，在链头突然升温。如果链很短，它最终会全部被加热，或者把热送往另一端的恒温槽。若链一直延伸，开始进来的热不断遇见更远的冷物体，边界热流就不能只用一个固定热阻描述。本章精确计算半无限格链在频率变量上的响应，说明低频为何是平方根而不是线性，并从格点热核直接读出长时间的阶跃尾。

## 25.1　可接受的空间根只有一个

将均匀格点编号为 $0,1,2,\ldots$，各内点热容量为一，邻接热导为 $\kappa>0$。边界温度 $u_0(t)=b(t)$ 给定，内点初温全零，满足
$$
 \dot u_n=\kappa(u_{n-1}-2u_n+u_{n+1}),\quad n\ge1,\qquad
 j(t)=\kappa\bigl(b(t)-u_1(t)\bigr).
\tag{25.1}
$$
$j$ 按进入热链的方向为正。该约定与[第二十三章](23_dynamic_boundary_response_and_thermal_memory.md)的边界热流一致。取有界分段连续输入，用有界序列空间求解：零边界下的生成元是 $L=\kappa(A-2I)$，其中 $A$ 为相邻项求和且 $\|A\|_\infty\le2$。幂级数给出 $\|e^{tL}\|_\infty\le1$，输入只是第一内点的 $\kappa b(t)$ 驱动，因此 Duhamel 解在 $t$ 上至多线性增长，可以取任意实 $s>0$ 的 Laplace 变换。以下用 $B(s),U_n(s),J(s)$ 分别记输入、内点和热流的变换。

**定理 25.1（半线格链的边界导纳）。** 对 $s>0$ 有
$$
 U_n(s)=r(s)^n B(s),\qquad
 r(s)=\frac{s+2\kappa-\sqrt{s(s+4\kappa)}}{2\kappa}\in(0,1),
\tag{25.2}
$$
而 $J(s)=Y_\infty(s)B(s)$，其中
$$
       Y_\infty(s)=\kappa(1-r(s))
                   =\frac{\sqrt{s(s+4\kappa)}-s}{2}.
\tag{25.3}
$$
当 $s\downarrow0$，$Y_\infty(s)\sim\sqrt{\kappa s}$；当 $s\to\infty$，它趋于 $\kappa$。

**证明。** 零内点初温让变换方程变为
$$
              \kappa U_{n+1}-(s+2\kappa)U_n+\kappa U_{n-1}=0 .
$$
两个不同特征根的乘积为 $1$、和大于 $2$，所以一根 $r$ 在 $(0,1)$，另一根 $r^{-1}>1$。变换后的序列对 $n$ 一致有界，不能含递增的根；再用边界 $U_0=B$ 固定常数，即得 (25.2)。代进热流表达式得 (25.3)。在低频处 $\sqrt{s(s+4\kappa)}=2\sqrt{\kappa s}(1+O(s))$（$\kappa$ 固定）；在高频处有理化得到
$$
                  Y_\infty(s)=\frac{2\kappa s}{\sqrt{s(s+4\kappa)}+s},
$$
分别给出两个极限。

高频输入变得太快，最靠近的内点还未明显升温，最初的热流主要由第一条热导边承担。低频时，更多层来得及参与，不能为无限个内点指定一个有限的总热容量后套线性低频展开。

## 25.2　阶跃热流是正指数的连续混合

让输入从零跳到一，并保持 $b(t)=1$（$t\ge0$）。记
$$
 \lambda(\theta)=2\kappa(1-\cos\theta),\qquad
 g_n(t)=\frac{2}{\pi}\int_0^\pi
        e^{-t\lambda(\theta)}\sin(n\theta)\sin\theta\,d\theta .
\tag{25.4}
$$
$g_n(t)$ 是零边界下以第一内点为初始脉冲的热核一列。确实，利用正弦的三项和公式对 $t$ 求导得到同样的离散热方程；$g_0=0$，三角正交性给初值 $g_n(0)=1$ 当 $n=1$、其余为零。积分给一致有界解，因此由有界生成元下解的唯一性，它就是 $e^{tL}$ 作用于第一坐标的结果。

**定理 25.2（正谱以及长时间尾）。** 令 $j_{\mathrm{step}}$ 是单位阶跃的热流。则
$$
 j_{\mathrm{step}}(t)=
 \frac{1}{2\pi}\int_0^{4\kappa}e^{-\lambda t}
                           \sqrt{\frac{4\kappa-\lambda}{\lambda}}\,d\lambda,
 \qquad
 j_{\mathrm{step}}(t)\sim \sqrt{\frac{\kappa}{\pi t}}\quad(t\to\infty).
\tag{25.5}
$$
它在 $t=0$ 取 $\kappa$，以后为正且严格下降。这个尾不可能由任意有限个正衰减指数完全替代。

**证明。** 由 Duhamel 公式 $u_1(t)=\kappa\int_0^t g_1(v)\,dv$。式 (25.4) 的 $g_1$ 积分被积项非负，故可换积分次序：
$$
 \int_0^\infty g_1(v)\,dv
  =\frac{2}{\pi}\int_0^\pi\frac{\sin^2\theta}{2\kappa(1-\cos\theta)}\,d\theta
  =\frac{1}{\kappa}.
$$
第二个等号用了 $\sin^2\theta/(1-\cos\theta)=1+\cos\theta$，也说明零频端没有额外原子。于是 $j_{\mathrm{step}}(t)=\kappa^2\int_t^\infty g_1(v)\,dv$。先做 $v$ 积分，再换 $\lambda=2\kappa(1-\cos\theta)$，恰得式 (25.5) 的密度。它在 $\lambda=0$ 可积并在内部严格正，因此阶跃热流为正且严格下降；初值也可从 (25.1) 直接读出。

为取长时间极限，令 $z=t\lambda$，得到
$$
 \sqrt t\,j_{\mathrm{step}}(t)
 =\frac1{2\pi}\int_0^{4\kappa t} e^{-z}z^{-1/2}\sqrt{4\kappa-z/t}\,dz
        \quad\longrightarrow\quad
        \frac{2\sqrt{\kappa}}{2\pi}\int_0^\infty e^{-z}z^{-1/2}\,dz
        =\sqrt{\kappa/\pi}.
$$
支配函数 $2\sqrt{\kappa}e^{-z}z^{-1/2}$ 可积，允许通过极限。有限个严格正的衰减率给出至多指数大小的尾，不能等于这里的平方根尾。

**推论 25.3（导纳的正混合形式）。** 对 $s>0$，
$$
 Y_\infty(s)=\int_0^{4\kappa}\frac{s}{s+\lambda}\,\nu(d\lambda),\qquad
 \nu(d\lambda)=\frac1{2\pi}\sqrt{\frac{4\kappa-\lambda}{\lambda}}\,d\lambda .
\tag{25.6}
$$
所以 $Y_\infty$ 严格增加、严格凹。

**证明。** 单位阶跃输入变换为 $1/s$；将式 (25.5) 作 Laplace 变换，再乘以 $s$ 得到 (25.6)。质量有限，且在任意 $s>0$ 的小邻域中积分导数可被同一可积函数控制。对每个 $\lambda>0$，$s/(s+\lambda)$ 的一次导数为正、二次导数为负，积分维持严格不等式。

## 习题

[查看本章题解](SOLUTIONS.md#第二十五章)

<div data-mb-exercise="ch25-ex01">

**练习 25.1（一个干净的空间根）。** 当 $s=\kappa$ 时求 $r,Y_\infty$ 和 $U_2/B$，并指出为何另一个实根不能保留。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2（高频第一项是热导还是热容量）。** 将 $r(s)$ 有理化，证明当 $s\to\infty$ 时 $Y_\infty(s)=\kappa-\kappa^2/s+O(s^{-2})$，并解释为什么不随 $s$ 无限增大。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3（阶跃的起点斜率）。** 用式 (25.4) 计算 $g_1(0)$，再求 $j_{\rm step}(0)$ 和右导数 $j'_{\rm step}(0+)$。核对它们也能从热链微分方程读出。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4（一直加热到时间 $T$）。** 对常数温升 $b_*>0$ 的阶跃，证明累积进入的热量满足 $\int_0^T j(t)\,dt\sim2b_*\sqrt{\kappa T/\pi}$。解释为什么瞬时热流趋零却不代表总输入热量有极限。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5（随频率变大但越来越慢）。** 用 (25.6) 写出 $Y'_\infty,Y''_\infty$ 的积分并验证符号；再由显式式 (25.3) 计算 $Y'_\infty(s)$ 在 $s\downarrow0$ 时的主阶。

</div>
