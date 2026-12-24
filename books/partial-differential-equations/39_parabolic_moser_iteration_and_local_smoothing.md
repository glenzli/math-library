# 第三十九章　热方程的局部平滑，为什么时间要算作两维

椭圆的迭代只在空间里推进。换成随时间演化的扩散场，想限制当前的峰值，还要知道此前一小段时间内发生了什么。真正起作用的量有两种：每一帧的平方积分不能太大，整段时间积下来的梯度能量也不能太大。把它们一同送入 Sobolev 估计，可以提高一档时空可积性；但这一档的进步与椭圆不同。最后算出的平均体积必须记住：一个半径为 $R$ 的空间球对应的是长度为 $R^2$ 的历史窗口。

## 39.1 同一组截断，时间项有自己的原函数

用向后柱 $Q_R=(t_0-R^2,t_0)\times B_R(x_0)$，$n\ge3$。设 $A(t,x)$ 可测且满足[上一章](38_elliptic_moser_iteration_and_soft_power_tests.md)同样的 $\lambda,\Lambda$ 椭圆界。设 $u\ge0$ 在 $L^2(t_0-R^2,t_0;H^1(B_R))$ 中，为
$$
 \partial_tu-\operatorname{div}(A\nabla u)\le0
$$
的分布次解，即 $\int(-u\partial_t\varphi+A\nabla u\cdot\nabla\varphi)\le0$ 对非负紧支撑光滑检验成立。这里不先假设 $u$ 有时间上的经典导数。

取 (38.1) 的 $\Phi_M,W_M$，并记 $G_M(s)=\int_0^s\Phi_M(v)\,dv$。由 $\vartheta_M(v)\le\vartheta_M(s)$ 和 $\vartheta_M(v)/\vartheta_M(s)\ge v/s$（$0<v\le s$），有
$$
 \frac1m W_M(s)^2\le G_M(s)\le\frac12 W_M(s)^2.
 \tag{39.1}
$$
在时间上用的是 $G_M$ 而不是直接对 $W_M$ 求导；这个夹逼把两种量接在了一起。

**引理 39.1（抛物幂能量）。** 取 $0<r<R$，空间截断 $\eta$ 在 $B_r$ 为一，支撑于 $B_R$，时间截断 $\theta$ 在下端 $t_0-R^2$ 的一个右邻域为零，在 $t\ge t_0-r^2$ 为一，均取值于 $[0,1]$。可取 $|\nabla\eta|\le C/(R-r)$、$|\theta'|\le C/(R^2-r^2)$。若 $u\in L^m(Q_R)$，令 $w=\theta\eta W_M(u)$，则
$$
 \operatorname*{ess\,sup}_{t_0-R^2<t<t_0}\int_{B_R}|w(t)|^2
       +\int_{Q_R}|\nabla w|^2
      \le \frac{C m}{(R-r)^2}\int_{Q_R}u^m.
 \tag{39.2}
$$

**证明。** 先说明合法检验。对时间作长度 $h_0>0$ 的前向平均（Steklov 平均），写 $u_{h_0}$ 与 $(A\nabla u)_{h_0}$。在留出长度 $h_0$ 的内时段上，原不等式变为
$$
 \int\left(\partial_t u_{h_0}\,\varphi+
               (A\nabla u)_{h_0}\cdot\nabla\varphi\right)\le0.
$$
此时 $\partial_t u_{h_0}$ 由时间差商给出，在内时段属于 $L^2$，可用 $\theta^2\eta^2\Phi_M(u_{h_0})$ 测试并积分至任意足够内侧的时间 $\tau$。在这个写法中不把 $(A\nabla u)_{h_0}$ 偷换为 $A\nabla u_{h_0}$。时间项先用链式法则化为 $\partial_t G_M(u_{h_0})$；合法性也可由 $\Phi_M$ 的 Lipschitz 性得出：$\int\eta^2G_M$ 对 $L^2$ 变量的 Taylor 余项由其 $L^2$ 增量平方控制。定住 $M$，让 $h_0\downarrow0$。$u_{h_0}\to u$ 于内时段的 $L^2(H^1)$，通量平均在 $L^2$ 收敛；$\Phi_M'$ 有界连续，结合 Sobolev 链式法则可传递空间梯度（先取几乎处处收敛子列，再用有界支配）。终端的 $G_M$ 积分对几乎每个 $\tau$ 也收敛，因为可取子列使 $u_{h_0}(\tau)\to u(\tau)$ 于 $L^2$，而 $G_M$ 至多二次增长且导数至多线性增长。截断在起始附近为零，因而没有初始项。

传到原方程后，使用 (38.1) 及 Young 吸收空间交叉项，得到
$$
 \begin{aligned}
 &\int_{B_R}\theta(\tau)^2\eta^2G_M(u(\tau))
   +c\int_{t<\tau}\theta^2\eta^2\Phi_M'(u)|\nabla u|^2\\
 &\qquad\le
 C\int_{Q_R}\theta^2|\nabla\eta|^2W_M(u)^2+
 2\int_{Q_R}|\theta\theta'|\eta^2G_M(u).
 \end{aligned}
$$
$G_M$ 的下界控制终端的 $w^2$，$(W_M')^2\le(m/2)\Phi_M'$ 控制空间梯度的主要部分。乘积余项只含空间截断的导数。再用 (39.1) 的上界、$W_M(u)^2\le u^m$、$R^2-r^2\ge(R-r)^2$，先取 $\tau$ 的本质上确界，再令合格的 $\tau$ 趋于 $t_0$ 控制整个梯度积分，即得 (39.2)。$\square$

## 39.2 一帧的平方量和整段的梯度量合在一起

设 $\kappa=1+2/n$。若 $w$ 空间零边界且右边两种能量有限，则在每个时间切片上，Hölder 和空间 Sobolev 给
$$
 \int_{Q_R}|w|^{2\kappa}
 \le C_n\left(\operatorname*{ess\,sup}_{t}\int_{B_R}|w(t)|^2\right)^{2/n}
          \int_{Q_R}|\nabla w|^2.
 \tag{39.3}
$$
确实，对 $\int |w|^{2+4/n}$ 把 $|w|^{4/n}$ 用指数 $n/2$，$|w|^2$ 用其共轭 $n/(n-2)$；空间高次项正好是 $H_0^1$ 到 $L^{2n/(n-2)}$ 的 Sobolev 范数平方。随后对时间积分，只对低次项取本质上确界。不能把每一帧的高次范数也都取上确界，因为 (39.2) 只给了梯度的时间积分。

**定理 39.2（抛物 Moser 局部上界）。** 在 $Q_R$ 中满足本章假设的次解有
$$
 \operatorname*{ess\,sup}_{Q_r}u\le
        C (R-r)^{-(n+2)/2}\|u\|_{L^2(Q_R)}
 \qquad(0<r<R).
 \tag{39.4}
$$

**证明。** 把 (39.2) 送入 (39.3)，在 $Q_r$ 上 $\theta\eta=1$；令 $M\uparrow\infty$ 并取 $m\kappa$ 次根得到
$$
 \|u\|_{L^{m\kappa}(Q_r)}
 \le\left(\frac{C m}{(R-r)^2}\right)^{1/m}\|u\|_{L^m(Q_R)}.
$$
取 $m_j=2\kappa^j$、半径 $r_j=r+(R-r)2^{-j}$。同椭圆迭代，$\sum j/m_j<\infty$ 使每档的数值成本可乘。这里 $\sum 1/m_j=(n+2)/4$，所以半径损失的总指数为 $(n+2)/2$。在有限体积的 $Q_r$ 中，让积分幂趋无穷即得 (39.4)。$\square$

时间变换 $t=t_0+R^2s$ 与空间变换 $x=x_0+Ry$ 让 $Q_R$ 有体积 $|B_1|R^{n+2}$，因此半径减半时的 (39.4) 与此时空平方平均的平方根相称。柱子是向后的：在本章所考察的时刻之前就能估计，不必知道未来一帧。这只是局部上界；跨不同时间段的上、下界比较需要其他论证，参看 [Moser 的抛物 Harnack 原论文](https://doi.org/10.1002/cpa.3160170106)。

## 习题

<div data-mb-exercise="ch39-ex01">

**39.1　时间原函数的上下夹逼。** 对 $0<s$ 直接验证 $\vartheta_M(v)/\vartheta_M(s)\ge v/s$ 当 $0<v\le s$，并以积分算出 (39.1) 的两个常数。检查 $m=2$ 时是否都取到等号。

</div>

<div data-mb-exercise="ch39-ex02">

**39.2　三维的一次抬升。** 设 $n=3$，把 (39.3) 的 Hölder 步骤写成明确的指数，说明从 $m=2$ 第一次迭代得到哪个时空积分幂。

</div>

<div data-mb-exercise="ch39-ex03">

**39.3　纯时间函数检查符号。** 在 $(-1,0)\times B_1$ 中，比较与空间无关的 $u_1(t)=1+t$、$u_2(t)=-t$ 是否为次解。对其中的次解，求内柱 $Q_{1/2}$ 的本质上确界和外柱平方积分。

</div>

<div data-mb-exercise="ch39-ex04">

**39.4　把量纲换回去。** 对 $v(s,y)=u(t_0+R^2s,x_0+Ry)$，写出它的弱方程系数和 $L^2$ 范数变化。用非零常值次解说明对任意 $R>0$ 的尺度不变局部上界中，$R$ 的幂只能是 $-(n+2)/2$。

</div>

<div data-mb-exercise="ch39-ex05">

**39.5　时间平均不能直接穿过时变系数。** 用标量函数 $A(t)=1+t$ 和 $z(t)=t$，在 $0<t<t+h_0<1$ 上，算出前向平均 $(Az)_{h_0}(t)-A(t)z_{h_0}(t)$。这个差在什么极限下消失？它说明了本章检验中的哪条注意事项？

</div>

[本章习题解答](SOLUTIONS.md#第三十九章)
