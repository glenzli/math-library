# 第二十八章　窄缝里的空气并不一起走，黏性怎样改写轴向阻抗

前几章把管道中的流体理想化为无黏，主要关心哪些空间模式能传播。换成很窄的平行壁缝，靠墙流体的轴向速度必须为零，即使压力在一整个截面上近乎一样，截面各处的流体也不会等速往复。低频时，两侧壁的影响能铺满缝宽；频率升高后，速度迟滞却集中在两条较薄的壁层里。本章先只保留横向黏性，从指定的局部压力梯度算出速度、平均流量及功率，再分别看这两种极限给出什么阻抗。

## 28.1　先给压强梯度，求截面里的一维边值问题

取平行平板 $x=-a,a$，$a>0$ 为半间距，$z$ 为沿缝的纵坐标。忽略另外一个横向方向的边缘效应。平衡密度为 $\rho_0>0$、动力黏度为 $\mu>0$，运动黏度为 $\nu=\mu/\rho_0$。取扰动的时间因子 $e^{-\mathrm i\omega t}$（$\omega>0$）；用大写 $P(z)$ 表示压强幅值，并假定它在截面上近乎常数。忽略轴向黏性导数，令轴向速度幅值为 $u(x,z)$、驱动力 $G=-P_z$，有
$$
-\mathrm i\omega\rho_0 u=G+\mu u_{xx},\qquad u(\pm a,z)=0 .
\tag{28.1}
$$
这一式是长波、静止基态、小扰动下的截面模型，不描述靠近缝口的三维流动，也没有把含轴向黏性、横向压力梯度的完整方程删到处处精确。下面固定一个 $z$ 读其截面响应，将 $G$ 当作给定复数。

取 $\delta_v=\sqrt{2\nu/\omega}$、$q=(1-\mathrm i)/\delta_v$，于是 $q^2=-\mathrm i\omega/\nu$。记截面均值为 $\langle h\rangle=(2a)^{-1}\int_{-a}^a h\,dx$。

**命题 28.1（平缝的精确速度剖面与平均阻抗）。** 在 (28.1) 中，
$$
u(x)=\frac{\mathrm i G}{\omega\rho_0}
       \left(1-\frac{\cosh(qx)}{\cosh(qa)}\right),\qquad
U=\langle u\rangle=\frac{\mathrm i G}{\omega\rho_0}F_v,\qquad
F_v=1-\frac{\tanh(qa)}{qa}.
\tag{28.2}
$$
若 $G\ne0$，则 $U\ne0$；轴向压力梯度与平均速度之比 $Z=G/U$ 满足
$$
Z=-\frac{\mathrm i\omega\rho_0}{F_v},\qquad
\operatorname{Re}Z>0,\qquad \operatorname{Im}Z<0 .
\tag{28.3}
$$

**证明。** 方程改写为 $u''-q^2u=-G/\mu$，常数特解是 $\mathrm iG/(\omega\rho_0)$。偶的双曲余弦补齐两壁边值；因 $\operatorname{Re}(qa)>0$，$\cosh(qa)$ 不为零。直接积分给 $U$。为证明唯一性与符号，不必再对双曲函数做复杂放缩：用 $\bar u$ 乘 (28.1)，作平均及分部积分，得
$$
G\overline U=\mu\langle|u_x|^2\rangle
             -\mathrm i\omega\rho_0\langle|u|^2\rangle .
\tag{28.4}
$$
齐次时的实部迫使 $u$ 常值，再由边值为零得到唯一性；若 $G\ne0$，解非零，且实部严格正，故 $U\ne0$。除以 $|U|^2$ 得所述符号。证毕。

在这个谐波约定下，平均功率密度为 $\operatorname{Re}(G\overline U)/2$，刚好等于相位平均后的黏性耗散。若习惯用体积流率而不是截面平均速度，按单位缝宽的流率为 $Q=2aU$，所以压降梯度对流率的阻抗还要再除以 $2a$。

## 28.2　低频先得到抛物线，再看到惯性修正

令 $\xi=qa$。在 $|\xi|\ll1$，有
$$
F_v=\frac{\xi^2}{3}-\frac{2\xi^4}{15}+O(\xi^6),\qquad
Z=\frac{3\mu}{a^2}-\mathrm i\frac65\omega\rho_0+
 O\!\left(\frac{\mu}{a^2}\left(\frac{\omega a^2}{\nu}\right)^2\right).
\tag{28.5}
$$
第一式从 $\tanh\xi$ 的 Taylor 展开得到。第二式因 $-\mathrm i\omega\rho_0=\mu q^2$，先除以 $\xi^2/3$，再展开剩下因子的倒数；惯性项系数 $6/5$ 因而不同于整个截面平移的塞状速度模型。直接展开 (28.2) 也可得到 $u(x)\to G(a^2-x^2)/(2\mu)$，即定压强梯度的抛物速度，平均值 $Ga^2/(3\mu)$。因此 $\omega\downarrow0$ 时并没有因为特解的 $1/\omega$ 因子导致速度发散；该因子与壁层修正的近一项恰好相消。

## 28.3　频率升高后，墙只拖住两条薄层

在 $\delta_v/a\ll1$ 时，将双曲函数之比改写为
$$
\frac{\cosh(qx)}{\cosh(qa)}
=\frac{e^{-q(a-x)}+e^{-q(a+x)}}{1+e^{-2qa}} .
$$
远离两壁若干个 $\delta_v$ 之后，修正指数小，内部速度接近 $\mathrm iG/(\omega\rho_0)$；墙附近的指数则在深度 $\delta_v$ 上把速度调为零。先用 $\tanh(qa)=1+O(e^{-2a/\delta_v})$，再展开 (28.3) 的倒数，得到
$$
Z=-\mathrm i\omega\rho_0+
    (1-\mathrm i)\frac{\omega\rho_0\delta_v}{2a}
  +O\!\left(\omega\rho_0\frac{\delta_v^2}{a^2}\right).
\tag{28.6}
$$
第一项是无黏惯性，第二项的实部为正。虽然壁层的相对体积分数越来越小，那里速度梯度却越来越大。因此“速度剖面看起来像塞状”并不意味着可以把压降的耗散部分设为零。这个展开还必须在截面压强近似成立的长波区间内解读；单独增大频率不保证约化条件永远可靠。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1（不依赖复函数看出稳态平均速度）。** 在 (28.1) 直接令 $\omega=0$，重算 $u,U$ 与 $Z$。证明这个结果是 (28.5) 的实部极限。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2（把阻抗的两个符号说清）。** 用 (28.4) 分别解释为什么 $Z$ 的实部严格正、虚部严格负。若将全套时间因子改成 $e^{+\mathrm i\omega t}$ 而其它物理量仍为实参数，哪个符号会变？

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3（抛物速度的平均耗散）。** 用稳态剖面求 $\mu\langle|u_x|^2\rangle$，再与 $G\overline U$ 比较。此题允许 $G$ 为复幅值，并按谐波幅值的代数约定求值。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4（壁面剪牵引的稳态极限）。** 计算上壁 $x=a$ 处的 $\mu u_x(a)$，给出它的低频极限；如果比较的是外法向取反时的应力分量，符号又怎样变？

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5（半间距只减一半，流阻不只翻倍）。** 在低频极限，把 $a$ 减半，比较维持同一个 $U$ 和维持同一个单位缝宽流率 $Q$ 分别需要多少倍的压力梯度。解释两个答案为何不同。

</div>
