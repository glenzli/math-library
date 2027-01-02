# 第七十三章　稳定性和体积增长合在一起，什么时候能逼出一张平面

无边界极小超曲面的稳定性给出关于紧支撑法向试探函数的变分不等式。本章将第二基本形式的范数引入试探函数，结合精细 Kato 不等式与 Simons 方程估计曲率的高次积分。由梯度项的吸收得到截断函数估计，进而在适当维数及内在体积增长条件下证明稳定极小超曲面的平坦性。

## 73.1 稳定性用紧支撑试探表示

设 $F:(M^m,g)\to\mathbb R^{m+1}$ 为连通、光滑、双侧极小超曲面，$m\ge2$，无边界。先不要求完备。令 $a=|A|$。第六十八章第二变分的内部计算对紧支撑法向速度 $\psi n$ 仍然成立：此时可直接取 $F_t=F+t\psi n$，没有边界加速度项。称浸入稳定，是指

这里取全局单位法向 $n$。对于紧支撑速度，原浸入在变分支撑的紧邻域中具有一致的满秩下界，从而 $F+t\psi n$ 对充分小的 $t$ 仍为浸入；支撑外不变，即使整体面积为无穷，也只比较支撑邻域内的面积差。
$$
 \int_M a^2\psi^2\,dV_g\le \int_M|\nabla\psi|^2\,dV_g
 \qquad(\psi\in C_c^\infty(M)).
 \tag{73.1}
$$
由于 $a$ 在每个紧集上有界，借助局部光滑逼近，该不等式亦适用于紧支撑的 $H^1$ 函数。与自由边界问题不同，常数 $1$ 在此未必是合法的紧支撑试探函数；这一限制对应后续证明中使用的体积增长条件。

## 73.2 两次估计消去曲率的梯度

记 $\alpha=2/m$，取任意 $q$ 满足 $0\le q<\sqrt\alpha$，并取非负紧支撑 Lipschitz 函数 $f$。所有积分均使用 $dV_g$。定义
$$
 \begin{aligned}
 I&=\int_M f^2 a^{2q+4},&
 B&=\int_M f^2 a^{2q}|\nabla a|^2,\\
 D&=\int_M f a^{2q+1}\langle\nabla a,\nabla f\rangle,&
 E&=\int_M a^{2q+2}|\nabla f|^2.
 \end{aligned}
$$
其中 $\nabla a$ 为弱梯度；当 $q=0$ 时，$a^{2q}$ 约定恒为 $1$，包括零点。第七十二章证明了 $a$ 局部属于 $H^1$：正则化函数 $a_\epsilon$ 在任一相对紧域中强 $H^1$ 收敛。由局部有界性及紧支撑性，以上各积分均有限。

例如 $a=|A|$ 在紧集上有统一上界，$\nabla a$ 为局部平方可积弱梯度，而 Lipschitz 的紧支撑 $f$ 与其弱梯度有界；带权平方积分有限，混合项再由 Cauchy–Schwarz 保证绝对可积。

为处理零点，先以 $a_\epsilon^{q+1}f$ 测试 (73.1)。由 $a^2=a_\epsilon^2-\epsilon^2$ 并按乘积求导，
$$
 I_\epsilon-\epsilon^2\int f^2a_\epsilon^{2q+2}
   \le(q+1)^2B_\epsilon+2(q+1)D_\epsilon+E_\epsilon .
$$
各带 $\epsilon$ 的量将上面定义中的 $a$ 换为 $a_\epsilon$。再把 (72.3) 的 Euclidean 情形 $a_\epsilon\Delta a_\epsilon\ge\alpha|\nabla a_\epsilon|^2-a_\epsilon^4$ 乘 $a_\epsilon^{2q}f^2$ 积分，由紧支撑分部积分得
$$
 -(2q+1)B_\epsilon-2D_\epsilon
       \ge\alpha B_\epsilon-I_\epsilon .
$$
这里 $f$ 为 Lipschitz 也合法：所用乘积在紧集内是 $H^1$ 函数，可以作为弱分部积分的测试。利用 $a_\epsilon$ 局部一致收敛和梯度强 $L^2$ 收敛（二者的梯度在紧集上都由光滑 $|\nabla A|$ 控制），且所有涉及的幂次非负，令 $\epsilon\downarrow0$ 得

在固定紧支撑上，正则化的非负幂一致收敛；如 $B_\epsilon$ 的被积式，利用 $a_\epsilon^{2q}$ 的一致有界性及 $\nabla a_\epsilon$ 的强 $L^2$ 收敛即可通过极限。混合项 $D_\epsilon$ 同样由带权梯度的强 $L^2$ 收敛与 $f\nabla f$ 的平方可积性通过极限。因支撑有限体积，带 $\epsilon^2$ 的余项趋零。
$$
 I\le(q+1)^2B+2(q+1)D+E,\qquad
 I\ge(2q+1+\alpha)B+2D .
 \tag{73.2}
$$

比较两式，写 $\delta=\alpha-q^2>0$，有 $\delta B\le 2qD+E$。又 $|D|\le\sqrt{BE}$，故 Young 不等式给

具体地，Young 不等式 $2q\sqrt{BE}\le \frac{\delta}{2}B+\frac{2q^2}{\delta}E$ 适用于 $B,E\ge0$；当 $q=0$ 时可直接使用 $\alpha B\le E$，无需估计混合项。
$$
 \delta B\le \tfrac\delta2 B+\left(1+\tfrac{2q^2}{\delta}\right)E ,
 \qquad
 B\le C_1 E,\quad C_1=\frac2\delta\left(1+\frac{2q^2}{\delta}\right).
$$
代回 (73.2) 的第一式，并由 Cauchy–Schwarz 估计 $D$，得到 $I\le[(q+1)\sqrt{C_1}+1]^2 E$。梯度项吸收的必要条件为 $\delta>0$；该估计不能以同样常数和方法推广至任意大的 $q$。

取 $f=\eta^{q+2}$，其中 $\eta\ge0$ 为紧支撑 Lipschitz 函数，记 $p=2q+4$，则
$$
 I=\int_M(a\eta)^p,\qquad
 E=(q+2)^2\int_M(a\eta)^{p-2}|\nabla\eta|^2.
$$
后一个积分用 Hölder 估计为 $(q+2)^2I^{(p-2)/p}(\int|\nabla\eta|^p)^{2/p}$。若 $I=0$，所求不等式直接成立；若 $I>0$，除以对应正幂并取幂，得到
$$
 \boxed{\int_M a^p\eta^p\,dV_g
            \le C(m,q)\int_M|\nabla\eta|^p\,dV_g,
       \qquad 4\le p<4+2\sqrt{2/m}.}
 \tag{73.3}
$$
常数仅依赖 $m,q$，不依赖截断函数或其支撑半径。

若写 $C_2=[(q+1)\sqrt{C_1}+1]^2$，则由前述计算可取 $C(m,q)=[C_2(q+2)^2]^{p/2}$。所用 Hölder 指数是 $p/(p-2)$ 与 $p/2$；因 $p\ge4$，两个指数均在 $(1,\infty)$ 中。

## 73.3 用体积增长消掉右侧

**定理。** 设上述稳定极小超曲面完备，且存在 $x_0\in M$、常数 $C$ 使 $\operatorname{Vol}_g(B_L(x_0))\le C L^m$ 对所有 $L\ge1$ 成立（$B_L$ 是内在距离球）。若 $2\le m\le5$，则 $F$ 为到某个仿射 $m$ 维平面的等距微分同胚。

**证明。** 由维数范围，可以取 $p>m$ 且 $4\le p<4+2\sqrt{2/m}$：例如 $m\le3$ 时取 $q=0$，$m=4$ 时取 $q=1/4$，$m=5$ 时取 $q=3/5$。令
$$
 \eta_L(x)=\max\{0,\min\{1,\,2-d_g(x,x_0)/L\}\}.
$$
它在 $B_L$ 上为一，在 $B_{2L}$ 外为零，故由 Hopf–Rinow 支撑紧；距离的 $1$-Lipschitz 性给 $|\nabla\eta_L|\le1/L$ 几乎处处。应用 (73.3)，

距离函数在流形上局部 Lipschitz，具有几乎处处存在的弱梯度；截断函数可能在切割集或截断半径处不光滑，而 (73.3) 已允许这种 Lipschitz 测试。其支撑是闭球 $\overline B_{2L}$ 的子集。
$$
 \int_{B_L(x_0)} a^p\,dV_g
       \le C(m,q)L^{-p}\operatorname{Vol}(B_{2L}(x_0))
       \le C' L^{m-p}\longrightarrow0 .
$$
任意固定的距离球最终均包含于 $B_L$ 中。由于被积函数 $a^p$ 连续非负，其在每个这样的球内积分均为零，从而 $a=0$ 处处成立。

此时 $Dn=0$，法向为常向量，$\langle F,n\rangle$ 也为常数，像落在某仿射平面。对于平面内任意一点 $y$，从 $x_0$ 出发取初速度使其 $dF$ 为 $y-F(x_0)$；测地完备保证测地线走够单位时间。由 Gauss 公式及 $A=0$，其环境像为从 $F(x_0)$ 到 $y$ 的直线，故满射到该平面。若两个不同定义域点有相同像，Hopf–Rinow 给连接它们的非零速最短测地线；该线的环境像为非零速直线，不可能两端相同，矛盾。于是 $F$ 也是单射，作为局部等距微分同胚便给所求全局等距。

这里全局平坦性还使用连通性与测地完备性：仿射平面的维数为 $m$，局部满秩使 $dF_{x_0}$ 映到整个该平面的切空间。给定像空间中的任意目标点，可用任意模长的初速度在时间一到达，而不要求该像事先是闭集合。

当 $m\ge6$ 时，容许的 $p$ 不可能大于 $m$，故本章梯度吸收与体积截断的方法不能直接给出相同结论。这不足以判定更高维稳定极小超曲面的存在性或分类。上述证明确实使用完备性和指定的体积增长假设，二者并非一般极小浸入的自动性质。

## 习题

<div data-mb-exercise="ch73-ex01">

**练习 73.1。** 在 $q=0$ 时，(73.2) 直接给出怎样的 $B$ 与 $E$ 的关系？利用它求一个比正文通用常数更简单的 $I\le C E$。

</div>

<div data-mb-exercise="ch73-ex02">

**练习 73.2。** 设 $B_{2L}(x_0)$ 的闭包紧，未必有整体完备性或体积增长假设。写出 (73.3) 对 $\int_{B_L}|A|^p$ 的局部估计，解释它使用了哪一片区域的体积。

</div>

<div data-mb-exercise="ch73-ex03">

**练习 73.3。** 对整数 $m\ge2$，严格判定何时存在满足 (73.3) 取值范围且大于 $m$ 的指数 $p$。核对 $m=5$ 时的一个可用数值，以及 $m\ge6$ 时这条方法失败的原因。

</div>

<div data-mb-exercise="ch73-ex04">

**练习 73.4。** 将体积增长条件改成较弱的：存在 $L_j\to\infty$ 使 $L_j^{-p}\operatorname{Vol}(B_{2L_j}(x_0))\to0$，其中 $p$ 是 (73.3) 允许的某个指数。证明在完备稳定的假设下仍可推出平坦性。若已知的是带重数的外部 Euclidean 球内体积增长，为什么也能控制内在球体积？

</div>

<div data-mb-exercise="ch73-ex05">

**练习 73.5。** 设整张图像 $F(x)=(x,h(x))$（$x\in\mathbb R^m$，$h$ 光滑）为极小超曲面。用向上的单位法向及练习 72.5 证明稳定性；再把单位法向沿竖直方向延拓到环境，在球内的下图区域用散度定理证明图像的外部球内体积为 $O(L^m)$。说明为何本章即可推出 $2\le m\le5$ 的情形 $h$ 为仿射函数。

</div>

[查看本章题解](SOLUTIONS.md#第七十三章)
