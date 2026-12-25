# 第三十二章　进动快到临界前，两座偏心率小岛如何一起消失

只看圆轨道是否稳定，还看不到附近有多少轨道会绕非圆形状摆动。四极相图里原来有两个椭圆型中心，分别对应近心点在九十度和二百七十度附近来回走动。相对论进动逐渐增强时，中心、分界轨和它们之间的能量落差都向圆点收拢；但把它们都称为「振幅变小」会漏掉动力学的差别。本章分别算中心的位置、转折位置、能量差和小摆动频率，再用同一个临界参数看这些量各以什么速度消失。

## 32.1　非圆中心的位置与小振动频率

保持上一章的 $U_\gamma$、$j=G/\Lambda$ 和 $k$。内部轨道指 $|k|<j<1$，既不在平面边界上也不是圆。在此区域 $\partial_g U_\gamma=15(1-j^2)(1-k^2/j^2)\sin(2g)$，所以内部平衡的候选角只有 $0,\pi/2,\pi,3\pi/2$。在 $g=0,\pi$，$\partial_jU_\gamma=12j+\gamma/j^2>0$，不可能驻值。另两条线上，
$$
 U_\gamma=U_0+(1-j^2)(9-15k^2/j^2)-\gamma(j^{-1}-1),\qquad
 \partial_j U_\gamma=-D_\gamma(j),\quad
 D_\gamma(j)=18j-\frac{30k^2}{j^3}-\frac{\gamma}{j^2}.
 \tag{32.1}
$$

**定理 32.1（两个中心和角频率）。** 在 $0<|k|<1$，$\delta=9-15k^2-\gamma/2>0$ 时，恰有两个内部平衡，$g=\pi/2,3\pi/2$，且
$$
 D_\gamma(j_c)=0,\qquad
 \omega_c=\frac{C}{\Lambda}
 \sqrt{30(1-j_c^2)(1-k^2/j_c^2)D_\gamma'(j_c)} .
 \tag{32.2}
$$
$\,\omega_c$ 是在一个中心附近的线性摆动角频率，非圆中心都为严格局部能量极大。若 $\delta\le0$，不存在内部非圆平衡。

**证明。** $D_\gamma'(j)=18+90k^2/j^4+2\gamma/j^3>0$，而 $D_\gamma(|k|)<0$、$D_\gamma(1)=2\delta$。所以根在内部的充要条件为 $\delta>0$，且唯一。相应的 $g$、$G$ 二阶导数分别为 $-30(1-j_c^2)(1-k^2/j_c^2)$、$-D_\gamma'(j_c)/\Lambda^2$。混合导数为零，因为它有 $\sin(2g)$ 因子，故 Hessian 负定。在线性 Hamilton 方程下，频率平方为这两个二阶导数之积再乘 $C^2$，就得到 (32.2)。$\square$

在固定 $k$ 下，增加 $\gamma$ 会减少同一个 $j$ 处的 $D_\gamma(j)$，所以 $j_c$ 增加，中心的偏心率变小。并且 $j_s<j_c$：在分界轨转折 $j_s$ 处，上一章已算得 $\partial_jU_\gamma>0$，即 $D_\gamma(j_s)<0$；而 $D_\gamma$ 在 $j_c$ 才从负变正。因而中心始终比同一能量岛外缘的最大偏心率更接近圆。

## 32.2　把阈值离得多远当成小量

固定 $0<k^2<3/5$，取 $\gamma=\gamma_c(k)-2\delta$，令 $\delta\downarrow0$。记
$$
    M=W_{\gamma_c}'(1)=\frac{27+15k^2}{2}>0 .
$$
由 (31.3) 和 (32.1) 在 $j=1$ 附近的展开，$W_\gamma(1)=\delta$、$D_\gamma(1)=2\delta$，且 $D_{\gamma_c}'(1)=4M$。两根靠近一，导数在临界仍非零，于是
$$
 \begin{aligned}
  1-j_s &=\frac{\delta}{M}+O(\delta^2),&
       e_{\max}^2 &=\frac{2\delta}{M}+O(\delta^2),\\
  1-j_c &=\frac{\delta}{2M}+O(\delta^2),&
       e_c^2 &=\frac{\delta}{M}+O(\delta^2).
 \end{aligned}
 \tag{32.3}
$$
所以两个偏心率都按 $\sqrt\delta$ 消失，但它们并没有变成同一个：中心偏心率与分界转折偏心率的比趋于 $1/\sqrt2$。这是固定 $k$ 的临界渐近，不涉及 $k$、外伴星的偏心或其他进动参数同时逼近退化点的情形。

从圆鞍点到非圆中心的**无量纲**能量差也可独立算。令 $\xi=1-j$，在 $g=\pi/2$ 的线上积分 $\partial_j U_\gamma=-D_\gamma(j)$ 得
$$
 U_\gamma(1-\xi,\pi/2;k)-U_0
    =2\delta\,\xi-2M\xi^2+O(\delta\xi^2+\xi^3).
$$
代入 $\xi=1-j_c$ 给 $U_\gamma(j_c,\pi/2;k)-U_0=\delta^2/(2M)+O(\delta^3)$。尺寸是 $\sqrt\delta$ 量级，不代表越过分界所对应的能量差也是同一量级。

## 32.3　摆动越来越慢，圆点的离开也越来越慢

圆鞍点的正线性增长率记为 $\lambda_s$，上一章给 $\lambda_s^2=4(C/\Lambda)^2(6+\gamma/2)\delta$。将 (32.3) 代入 (32.2)，并用 $D'_{\gamma_c}(1)=4M$，得
$$
 \begin{aligned}
 \omega_c^2&=(C/\Lambda)^2\bigl[120(1-k^2)\delta+O(\delta^2)\bigr],\\
 \lambda_s^2&=(C/\Lambda)^2\bigl[60(1-k^2)\delta+O(\delta^2)\bigr].
 \end{aligned}
 \tag{32.4}
$$
两者以同样的 $\sqrt\delta$ 量级趋零，却对应不同的量：一个是邻近椭圆中心的小角振动，另一个是邻近鞍点时沿不稳定方向最初的指数增长。两者的比 $\omega_c/\lambda_s\to\sqrt2$，不能拿一种速率直接当作完整 Lidov–Kozai 周期的倒数。特别地，靠近分界轨时要算完整周期，还会受到轨道长时间贴近鞍点的影响。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　用零进动的旧答案验中心。** 将 (32.1) 乘以 $j^3$ 写成多项式条件，并在 $\gamma=0$ 时求 $j_c$。把它换成第三十章的 $\nu=j^2$，与旧的中心及分界转折比较。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　两个中心如何随进动缩回去。** 对内部根 $D_\gamma(j_c)=0$ 求 $d j_c/d\gamma$ 并定符号。再从 $j_s$ 的转折关系和 $D_\gamma$ 的单调性比较 $j_c$ 与 $j_s$。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　圆点附近分界轨朝哪边离开。** 在 $\delta>0$ 时，从上一章的分界轨角公式令 $j\uparrow1$，求 $\sin^2 g_{\rm dep}$；再令 $\delta\downarrow0$，找出 $g_{\rm dep}$ 与最近的 $\pi/2$ 或 $3\pi/2$ 的角距离首项。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　为什么两个小时间尺度有 $\sqrt2$ 的比。** 用 (32.2) 与 (32.3) 推导 $\omega_c/\lambda_s$ 的极限。若以 $2\pi/\omega_c$ 为定点的小摆动周期，和 $\lambda_s^{-1}$ 比较会多出什么因子？

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　能量岛的高度是二阶小量。** 从 (32.1) 在 $j=1,\gamma=\gamma_c-2\delta$ 附近展开 $D_\gamma$，积分并利用 $1-j_c$ 的首项求中心能量比鞍点高多少。若要变成物理约化 Hamilton 能量，需怎样换算？

</div>

[查看习题解答](SOLUTIONS.md#第三十二章)
