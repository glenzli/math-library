# 第二十八章　低频振动到底有多少，能不能看出晶格不是连续介质

如果只关心特别慢的振动，常把晶格看成一块连续材料。这样看，频率低于某个小值的模态，就是波数空间里落在一个小椭球内的那些格点。晶格的色散关系却不是一条直线，椭球边界只给首项，后面的模态数会有可计算的偏差。本章不用在不规则的等频曲面上近似量面积，而是把正弦色散换成一个精确的球，再看坐标变换给球内体积加了多少权重。这会给下一章的低温比热同时留下首项和第一项晶格修正。

## 28.1　每格模式的分布是 Brillouin 体积

在 $\mathbb Z^d$ 上取单标量位移，每格质量归一，各坐标最近邻的弹簧参数为 $c_j^2>0$，另有钉扎平方频率 $\Delta^2\ge0$。位移 $u_x$ 满足
$$
  \ddot u_x+\Delta^2u_x
    =\sum_{j=1}^d c_j^2(u_{x+e_j}-2u_x+u_{x-e_j}) .
$$
周期相位 $\theta_j\in[-\pi,\pi]$ 为无量纲，试代 $u_x(t)=e^{i x\cdot\theta-i\omega t}$，得色散
$$
 \omega_\Delta(\theta)^2
    =\Delta^2+4\sum_{j=1}^d c_j^2\sin^2(\theta_j/2).
 \tag{28.1}
$$
若用格距作为单位，$c_j$ 是沿该轴的声学斜率；取其他长度单位时还要乘相应格距。有限 $N^d$ 周期格子的相位在 $2\pi/N$ 的网格上，恰好每格有一个标量模式。复 Fourier 坐标中一对共轭模式对应两个实自由度，不应把它们再合计除以二。

定义每格累计频率分布
$$
 F_\Delta(\Omega)=\frac{1}{(2\pi)^d}
 \operatorname{Vol}\{\theta\in[-\pi,\pi]^d:\omega_\Delta(\theta)\le\Omega\}.
 \tag{28.2}
$$
它是把均匀相位推到频率上的分布；有限网格的模式计数在该分布的连续点由 Riemann 和收敛到它。特别地，在下面的低频区域，等频界面零测，故连续性没有问题。若 $\Delta=0$，均匀位移的零频模在有限盒里需要单独处理，取每格计数的无限体积极限时其权重为零。

## 28.2　把正弦色散精确展开，先变球再数

定义 $v_d=\operatorname{Vol}(\{y\in\mathbb R^d:|y|\le1\})$、$c_\Pi=\prod_{j=1}^d c_j$、$A_d=d\,v_d/((2\pi)^d c_\Pi)$。在各轴变换
$$
 p_j=2c_j\sin(\theta_j/2),\qquad
 d\theta=\frac{dp}{c_\Pi}
          \prod_{j=1}^d\left(1-\frac{p_j^2}{4c_j^2}\right)^{-1/2}
 \tag{28.3}
$$
把开 Brillouin 盒映到 $|p_j|<2c_j$ 的盒内（忽略零测边）。无钉扎时 $\omega_0=|p|$，因此只要 $\Omega<2\min_j c_j$，(28.2) 的积分域就精确成为半径 $\Omega$ 的球。

**定理 28.1（声学态密度的头两项）。** 对上述无钉扎标量晶格，当 $\Omega\downarrow0$，
$$
 \begin{aligned}
 F_0(\Omega)
 &=\frac{A_d}{d}\Omega^d
  \left[1+\frac{\Omega^2}{8(d+2)}\sum_{j=1}^d c_j^{-2}
            +O(\Omega^4)\right],\\
 g_0(\Omega)&=F_0'(\Omega)
 =A_d\Omega^{d-1}
  \left[1+\frac{\Omega^2}{8d}\sum_{j=1}^d c_j^{-2}
            +O(\Omega^4)\right].
 \end{aligned}
 \tag{28.4}
$$

**证明。** 在原点附近，(28.3) 中的乘积展开为
$$
       1+\frac18\sum_j c_j^{-2}p_j^2+O(|p|^4).
$$
半径 $\Omega$ 的球中，由旋转对称和径向积分，
$\int_{|p|\le\Omega}p_j^2\,dp=v_d\Omega^{d+2}/(d+2)$；将展开式在球内积分得 $F_0$。为求 $g_0$，直接对可动球边界作径向积分，不对未知的 $O(\Omega^4)$ 项盲目求导。标准单位球面 $S^{d-1}$ 的面积是 $d v_d$，其任一坐标平方的平均为 $1/d$。球面上取 $p=\Omega n$ 将展开项平均，乘上 $\Omega^{d-1}$，就得到第二式。在 $d=1$ 时球面为两点，公式同样成立。$\square$

首项只读 $c_\Pi$，所以只看最低频的模态数，不能把各个方向的斜率逐一反推出。第二项还读到 $\sum c_j^{-2}$，即便首项一致，也能看出一部分各向异性。它的正号来自在固定 $p$ 下的 Jacobian：正弦色散比切线慢一点，把更多相位推进了同一个低频球。

## 28.3　加上钉扎，原点的工作改到频带下缘

若 $\Delta>0$，则 $\omega_\Delta=(\Delta^2+\omega_0^2)^{1/2}$。因此 $\Omega<\Delta$ 时无模式，而对 $\Omega>\Delta$、
$$
 F_\Delta(\Omega)=F_0\!\left(\sqrt{\Omega^2-\Delta^2}\right),\qquad
 g_\Delta(\Omega)=
 \frac{\Omega}{\sqrt{\Omega^2-\Delta^2}}\,
 g_0\!\left(\sqrt{\Omega^2-\Delta^2}\right).
 \tag{28.5}
$$
所以刚越过带隙时
$$
 g_\Delta(\Delta+E)\sim A_d\,\Delta(2\Delta E)^{(d-2)/2}
       \qquad (E\downarrow0,\ \Delta>0\text{ 固定}).
$$
这里的开方来自带底在相位空间中的二次曲率。与第十一章中频鞍点带来的对数尖峰不同，这些低频或带底展式只使用一个最小点附近的体积；它们会决定不同温度区间的量子热容。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1　一维可以不近似地数。** 取 $d=1,\Delta=0,c_1=c$，对 $0<\Omega<2c$ 先求 $F_0(\Omega)$，再求精确 $g_0(\Omega)$。将 $g_0$ 在低频展开，核对 (28.4) 的系数。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2　方格的两个低频系数。** 在 $d=2$ 且 $c_1=c_2=c$ 时，写出 $F_0$ 和 $g_0$ 的前两项。为什么 $F_0$ 括号内的相对修正与 $g_0$ 括号内的相对修正差一倍？

</div>

<div data-mb-exercise="ch28-ex03">

**28.3　首项一样，晶格修正不一样。** 比较二维速度尺度 $(c,c)$ 与 $(2c,c/2)$。证明二者的 $g_0$ 首项相同，求其 $\Omega^2$ 相对修正之比。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4　钉扎带底在不同维数的三种形状。** 从 (28.5) 写出 $d=1,2,3$ 且 $\Delta>0$ 时，$g_\Delta(\Delta+E)$ 的领先量及其系数，并说明何时发散、何时趋向有限正数、何时趋零。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5　一个有限周期盒子的第一条声学频率。** 对 $N\ge3$、$\Delta=0$ 的边长 $N$ 的周期盒，忽略零频模，求最低正频率和重数。比较这个离散最小值与无限体积极限的低频分布。

</div>

[查看习题解答](SOLUTIONS.md#第二十八章)
