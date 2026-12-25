# 第三十章　两个方向的回复力不完全一样，摆面还会匀速转吗

理想傅科摆把两个水平恢复频率设成一样，因而可以精确地把一只快椭圆乘上慢旋转。真实的支撑若偏爱某一个方向，两列快振动原来就有频差，和地球转动的差别会混在同一个观测里。此时只从拍频推纬度，哪怕读数很准也可能用错模型。本章在两个固定主轴上保留不同的线性刚度，导出精确频率裂分，并跟踪各模态从近圆运动变成近直线运动的尺度，说明为什么普通匀速摆面只属于理想的各向同性情形。

## 30.1　刚度差与速度项写在同一张矩阵里

沿用[第二十九章](29_linear_foucault_pendulum_and_rotating_ellipse.md)的平面、$f$ 和时间约定，在两个有向正交主轴上设独立恢复频率 $\omega_x,\omega_y>0$：
$$
 \ddot x-2f\dot y+\omega_x^2 x=0,\qquad
 \ddot y+2f\dot x+\omega_y^2 y=0 .
 \tag{30.1}
$$
刚度差在地板上固定，并不随摆线转动。取 $e^{-i\omega t}$ 的振动，复幅度 $(X,Y)$ 满足
$$
  \begin{pmatrix}
   \omega_x^2-\omega^2 & 2if\omega\\
   -2if\omega & \omega_y^2-\omega^2
  \end{pmatrix}
  \binom X Y=0 .
 \tag{30.2}
$$
记 $C=(\omega_x^2+\omega_y^2)/2$、$\Delta=(\omega_x^2-\omega_y^2)/2$，解行列式为零的二次方程，得
$$
        \omega_\pm^2=C+2f^2
              \pm\sqrt{\Delta^2+4f^2C+4f^4}.
 \tag{30.3}
$$
两根之积为 $\omega_x^2\omega_y^2>0$、和为正，且都是实数，故对应的两正频率存在。除 $f=0,\omega_x=\omega_y$ 外它们不同。取正根之后，裂分可不碰内层的平方根而写成
$$
       (\omega_+-\omega_-)^2=(\omega_x-\omega_y)^2+4f^2 .
 \tag{30.4}
$$
这是因为正频率之积为 $\omega_x\omega_y$。可见刚度差与匀转项不是简单带符号相加，而是在裂分平方里同向加大。若事先知道两轴一样，才可把所测频差的绝对值直接除以二作 $|f|$。

## 30.2　极化方式也会变，不只是转得快一点

若 $f\ne0$，(30.2) 中 $X$ 不可为零，否则第一行会使 $Y$ 也为零。因此可取 $X$ 实正，另一个幅度为
$$
  Y=i R_\pm X,\qquad
  R_\pm=\frac{\omega_x^2-\omega_\pm^2}{2f\omega_\pm}.
 \tag{30.5}
$$
这是一只轴平行椭圆，$|R_\pm|$ 给两个方向的半轴比，符号则区分固定坐标中的绕向。将 $\omega^2=\omega_x^2$ 代入行列式，得到 $-4f^2\omega_x^2<0$，说明它在两个根中间，故 $R_+$ 与 $R_-$ 符号相反。各向同性时二者幅度比均为一；若 $f=0$ 又两轴异频，固有模态沿单一主轴，是直线振动。

可以用一个清楚的尺度把两种状态接起来。固定 $\omega_0=\sqrt C>0$，设
$$
      \delta=\Delta/(2\omega_0)=\epsilon D,\qquad f=\epsilon F,
      \qquad F\ne0,\quad \epsilon\downarrow0 .
$$
由 (30.3) 展开，
$$
      \omega_\pm=\omega_0\pm\epsilon\sqrt{D^2+F^2}+O(\epsilon^2),
       \qquad R_\pm\longrightarrow
                  \frac{D\mp\sqrt{D^2+F^2}}{F}.
 \tag{30.6}
$$
第一式来自 $\omega_\pm^2=\omega_0^2\pm2\omega_0\epsilon\sqrt{D^2+F^2}+O(\epsilon^2)$，再取正平方根；第二式代回 (30.5)。当 $|D|\ll|F|$，两个半轴比接近一，较像反向圆；当 $|D|\gg|F|$，一个比很小、另一个很大，较像两条不同主轴上的直线。各向异性时一般叠加的是两只不同的椭圆模态，不能把 (29.3) 的刚性慢转描述原样搬来。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　检查行列式里的负号。** 从 (30.1) 代入复指数，逐项求 (30.2) 的两个非对角元，再写出以 $\omega^2$ 为变量的二次方程。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　纯刚度差也会留下频差。** 若 $f=0$ 且 $\omega_x\ne\omega_y$，求两个正频率和各自的振动方向，并用 (30.4) 交叉核对。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　只测了一条拍频。** 若测得 $\omega_+-\omega_-=d>0$，并另知 $|\omega_x-\omega_y|=b\le d$，求 $|f|$。若不知道 $b$，能否只由 $d$ 唯一确定 $|f|$？

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　两种机制同阶。** 在 (30.6) 取 $D=F>0$，求两个极化比的极限，判断它们是不是等幅圆。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　换半球，哪些读数只变方向。** 视 $\omega_x,\omega_y$ 不变，把 $f\mapsto-f$。比较正频率和 (30.5) 的符号，说明如果只记录频率为什么不能判定旋转方向。

</div>

[查看本章题解](SOLUTIONS.md#第三十章)
