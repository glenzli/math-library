# 第三十八章　离开赤道后，光线为什么仍能贴着同一个半径转

在 Schwarzschild 时空，光子的临界圆轨道可以转到任意一个过中心的平面；有自旋的 Kerr 时空不再具有这种自由度。只看赤道，会找到两个方向各自的光环，却还漏掉一整族半径恒定、纬度不停变化的光线。本章从零测地线的 Hamilton–Jacobi 方程拆出径向和纬向两部分，解出这族轨道的参数，最后核对它们为何能停在一个半径上却不能抵抗径向扰动。

## 38.1　轴对称给两个守恒量，分离再给一个

采用第三十六章的 Boyer–Lindquist 坐标和 $G=c=1$，取次极端 Kerr 黑洞 $M>0$、$0<a<M$，并限制到外视界
$$
 r_+=M+\sqrt{M^2-a^2},\qquad
 \Sigma=r^2+a^2\cos^2\vartheta,\qquad
 \Delta=r^2-2Mr+a^2
$$
之外。在远处连接到未来指定方向的零测地线上，取正能量 $E=-p_t>0$ 与轴向角动量 $L_z=p_\varphi$。由 Kerr 度规的逆矩阵，零 Hamiltonian $H=g^{\mu\nu}p_\mu p_\nu/2$ 满足
$$
 2\Sigma H=\Delta p_r^2+p_\vartheta^2
    -\frac{\big[(r^2+a^2)E-a L_z\big]^2}{\Delta}
    +\left(\frac{L_z}{\sin\vartheta}-a E\sin\vartheta\right)^2 .
 \tag{38.1}
$$
这一配方可以直接核对：$E L_z$ 的交叉项在径向与角向相加后给 $4aMr\,E L_z/\Delta$，恰来自逆度规的 $t\varphi$ 项。坐标在轴上有极角奇性，公式在 $0<\vartheta<\pi$ 写下，轴上的结论须换坐标或取正则极限。

取作用量 $-Et+L_z\varphi+S_r(r)+S_\vartheta(\vartheta)$，(38.1) 表明可以把纯角向部分设成常数 $\mathcal K$。也可直接看函数
$$
 \mathcal K=p_\vartheta^2+
       \left(\frac{L_z}{\sin\vartheta}-a E\sin\vartheta\right)^2
$$
与 $2\Sigma H$ 的 Poisson 括号为零：径向项不含 $(\vartheta,p_\vartheta)$，其余共同变量 $E,L_z$ 又来自循环坐标。这保证在 $H=0$ 上它也与 $H$ 的流相容。约定 Carter 常数 $Q=\mathcal K-(L_z-aE)^2$，并记
$$
 \xi=L_z/E,\qquad \eta=Q/E^2,\qquad B=(\xi-a)^2+\eta .
$$
引入参数 $\tau$，使 $d\tau/d\lambda=E/\Sigma$，其中 $\lambda$ 为仿射参数。在零测地线上，从 (38.1) 和 $p_r=\Sigma(dr/d\lambda)/\Delta$ 得
$$
 \begin{aligned}
 (dr/d\tau)^2&=\mathcal R(r)=
      (r^2+a^2-a\xi)^2-\Delta B,\\
 (d\vartheta/d\tau)^2&=\Theta(\vartheta)=
      \eta+a^2\cos^2\vartheta-\xi^2\cot^2\vartheta .
 \end{aligned}
 \tag{38.2}
$$
$B$ 非负，因为它等于 $\mathcal K/E^2$。但 $Q$ 和 $B$ 不是同一个量；判断某个纬度是否能到达还要查 $\Theta\ge0$。

## 38.2　恒半径轨道是径向势的双根

**命题 38.1（外部球形光线的参数）。** 若零测地线留在某个半径 $r_0>r_+$，则其常数须满足
$$
 \begin{aligned}
 \xi(r_0)&=\frac{r_0^2(r_0-3M)+a^2(r_0+M)}{a(M-r_0)},\\
 \eta(r_0)&=\frac{r_0^3[4Ma^2-r_0(r_0-3M)^2]}{a^2(r_0-M)^2}.
 \end{aligned}
 \tag{38.3}
$$
反过来，若这些参数存在允许的纬向运动，则可取相应的恒半径解；仅让径向等式成立还不能保证角向可行。

**证明。** 恒半径要求 $\mathcal R=\mathcal R'=0$，后一个条件来自径向 Hamilton 方程（若只是一个普通单根，光线会在此转向而非一直停留）。记 $A=r_0^2+a^2-a\xi$。两式分别给
$$
 A^2=\Delta(r_0) B,\qquad 4r_0 A=\Delta'(r_0)B .
$$
若 $A=0$，则 $\Delta(r_0)>0$ 给 $B=0$。根据 (38.1) 的角项，$B=0$ 迫使 $p_\vartheta=0$、$\xi=a\sin^2\vartheta\le a$，导致 $A\ge r_0^2>0$，矛盾。因此
$$
 A=\frac{2r_0\Delta(r_0)}{r_0-M},\qquad
 B=\frac{4r_0^2\Delta(r_0)}{(r_0-M)^2}.
 \tag{38.4}
$$
由 $\eta=B-(\xi-a)^2$ 与 $a\xi=r_0^2+a^2-A$ 化简即得 (38.3)。在径向两条件已满足时，取 $r=r_0,p_r=0$ 给径向平衡，角向由其一维方程迈步；角向可行才能给实零测地线。$\square$

球形轨道的「球形」指 Boyer–Lindquist 的 $r$ 为常数，不是说光线走过一个完整的圆，也不等于几何上半径为 $r$ 的欧氏球。当轨道留在赤道，$\eta=0$ 且 $\vartheta=\pi/2$，复原顺、逆自旋的两支临界光环。关于这族轨道的角向分类及例子，参见 [Teo 的研究](https://phyweb.physics.nus.edu.sg/~phyteoe/kerr/paper.pdf)。

## 38.3　每一条外部球形光线都径向不稳定

**命题 38.2（双根的正二阶导）。** 取 (38.3) 的一条物理外部球形轨道，并固定其 $\xi,\eta$，则
$$
 \mathcal R''(r_0)=8r_0\left[r_0-M+
                       \frac{M(M^2-a^2)}{(r_0-M)^2}\right]>0 .
 \tag{38.5}
$$
同时，对一切 $r>r_0$，$\mathcal R(r)>0$。

**证明。** 两次求导得 $\mathcal R''(r_0)=4A+8r_0^2-2B$，把 (38.4) 代入后化简即为 (38.5)。因为 $r_0>r_+>M$ 且 $|a|<M$，括号内两项均正。固定常数时，$\mathcal R$ 在根附近等于 $\tfrac12\mathcal R''(r_0)(r-r_0)^2+O((r-r_0)^3)$。平方根随小偏差的绝对值线性增长；径向方程有向离开轨道的指数分支（其线性率是 $\sqrt{\mathcal R''(r_0)/2}$，在 $\tau$ 中），而不是满足一个恢复力的振子。

此外 $\mathcal R$ 是首项 $r^4$ 且不含三次项的四次式，双根分解必形如
$$
 \mathcal R(r)=(r-r_0)^2\big(r^2+2r_0r+d\big).
 \tag{38.6}
$$
二次因子在 $r_0$ 处值为 $\mathcal R''(r_0)/2>0$，在 $r\ge r_0$ 上严格增加，故根以外的向外路径没有另一道径向禁区。$\square$

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1　负的径向平方与正的角向平方。** 展开 (38.1) 的两个平方，分别给 $E^2,E L_z,L_z^2$ 的系数，理解为何两个方向可以分开。

</div>

<div data-mb-exercise="ch38-ex02">

**38.2　不能把零除掉，但也不能留下伪分支。** 从非负的 $B$ 和纬向运动条件严格排除 $A=0$ 的双根分支；再由剩下的支推导 (38.4)。

</div>

<div data-mb-exercise="ch38-ex03">

**38.3　把径向不稳定的尺度写明。** 由 (38.4) 独立化出 (38.5)，并给出一条沿径向离开球形轨道的小扰动在 $\tau$ 中的领先指数率。

</div>

<div data-mb-exercise="ch38-ex04">

**38.4　赤道两条光环从哪两个根来。** 令 $\eta=0$，求半径方程。对 $0<a/M\ll1$，把外部两根展开到 $a$ 的一阶，并用 $\xi$ 的符号区分顺、逆自旋。

</div>

<div data-mb-exercise="ch38-ex05">

**38.5　双根以外还能成第三道障碍吗。** 给出 (38.6) 中 $d$ 的表达式。利用 $\mathcal R(r_+)\ge0$ 及二次因子的单调性，说明 $\mathcal R$ 在 $r_+<r<r_0$ 的符号。

</div>

[查看习题解答](SOLUTIONS.md#第三十八章)
