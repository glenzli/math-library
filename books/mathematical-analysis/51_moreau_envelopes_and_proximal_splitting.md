# 第五十一章　Moreau 包络：把一个角点磨平，同时记住原函数的斜率

对一个有尖角的凸函数，不必先猜一条光滑曲线去填充尖角。一个更直接的做法，是让每个点向旁边寻找较低的函数值，同时按移动距离的平方付费。最终的最小费用形成一条光滑曲线；移动前后两个点的差，则保存了原函数在新的位置上选中的那条支撑斜率。本章分析这两个量如何同时由原函数与共轭函数读出。

## 51.1 近端点、包络和选出的斜率

设 $f$ 在全实线上有限且凸，$\lambda>0$。定义
$$
 P_\lambda f(x)=\mathop{\mathrm{arg\,min}}_{y\in\mathbb R}
       \left(f(y)+\frac{(y-x)^2}{2\lambda}\right),\qquad
 E_\lambda f(x)=\min_{y\in\mathbb R}
       \left(f(y)+\frac{(y-x)^2}{2\lambda}\right).
 \tag{51.1}
$$
后一函数称为 **Moreau 包络**，前者是相应的近端点。因为 $f$ 有全局仿射下界，加入正二次项后目标趋于无穷，且严格凸，所以最小点存在且唯一。取 $p=P_\lambda f(x)$，由支撑斜率判据，最重要的等价式为
$$
                 p=P_\lambda f(x)
       \quad\Longleftrightarrow\quad
                 \frac{x-p}{\lambda}\in\partial f(p).
 \tag{51.2}
$$
确实，二次项的斜率是 $(p-x)/\lambda$，加到 $f$ 的左右斜率区间后，最小点的判据正是零落在新区间。

对 $p=P_\lambda f(x)$、$q=P_\lambda f(y)$，对式（51.2）的两个支撑斜率使用单调性，得到
$$
                       (x-y)(p-q)\ge(p-q)^2 .
 \tag{51.3}
$$
若 $x\ge y$，则 $0\le p-q\le x-y$。故近端点 $P_\lambda f$ 与残差 $x-P_\lambda f(x)$ 都非减，且都是 $1$-Lipschitz。这比只说近端点不会把距离拉长更有用：稍后需要控制的正是残差。

## 51.2 包络怎样变光滑，又怎样逼近原函数

**定理 51.1（包络的导数）。** $E_\lambda f$ 有限且凸，在每点可微，且
$$
                 (E_\lambda f)'(x)=\frac{x-P_\lambda f(x)}{\lambda}.
 \tag{51.4}
$$
导数的 Lipschitz 常数至多为 $1/\lambda$。若 $s\in\partial f(x)$，还有
$$
            0\le f(x)-E_\lambda f(x)\le\frac{\lambda s^2}{2}.
 \tag{51.5}
$$
因此 $\lambda\downarrow0$ 时包络逐点单调上升到原函数。

**证明。** 对两个输入，用各自最小点的凸组合作为组合输入的候选；由 $f$ 的凸性与平方项的联合凸性，得包络凸。再用 $p=P_\lambda f(x)$ 作 $x+h$ 处的候选，得
$$
 E_\lambda f(x+h)-E_\lambda f(x)
       \le \frac{x-p}{\lambda}h+\frac{h^2}{2\lambda}.
$$
反过来用 $p_h=P_\lambda f(x+h)$ 在 $x$ 处作候选，得
$$
 E_\lambda f(x+h)-E_\lambda f(x)
       \ge \frac{x+h-p_h}{\lambda}h-\frac{h^2}{2\lambda}.
$$
因 $p_h\to p$，两侧在除以 $h$ 后（负 $h$ 时反向）夹出同一个导数；Lipschitz 常数由残差的性质得到。

式（51.5）的左侧由取候选 $y=x$ 立即得到。对右侧，用 $f(y)\ge f(x)+s(y-x)$；在线性下界上加二次项并取最小值，得到 $E_\lambda f(x)\ge f(x)-\lambda s^2/2$。减小 $\lambda$ 会抬高每个候选的二次罚项，故最小值随之不减。再由式（51.5）得到极限。

## 51.3 共轭中的精确二次项和 Moreau 分解

沿用 [上一章](50_fenchel_conjugates_and_strong_convexity.md) 的共轭记法。交换两个上确界并写 $z=x-y$，有
$$
 \begin{aligned}
 (E_\lambda f)^*(s)
   &=\sup_{x,y}\bigl(sx-f(y)-(y-x)^2/(2\lambda)\bigr)\\
   &=\sup_y(sy-f(y))+\sup_z(sz-z^2/(2\lambda))
     =f^*(s)+\lambda s^2/2 .
 \end{aligned}
 \tag{51.6}
$$
所以在原问题里做二次近端最小化，等于在共轭问题里直接添上二次项。这两个操作不要混在一起。

还可恢复近端点的分解。给 $x$，令 $p=P_\lambda f(x)$、$s=(x-p)/\lambda$。由式（51.2）和 Fenchel–Young 等号，
$$
                 f^*(s')\ge s'p-f(p)=f^*(s)+p(s'-s).
$$
因此 $p$ 同时是 $f^*$ 在 $s$ 的支撑斜率。对函数 $s'\mapsto f^*(s')+\frac{\lambda}{2}(s'-x/\lambda)^2$，与在 $s$ 的值作差，支撑下界的线性项正好由 $p+\lambda(s-x/\lambda)=0$ 消掉，剩下至少为 $\lambda(s'-s)^2/2$。所以其唯一最小点是 $s$，即
$$
                    x=P_\lambda f(x)+\lambda P_{1/\lambda} f^*(x/\lambda).
 \tag{51.7}
$$
即使 $f^*$ 在部分实轴取无穷，该近端点也由上述证明确实存在。式（51.7）里参数取倒数，并把输入同时缩放；忘掉任一项都会得到不同的式子。

## 习题

<div data-mb-exercise="ch51-ex01">

**51.1** 对 $f(x)=|x|$，求 $P_\lambda f(x)$ 与 $E_\lambda f(x)$。在 $|x|=\lambda$ 时核对左右的包络导数是否接得上。

</div>

<div data-mb-exercise="ch51-ex02">

**51.2** 对 $f(x)=m x^2/2$、$m>0$，直接最小化式（51.1），求近端点和包络。包络导数的 Lipschitz 常数是多少？当 $m\to\infty$，它怎样接近定理的上界？

</div>

<div data-mb-exercise="ch51-ex03">

**51.3** 对仿射函数 $f(x)=bx+c$，求近端点与包络；再检查式（51.5）的上界是否可以取等。

</div>

<div data-mb-exercise="ch51-ex04">

**51.4** 令 $f(x)=\max(0,x)$。用式（51.2）求 $P_\lambda f(x)$。已知共轭在 $[0,1]$ 上为零、其他地方为无穷，用投影直接计算 $P_{1/\lambda}f^*(x/\lambda)$，并核对式（51.7）。

</div>

<div data-mb-exercise="ch51-ex05">

**51.5** 回到第 1 题，令 $\lambda\downarrow0$，让观测位置也随之移动为 $x=c\lambda$（$c$ 固定）。说明包络导数的极限如何依赖 $c$。同一角点出现多个这样的极限，和包络逐点趋于原函数矛盾吗？

</div>

[本章习题解答](SOLUTIONS.md#第五十一章)
