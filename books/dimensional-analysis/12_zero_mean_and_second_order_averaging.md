# 第十二章　一阶平均为零，长时间里为什么仍会漂移

一个周期里先向左拉再向右拉，按同样的力拉同样久，好像应该回到原处。如果力还取决于当前位置，后半段经过的地方就已经变了，两次作用可能并不抵消。第十一章的一阶平均把这样的零均值振荡全部删去，在较短的慢时间上没有问题；要看更长时间，就必须追踪「先前的微小位移怎样改变后来的速度」。这一项可以从一个接近恒等的坐标变换里精确读出来，它既给出新的时间尺度，也说明平均结果为什么取决于快作用的次序。

## 12.1 先把可逆的快速摆动分离出去

设 $f(t,x)$ 对时间 $t$ 连续、为 $T$ 周期，状态 $x\in\mathbb R^n$；假设 $f$ 对 $x$ 有至二阶的联合连续导数，且 $f,D_xf,D_x^2f$ 全局一致有界。方程与零均值条件是
$$
\dot x_\epsilon=\epsilon f(t,x_\epsilon),\qquad
\frac{1}{T}\int_0^T f(t,y)\,dt=0\quad \text{对每个 }y.
$$
本章取 $\epsilon>0$，写 $P(t,y)=\int_0^t f(s,y)\,ds$；$P$ 是周期函数，$P(0,y)=0$，且 $P,D_yP$ 一致有界。定义
$$
g(t,y)=D_y f(t,y)P(t,y),\qquad
\overline g(y)=\frac1T\int_0^T g(t,y)\,dt .
$$

**命题 12.1（近恒等坐标的精确换元）。** 当 $\epsilon\|D_yP\|_\infty\le 1/2$ 时，逐时刻的 $x=y+\epsilon P(t,y)$ 全局可逆。若 $x_\epsilon$ 是原方程解，其新坐标满足
$$
\dot y_\epsilon=\epsilon^2 g(t,y_\epsilon)+\epsilon^3 R_\epsilon(t,y_\epsilon),
$$
其中 $R_\epsilon$ 有与足够小的 $\epsilon$ 无关的一致界，且 $y_\epsilon(0)=x_\epsilon(0)$。

**证明。** 给定 $t,x$，映射 $y\mapsto x-\epsilon P(t,y)$ 的 Lipschitz 常数不超过 $1/2$。由压缩映射原理，它有唯一不动点；Jacobi 矩阵 $I+\epsilon D_yP$ 可逆，逆的范数不超过 $2$，所以逆映射随 $t,x$ 连续可微。求导时显式的时间项为 $\epsilon f(t,y_\epsilon)$，恰好消去原方程右端的首阶：
$$
(I+\epsilon D_yP)\dot y_\epsilon
=\epsilon\big[f(t,y_\epsilon+\epsilon P)-f(t,y_\epsilon)\big].
$$
右端由二阶 Taylor 余项给 $\epsilon^2D_yf\,P+O(\epsilon^3)$，常数与时空位置无关。再用 $(I+\epsilon D_yP)^{-1}-I=-\epsilon(I+\epsilon D_yP)^{-1}D_yP$，得到所述形式；原函数在零时刻为零保证初值相同。

## 12.2 $\epsilon^{-2}$ 尺度的一致比较

**定理 12.2（零均值系统的二阶平均）。** 若 $z_\epsilon$ 由
$$
\dot z_\epsilon=\epsilon^2\overline g(z_\epsilon),\qquad
z_\epsilon(0)=x_\epsilon(0)
$$
定义，那么对每个固定 $L>0$，存在常数 $C_L$ 使
$$
\sup_{0\le t\le L\epsilon^{-2}}
\|x_\epsilon(t)-z_\epsilon(t)\|\le C_L\epsilon
$$
对充分小的 $\epsilon>0$ 成立。原方程和平均方程均在所给区间内存在且唯一。

**证明。** $f$ 和 $\overline g$ 有界且全局 Lipschitz，所需存在唯一性由通常的常微分方程定理给出。令
$$
Q(t,y)=\int_0^t\big(g(s,y)-\overline g(y)\big)\,ds .
$$
因被积函数零均值，而 $g$ 及其对状态的导数有界，$Q$ 与 $D_yQ$ 都有界。沿 $y_\epsilon$ 用链式法则得
$$
\int_0^t (g(s,y_\epsilon(s))-\overline g(y_\epsilon(s)))\,ds
=Q(t,y_\epsilon(t))-Q(0,y_\epsilon(0))
-\int_0^t D_yQ(s,y_\epsilon(s))\dot y_\epsilon(s)\,ds .
$$
由命题 12.1，$\|\dot y_\epsilon\|=O(\epsilon^2)$，故右端是 $O(1+\epsilon^2t)$。把平均方程与积分后的新坐标方程相减，$e(t)=\|y_\epsilon(t)-z_\epsilon(t)\|$ 满足
$$
e(t)\le C\epsilon^2(1+\epsilon^2t)+C\epsilon^3t
+\epsilon^2\operatorname{Lip}(\overline g)\int_0^t e(s)\,ds .
$$
对 $t\le L\epsilon^{-2}$，前两项合计 $O_L(\epsilon)$，Gronwall 因子也只依赖 $L$。最后 $\|x_\epsilon-y_\epsilon\|\le\epsilon\|P\|_\infty$，便得到结论。它不保证在任意长时间内误差仍小。

## 12.3 两个分量交替作用，会留下怎样的位移

**例 12.3（括号给出的二阶漂移）。** 若 $f(t,y)=a(y)\cos t+b(y)\sin t$，其中 $a,b$ 满足所需有界条件，则
$$
\overline g(y)=\frac12\big((D_yb)a-(D_ya)b\big)(y).
$$
确实，$P=a\sin t+b(1-\cos t)$；乘进 $D_yf=(D_ya)\cos t+(D_yb)\sin t$，乘积中仅有两个非零平均项，分别是 $-\tfrac12(D_ya)b$ 和 $\tfrac12(D_yb)a$，其余平均为零。这就是两个向量场的 Lie 括号的一半（在此明写顺序，避免括号的符号约定不同）。

例如取状态为 $(x,y)$，方程 $\dot x_\epsilon=\epsilon\cos t$、$\dot y_\epsilon=\epsilon\sin t\,\sin x_\epsilon$。平均后的 $x$ 固定在初值 $x_0$，$y$ 每个慢时间单位漂移 $\cos x_0/2$。在一个周期里，$x$ 回到了原处，可是它把同一周期的纵向速度稍稍改过了。把 $\sin t$ 改为 $-\sin t$，就会把这一二阶漂移反过来。

进一步阅读：[Sanders、Verhulst、Murdock 的周期平均法](https://doi.org/10.1007/978-0-387-48918-6)。

## 习题

<div data-mb-exercise="ch12-ex01">

**习题 12.1。** 令 $f(t,y)=p(t)a(y)$，其中 $p$ 周期且均值为零，$a$ 符合本章假设。证明 $\overline g=0$，并说明原方程实际上每经过一个完整周期都精确回到初值。

</div>

<div data-mb-exercise="ch12-ex02">

**习题 12.2。** 对例 12.3 的剪切方程，先直接求出 $x_\epsilon(t)$，再展开 $\dot y_\epsilon$ 并积分，独立核对 $t\le L\epsilon^{-2}$ 上的二阶漂移及误差阶。

</div>

<div data-mb-exercise="ch12-ex03">

**习题 12.3。** 用另一个原函数 $\widetilde P(t,y)=P(t,y)+c(y)$ 算 $\overline{D_yf\,\widetilde P}$，证明结果不依赖于 $c$。指出若把它作为换元，什么初值等式会改变。

</div>

<div data-mb-exercise="ch12-ex04">

**习题 12.4。** 取 $\dot x=\epsilon(1+\cos t)$。若忽略非零一阶平均，尝试在 $t=L\epsilon^{-2}$ 把它视为仅有二阶漂移，会漏掉多大量级的位移？直接算出答案。

</div>

<div data-mb-exercise="ch12-ex05">

**习题 12.5。** 分别把快驱动换成 $f(-t,y)$ 与 $-f(t,y)$。比较各自的二阶平均 $\overline g$，并解释「反过来经历快周期」为何不同于「同一顺序下每一步都改符号」。

</div>
