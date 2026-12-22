# 第四章　快变量在追慢变量，慢变量也会被它推走

第一章的模型里，慢变量有自己的方程，快变量只负责跟上它。更常见的是两边都受影响：快变量偏离目标时，也会改变慢变量走多快。此时不能先把慢变量当作已知曲线，再把它代回快方程。初始偏差虽然只持续很短，但它在这段时间里已经推动了慢变量；过了初始层，那个位移差不会因为偏差衰减而自动消失。

区别两种误差的办法，是先比较 $y$ 与它在**真实**慢坐标处的目标 $h(x)$，再比较真实慢坐标与外解。前者按快时间衰减；后者记录偏离目标的全过程给慢方程多加了多少速度。

## 4.1 同一个松弛目标，两种运动

**定义 4.1（双向耦合的标量松弛）。** 设 $a>0$、$\varepsilon>0$，$f:\mathbb R^2\to\mathbb R$ 是实值函数，$h:\mathbb R\to\mathbb R$ 连续可微。对某些有限常数 $M,H,L_x,L_y\ge0$，在全空间有
$$
|f(x,y)|\le M,\qquad |h'(x)|\le H,\qquad
|f(x,y)-f(v,w)|\le L_x|x-v|+L_y|y-w|.
$$
给定实初值 $x_0,y_0$，考虑
$$
\dot x=f(x,y),\qquad \varepsilon\dot y=-a(y-h(x)),\qquad
(x(0),y(0))=(x_0,y_0).
\tag{4.1}
$$
把快方程改为 $y=h(x)$ 得代数目标，并据此令 $f_0(x)=f(x,h(x))$。外解由 $\dot{\bar x}=f_0(\bar x)$、$\bar x(0)=x_0$ 确定，对应的外部快变量是 $h(\bar x)$。若 $y_0=h(x_0)$，称初值与代数目标相容。

两套方程都有唯一的全时间正向解。确实，$h$ 由导数界而全局 Lipschitz，故式（4.1）的向量右端是全局 Lipschitz（对每个固定 $\varepsilon>0$）。$f_0$ 的 Lipschitz 常数可取 $L_0=L_x+L_yH$。对任一这样的右端，积分算子在足够短的时间段上是连续函数空间中的压缩映射：时间段长乘 Lipschitz 常数小于 $1$，便可从给定起点求到唯一解。段长不依赖起点值，逐段重复就得到全时间解。这里没有要求 $\varepsilon$ 很小才存在解；小参数只用于比较两套不同的方程。

## 4.2 先控制追踪差，再计算它推动了多少慢运动

**定理 4.2（耦合松弛的有限时段误差）。** 在定义 4.1 的条件下，记
$$
d_0=y_0-h(x_0),\qquad q_\varepsilon(t)=e^{-at/\varepsilon},\qquad
E_x(t)=L_y e^{L_0t}\frac{\varepsilon}{a}
       \bigl(|d_0|(1-q_\varepsilon(t))+HMt\bigr).
$$
对任意 $t\ge0$，有
$$
\begin{aligned}
|y(t)-h(x(t))|
 &\le |d_0|q_\varepsilon(t)+\frac{\varepsilon HM}{a}(1-q_\varepsilon(t)),\\
|x(t)-\bar x(t)|&\le E_x(t),\\
|y(t)-h(\bar x(t))-d_0 q_\varepsilon(t)|
 &\le H E_x(t)+\frac{\varepsilon HM}{a}(1-q_\varepsilon(t)).
\end{aligned}
\tag{4.2}
$$
于是对每个固定的有限时间窗 $[0,T]$，若 $|d_0|$ 有共同上界，慢变量和加入初始层的快变量近似均为 $O(\varepsilon)$；不加初始层的快外解，则在每个固定 $[\delta,T]$（$0<\delta\le T$）上为 $O(\varepsilon)$。这些误差常数可以依赖 $T$ 和所列的统一上界，但不随 $\varepsilon\downarrow0$ 变化。

**证明。** 令 $d(t)=y(t)-h(x(t))$。由链式法则和式（4.1），
$$
\dot d=-\frac{a}{\varepsilon}d-h'(x(t))f(x(t),y(t)).
$$
用积分因子解这个一阶方程，得到
$$
d(t)=d_0q_\varepsilon(t)-
\int_0^t e^{-a(t-s)/\varepsilon}h'(x(s))f(x(s),y(s))\,ds .
$$
被卷积的量绝对值不超过 $HM$；积分核的质量为 $\varepsilon(1-q_\varepsilon(t))/a$，故第一条成立，同时也给出 $|d(t)-d_0 q_\varepsilon(t)|$ 的界。

记 $e(t)=x(t)-\bar x(t)$。沿完整轨迹，$f(x,y)-f_0(x)$ 的绝对值不超过 $L_y|d|$，而 $f_0(x)-f_0(\bar x)$ 不超过 $L_0|e|$。由于 $e(0)=0$，
$$
|e(t)|\le\int_0^t\bigl(L_0|e(s)|+L_y|d(s)|\bigr)\,ds .
$$
令右端为 $K(t)$，则 $K(0)=0$、$K'\le L_0 K+L_y|d|$。乘以 $e^{-L_0t}$ 后积分，得 $|e(t)|\le K(t)\le L_y\int_0^t e^{L_0(t-s)}|d(s)|\,ds$。用第一条和 $e^{L_0(t-s)}\le e^{L_0t}$，对初始层积分，对第二项用 $1-q_\varepsilon(s)\le1$，便得 $E_x(t)$。最后，将 $y-h(\bar x)-d_0q_\varepsilon$ 分成 $d-d_0q_\varepsilon$ 与 $h(x)-h(\bar x)$，后者用 $H|e|$ 控制，得到第三条。

在固定的 $[0,T]$ 上，式中的 $E_x$ 及第三行的右端都被与 $\varepsilon$ 成正比的常数控制。若 $\delta>0$，$e^{-a\delta/\varepsilon}\le\varepsilon/(a\delta)$，因为 $e^u\ge u$ 对 $u>0$ 成立，所以不加层项的快外解在 $[\delta,T]$ 上也有同阶误差。

## 4.3 初始层消退，不代表慢变量原地等它

快变量的初偏差可以是 $O(1)$，却只通过它对时间的积分进入慢方程。式（4.2）因此没有用慢误差去硬追逐每个时刻的大偏差；它只为一段短暂的额外速度累加了有限面积。反过来，这段面积一般不等于零。

**例题 4.3（快变量已贴回去，慢变量仍有偏移）。** 取 $h\equiv0$、$f(x,y)=\tanh y$、$x_0=0,y_0=1$。外解恒为 $\bar x=0$，而 $y(t)=q_\varepsilon(t)$。对 $0\le r\le1$，因 $\tanh0=0$ 与 $\cosh^{-2}(1)\le(\tanh r)'\le1$，
$$
\cosh^{-2}(1)\,r\le\tanh r\le r .
$$
把 $r=q_\varepsilon(s)$ 代入并对 $s$ 从 $0$ 积分到 $t$，得到
$$
\frac{\varepsilon}{a}\cosh^{-2}(1)(1-q_\varepsilon(t))
\le x(t)-\bar x(t)\le
\frac{\varepsilon}{a}(1-q_\varepsilon(t)).
$$
所以对任意固定 $t>0$，慢误差不是 $o(\varepsilon)$。快变量此时已经指数接近目标，慢变量却保留从初始层累计的位移。若想一般性地再提高一阶，必须区分初值是否已经靠近正确的慢图，以及是否要为初始层留下一个慢初值修正。

## 习题

<div data-mb-exercise="ch04-ex01">

**练习 4.1（移动目标走得太快，追踪总有滞后）。** 设 $f\equiv2$、$h(x)=3x$、$a=2$，初值为任意 $x_0,y_0$。求 $x,\bar x$ 与 $d=y-h(x)$ 的精确式。加上定理 4.2 给的初始层以后，快变量还留下什么误差？

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（不用解出外解也能给界）。** 对 $f(x,y)=\cos x+\tanh y$、$h(x)=\sin x$、$a=3$、$(x_0,y_0)=(0,1)$，给出 $M,H,L_x,L_y$ 的一组上界。用式（4.2）给出在 $[0,1]$ 上的慢误差和加入初始层后的快误差上界，不必求 $\bar x$ 的显式式子。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（把时钟拨快多少才算走出初始层）。** 对 $0<\varepsilon\le1$，令 $t_\varepsilon=(\varepsilon/a)\log(1/\varepsilon)$。证明在 $t\ge t_\varepsilon$ 时，式（4.2）中初始层项不超过 $|d_0|\varepsilon$。再取 $f=h=0$、$d_0\ne0$，说明只等 $C\varepsilon$（$C>0$ 固定）不能把这个偏差降到 $O(\varepsilon)$。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（反号的松弛会把误差放大）。** 把式（4.1）的快方程改成 $\varepsilon\dot y=+ay$，取 $f(x,y)=\tanh y$、$x_0=0$、$y_0=\varepsilon$。形式上令快方程右端为零，仍得到外解 $\bar x=0$。证明对每个固定 $T>0$，真正的慢变量却满足 $\lim_{\varepsilon\downarrow0}x(T)=T$。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（要从零时刻就用外解，初始偏差能有多大）。** 保持定义 4.1 中的模型和 $x_0$ 固定，允许 $y_0=y_0(\varepsilon)$。对固定 $T>0$，证明快外解 $h(\bar x)$ 在 $[0,T]$ 上具有一致 $O(\varepsilon)$ 误差，当且仅当 $y_0(\varepsilon)-h(x_0)=O(\varepsilon)$。必要性与充分性各用到什么？

</div>
