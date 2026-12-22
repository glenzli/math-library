# 第七章　初始层怎样挪动慢运动的起点

上一章允许快变量在开始时离慢图很远：它很快追上去，却在这段时间里把慢变量推了一小截。如果只修正慢方程的速度，仍从原来的慢初值出发，这一小截并不会自动消失。能否先算出快层额外推了多少，再把它算进慢方程的初值？本章把这笔位移写成一个收敛的积分，并用一个过渡项把改过的初值接回真实起点。

## 7.1 冻结的快方程留下多大的偏移

沿用第六章式（6.1）–（6.2）的假设。再假设 $f,h$ 是 $C^2$ 函数且二阶导数有界，$A$ 为 $C^1$ 且 $DA$ 有界。设 $\|y_0-h(x_0)\|_P\le D_0$，其中 $D_0$ 是不依赖于 $\varepsilon$ 的给定常数。$x_0,y_0$ 也可随 $\varepsilon$ 变，只要这个界保持一致。用 $O_T(\varepsilon^p)$ 表示在给定时间窗 $[0,T]$ 上（若有时间参数）由常数 $C_T\varepsilon^p$ 控制的量；常数可依赖模型的统一界、$D_0,T$，不依赖于足够小的 $\varepsilon$。

像第五章一样，先处理即使在慢图附近也会发生的连续滞后。记
$$
g(x)=-A(x)^{-1}Dh(x)f_0(x),\quad
q_\varepsilon(x)=h(x)+\varepsilon g(x),\quad
F_\varepsilon(x)=f_0(x)+\varepsilon D_yf(x,h(x))g(x),
\tag{7.1}
$$
其中 $f_0(x)=f(x,h(x))$。式（6.2）给 $\langle v,A(x)v\rangle_P\ge\alpha\|v\|_P^2$，所以 $\|A(x)^{-1}\|_{P\to P}\le1/\alpha$。结合 $(A^{-1})'=-A^{-1}A'A^{-1}$（沿每个方向求导），得 $g,Dg$ 有界；于是 $q_\varepsilon$ 有统一 Lipschitz 常数，$F_\varepsilon$ 也有统一 Lipschitz 常数 $L$（$0<\varepsilon\le1$）。这里 $q_\varepsilon$ 是近似慢图，不假定它精确不变。

现在只看最先发生的追赶。记 $A_0=A(x_0)$、$h_0=h(x_0)$、$d_0=y_0-h_0$，并把快时间记为 $s=t/\varepsilon$。若先把 $x$ 冻结在 $x_0$，那么快偏差就是 $b_*(s)=e^{-A_0s}d_0$。与已经在图上行进的情形相比，这时的额外慢速度是
$$
k(s)=f(x_0,h_0+b_*(s))-f(x_0,h_0).
$$
因此定义位移系数和还未走完的尾项为
$$
\Delta=\int_0^\infty k(s)\,ds,\qquad B(s)=\int_s^\infty k(r)\,dr .
\tag{7.2}
$$
由引理 6.2，$\|k(s)\|\le L_y D_0 e^{-\alpha s}$，故这两个积分存在，且 $\|B(s)\|\le (L_yD_0/\alpha)e^{-\alpha s}$。这一积分使用快时间，实际慢位移的第一阶主项是 $\varepsilon\Delta$。对大偏差 $d_0$，不能把 $f(x_0,h_0+b)-f(x_0,h_0)$ 总是换成它在 $b=0$ 的线性近似。

## 7.2 改起点之后，也要接回真实起点

**定理 7.1（慢分量的二阶复合近似）。** 在以上假设下，设
$$
\dot Z=F_\varepsilon(Z),\qquad Z(0)=x_0+\varepsilon\Delta,\qquad
X_{\mathrm{c}}(t)=Z(t)-\varepsilon B(t/\varepsilon).
$$
则对每个固定 $T>0$，有
$$
\sup_{0\le t\le T}\|x(t)-X_{\mathrm{c}}(t)\|=O_T(\varepsilon^2).
\tag{7.3}
$$
特别地，当 $\frac{\varepsilon}{\alpha}\log(1/\varepsilon)\le t\le T$ 时，$\|x(t)-Z(t)\|=O_T(\varepsilon^2)$。在 $t=0$，外解 $Z$ 的初值已挪动，而复合近似满足 $X_{\mathrm{c}}(0)=x_0$。

**证明。** 记 $w(t)=y(t)-q_\varepsilon(x(t))$。对快偏差求导、并把慢速度按是否在近似慢图上拆开，得到
$$
\begin{aligned}
\dot w
&=-A(x)w/\varepsilon-r_\varepsilon(x)
-Dq_\varepsilon(x)\bigl[f(x,q_\varepsilon(x)+w)-f(x,q_\varepsilon(x))\bigr],\\
r_\varepsilon(x)&=A(x)g(x)+Dq_\varepsilon(x)f(x,q_\varepsilon(x)).
\end{aligned}
\tag{7.4}
$$
因为 $Ag=-Dh\,f_0$，而 $q_\varepsilon-h$ 和 $Dq_\varepsilon-Dh$ 均为 $O(\varepsilon)$，有统一估计 $\|r_\varepsilon\|_P\le C\varepsilon$。固定 $x$ 对 $y$ 作 Taylor 展开也给出
$$
\|f(x,q_\varepsilon(x))-F_\varepsilon(x)\|\le C\varepsilon^2 .
\tag{7.5}
$$
为控制 $w$，用引理 6.2 的变常数估计：$\|w(t)\|_P$ 不超过初始项 $e^{-\alpha t/\varepsilon}\|w(0)\|_P$，再加上核 $e^{-\alpha(t-r)/\varepsilon}$ 与 $C\varepsilon+L_y\|Dq_\varepsilon\|\,\|w(r)\|_P$ 的积分。乘以 $e^{\alpha t/\varepsilon}$ 用积分型 Gronwall，或与等式形式的标量积分方程比较，得到同一估计但衰减率改为 $\alpha/\varepsilon-L_y\sup\|Dq_\varepsilon\|$、卷积输入只剩 $C\varepsilon$。取足够小的 $\varepsilon$ 使这一率不低于 $\alpha/(2\varepsilon)$。于是
$$
\|w(t)\|_P\le C e^{-\alpha t/(2\varepsilon)}+C\varepsilon^2,\qquad
\int_0^T\|w(t)\|_P\,dt=O_T(\varepsilon).
\tag{7.6}
$$
这里初值有界来自 $w(0)=d_0-\varepsilon g(x_0)$。

为了算准快层的总推动量，只求误差的时间积分，而不用强求整个快曲线逐点二阶。令 $b(t)=b_*(t/\varepsilon)$。差 $w-b$ 的初值是 $-\varepsilon g(x_0)$，齐次项仍为 $-A(x)(w-b)/\varepsilon$，非齐次项除式（7.4）后两项外，还加上 $-(A(x)-A_0)b/\varepsilon$。因 $\|x(t)-x_0\|\le Mt$，这个新项的范数至多为 $C(t/\varepsilon)e^{-\alpha t/\varepsilon}$。它在 $[0,T]$ 上的积分是 $O(\varepsilon)$；式（7.4）后两项的时间积分也由 $\|r_\varepsilon\|_P\le C\varepsilon$ 和式（7.6）控制为 $O_T(\varepsilon)$。对差方程再用变常数，并在时间上积分：初始项和卷积积分都可多获得一个 $\varepsilon/\alpha$，因为对每个 $r$，$\int_r^T e^{-\alpha(t-r)/\varepsilon}dt\le\varepsilon/\alpha$。得到
$$
\int_0^T\|w(t)-b(t)\|_P\,dt=O_T(\varepsilon^2).
\tag{7.7}
$$

现在把慢方程的快层驱动 $f(x,q_\varepsilon+w)-f(x,q_\varepsilon)$ 先换成 $b$ 版本，按式（7.7），时间积分误差为 $O_T(\varepsilon^2)$。再把 $x,q_\varepsilon$ 换成 $x_0,h_0$：将两者的差都写为 $\int_0^1 D_y f(\cdot,\cdot+\theta b)b\,d\theta$ 的形式。由 $D_yf$ 的 Lipschitz 界，这一步的误差至多为
$$
C\bigl(\|x-x_0\|+\|q_\varepsilon(x)-h_0\|_P\bigr)\|b(t)\|_P
\le C(t+\varepsilon)e^{-\alpha t/\varepsilon}.
$$
这又有 $O_T(\varepsilon^2)$ 的时间积分。于是式（7.5）和这两次替换说明
$$
\dot x=F_\varepsilon(x)+k(t/\varepsilon)+e_\varepsilon(t),
\qquad
\int_0^T\|e_\varepsilon(t)\|\,dt=O_T(\varepsilon^2).
$$
另一方面 $\dot X_{\mathrm{c}}=F_\varepsilon(Z)+k(t/\varepsilon)$，且 $X_{\mathrm{c}}(0)=x_0$。代替 $F_\varepsilon(Z)$ 为 $F_\varepsilon(X_{\mathrm{c}})$ 的误差至多为 $L\varepsilon\|B(t/\varepsilon)\|$，其积分也是 $O_T(\varepsilon^2)$。两轨迹同初值，最后一次 Gronwall 给出式（7.3）；所述层后估计来自 $B$ 的指数尾界。

注意两处修正针对不同现象：$F_\varepsilon$ 修正整个慢行程的速度，$\varepsilon\Delta$ 修正一开始被快层推过的距离。二阶结论只对慢分量及固定时间窗成立，并未说第一阶复合式自动把所有快分量或任意长时间也算到二阶。

**例题 7.2（大偏差的初始位移不能线性化）。** 取标量 $x,y$，$h=0$、$A=1$、$f(x,y)=y/(1+y^2)$、$y_0=d$。则 $F_\varepsilon=0$，$y(t)=d e^{-t/\varepsilon}$，而由 $u=d e^{-s}$ 换元，得到 $\Delta=\arctan d$、$B(s)=\arctan(d e^{-s})$；$d=0$ 时两项均为零。这一例的复合近似就是精确解：
$$
x(t)=x_0+\varepsilon\bigl(\arctan d-\arctan(d e^{-t/\varepsilon})\bigr).
$$
例如 $d=1$，把驱动简单线性化会把 $\Delta$ 错写成 $1$ 而非 $\pi/4$，从而在快层之后仍留下一个一阶慢误差。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　取 $h=0,A=1,f(x,y)=y^2/(1+y^2)$、$y_0=d$。求 $\Delta,B(s)$ 和精确 $x(t)$，并解释为什么用 $D_yf(x,0)$ 估计初始层位移会漏掉整个一阶项。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　另考察 $\dot x=\ell x+b^{\mathsf T} y,\ \varepsilon\dot y=-Ay$，其中 $\ell\ge0$ 固定、$A$ 为命题 6.4 的固定矩阵、$b\in\mathbb R^m$。这次不假设 $f$ 有界。求精确 $x(t)$ 与式（7.2）给出的位移，再直接证明相同的复合近似误差在有限时窗为二阶。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　令 $h(x)=0$、$A(x)=2+\sin x$、$f(x,y)=1+y/(1+y^2)$，$y_0=d$。写出修正慢方程、位移 $\Delta$ 与复合近似。比较它与原系统在 $t=0$ 的慢初速度和慢初值。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　取 $h(x)=x,A(x)=2,f(x,y)=\sin y,x_0=0,y_0=\pi/2$。求修正慢速度，并用一个不需要显式初等反函数的积分表示 $\Delta$。再用 $\sin u$ 在 $[0,\pi/2]$ 上的凹性与 $\sin u\le u$，给出 $1/2<\Delta<\pi/4$。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　若初始快偏差 $d_0=O(\varepsilon)$，证明省去初值偏移和快层尾项以后，慢近似仍在固定时窗上保持二阶精度。再比较 $y_0=h(x_0)$ 与 $y_0=q_\varepsilon(x_0)+O(\varepsilon^2)$ 对全时窗快跟踪精度的影响。

</div>
