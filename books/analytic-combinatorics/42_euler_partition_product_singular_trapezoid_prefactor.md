# 第四十二章　Euler 乘积的奇点与前因子：把零点附近的一格账单单独算

分拆数的对数首阶来自把 Euler 乘积的对数和替成积分。但是最靠近零的部件给出的函数发散，普通 Riemann 和只能确认最大的那一项：若想连乘法常数都算对，这个发散处就不能被粗略丢开。本章把对数奇性切成一段能精确累加的阶乘，再让余下的光滑部分接受梯形公式。最后看起来出现了两个比例完全不同的东西——积分给 $1/t$，奇点给 $\log t$——它们恰好在乘积的指数与前因子里分别保留。

## 42.1 需要的半端点修正

设 $g$ 在 $[0,\infty)$ 连续、分段光滑，且 $g'$ 的总变差有限；再设 $g$ 与其离散和绝对可积、可和并在无穷处趋零。此时有

$$
 \sum_{j\ge1}g(jt)=\frac1t\int_0^\infty g(y)\,dy-\frac12g(0)+O(t).
$$

为证此式，在每个长度为 $t$ 的小区间上，以连接端点的直线代替 $g$。直线斜率是 $g'$ 在该区间的平均，故函数与直线的偏差至多为 $t$ 乘 $g'$ 的振荡；积分误差至多为 $t^2$ 乘该区间的导数变差。把各段误差加起来，总误差为 $O(t^2)$。梯形面积的和正是 $t[g(0)/2+\sum_{j\ge1}g(jt)]$，因为无穷处的端点值趋零。除以 $t$ 即得。若个别段有导数跳跃，仍可用一侧导数的总变差包住该段误差。

## 42.2 对数奇性如何凑出一个阶乘

沿用[整数分拆的乘积](40_integer_partition_boltzmann_geometric_occupancies.md) $Z(t)=\prod_{j\ge1}(1-\mathrm e^{-tj})^{-1}$，以及 $A=\pi^2/6$。令 $f(y)=-\log(1-\mathrm e^{-y})$，定义

$$
 g(y)=
 \begin{cases}
 f(y)+\log y,&0<y\le1,\\
 f(y),&y>1.
 \end{cases}
$$

在 $0$ 处，将 $g(y)=-\log((1-\mathrm e^{-y})/y)$ 光滑延拓为 $g(0)=0$；比值等于 $\int_0^1\mathrm e^{-sy}\,ds$，所以确实光滑且非零。在 $1$ 处函数连续，导数至多有一个有限跳跃，之后指数衰减，故符合梯形公式。又 $\int g=A+\int_0^1\log y\,dy=A-1$。

设 $N=\lfloor1/t\rfloor$，把奇点部分逐项加回：

$$
 \log Z(t)=\sum_{j\ge1}g(jt)-N\log t-\log(N!).
$$

Stirling 公式给

$$
 -N\log t-\log(N!)
 =N(1-\log(tN))-\tfrac12\log(2\pi N)+O(1/N).
$$

若写 $tN=1-\alpha t$，其中 $0\le\alpha<1$，则 $N(1-\log(tN))=t^{-1}+O(t)$，并且 $-\frac12\log(2\pi N)=\frac12\log(t/(2\pi))+O(t)$。注意前式中 $N$ 自身与 $1/t$ 相差 $-\alpha$，这一常数恰被 $\log(tN)$ 的线性近似抵消；如果先随意把 $N$ 取整误差丢掉，就看不出这个抵消。

**定理。** 当 $t\downarrow0$ 时，

$$
 \log Z(t)=A/t+\tfrac12\log(t/(2\pi))+O(t),\qquad
 Z(t)=\sqrt{\frac{t}{2\pi}}\,\mathrm e^{A/t}(1+O(t)).
$$

**证明。** 光滑部分的和为 $(A-1)/t+O(t)$；奇点部分贡献 $1/t+\frac12\log(t/(2\pi))+O(t)$。相加即可，后一式再用 $\exp(O(t))=1+O(t)$。

## 42.3 也把均值对准到下一阶

盒中总和的均值为 $\mu(t)=t^{-1}\sum_{j\ge1}h(tj)$，其中 $h(y)=y/(\mathrm e^y-1)$ 在零点补成 $h(0)=1$。它光滑延拓，尾部及导数指数衰减。因此直接对 $h$ 作同样的梯形估计，利用 $\int_0^\infty h=A$，得到

$$
 \mu(t)=A/t^2-\frac1{2t}+O(1).
$$

这里不去对 $\log Z(t)$ 的 $O(t)$ 余项求导：单凭一个函数值的误差界，不足以控制其导数。直接在导数对应的求和核上估计，才保证这个次项的精度。若之后选 $t=\sqrt{A/n}$，均值与 $n$ 相差 $O(\sqrt n)$，仍小于标准差的 $n^{3/4}$ 尺度；但要恢复乘法常数，还得再算出总和恰命中 $n$ 的概率。

## 习题

<div data-mb-exercise="ch42-ex01">

说明为什么 $y\mapsto-\log(1-\mathrm e^{-y})+\log y$ 在零点可以补成零且光滑。给出 $\int_0^\infty g(y)\,dy=A-1$ 的计算。

</div>

<div data-mb-exercise="ch42-ex02">

将梯形公式用于 $g(y)=\mathrm e^{-y}$。求 $\sum_{j\ge1}g(jt)$ 的次阶展开，并用几何级数直接核对半端点修正。

</div>

<div data-mb-exercise="ch42-ex03">

取任意固定 $c>0$ 作为截断位置，将 $g_c(y)$ 定义为 $f(y)+\log(y/c)$（$y\le c$）以及 $f(y)$（$y>c$）。核对若重做计算，$\log Z(t)$ 的常数项不会依赖 $c$。

</div>

<div data-mb-exercise="ch42-ex04">

令 $t_n$ 满足 $\mu(t_n)=n$。用均值的次阶式证明 $t_n=\sqrt{A/n}-1/(4n)+O(n^{-3/2})$。

</div>

<div data-mb-exercise="ch42-ex05">

记互异部件分拆的正规化常数为 $Z_D(t)=Z(t)/Z(2t)$。求其含乘法常数的渐近式，再用 $\mu_D(t)=\mu(t)-2\mu(2t)$ 说明均值的 $1/t$ 项为什么消失。

</div>
