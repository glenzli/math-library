# 第一百五十三章 把正部函数的折点变成光滑互补路径

在正交象限里，一个坐标可以是零，也可以承受零法向作用；退化点处两者还可能同时为零。把坐标和它的法向作用都暂时留成正数，再令两者的乘积逐渐趋零，就可以用光滑方程近似原来的折点。这与直接用平滑曲线替换铰链有所不同：每个平滑参数都对应一个精确的乘积条件，误差也能由这个条件推出来。对非势的强单调场，同样能建立路径存在性，并区分严格互补和退化时偏差的阶数。

## 153.1 从一个正乘积得到光滑的正部函数

给定 $\mu>0$，对实数 $s$ 定义

$$
p_\mu(s)=\frac{s+\sqrt{s^2+4\mu^2}}2 .
$$

它是二次方程 $u(u-s)=\mu^2$ 的唯一正根；另一根严格负。记 $v=p_\mu(s)-s$，则 $v>0$ 且 $p_\mu(s)v=\mu^2$。反过来，若 $u,v>0$ 且 $uv=\mu^2$，取 $s=u-v$ 就有 $u=p_\mu(s)$。对向量，$p_\mu$ 表示逐坐标应用此式；$p_0(s)=\max(s,0)$，故在 $\mathbb R^n$ 上 $p_0$ 就是到 $C=[0,\infty)^n$ 的欧氏投影。两条常用公式是

$$
p_\mu'(s)=\tfrac12\left(1+\frac{s}{\sqrt{s^2+4\mu^2}}\right)\in(0,1),\qquad
p_\mu(s)-p_0(s)=\frac{2\mu^2}{\sqrt{s^2+4\mu^2}+|s|}\in(0,\mu].
$$

第一式来自求导，第二式用共轭有理化；分母至少 $2\mu$。特别地，对 $u,v\in\mathbb R^n$，若 $p=p_\mu(u)-p_\mu(v)$、$r=(u-p_\mu(u))-(v-p_\mu(v))$，则 $\langle p,r\rangle\ge0$：对不同的坐标输入，中值定理给 $p_j=d_j(u_j-v_j)$、$r_j=(1-d_j)(u_j-v_j)$，$0<d_j<1$；相等的坐标两差都为零。因此 $p_\mu$ 和 $I-p_\mu$ 均不扩张距离，就像硬投影和它的余项一样。这里的 $p_\mu$ 不是投影，正乘积条件才是它刻画的关系。

## 153.2 光滑方程的存在性和尺度变换

设 $n\ge1$，$F:\mathbb R^n\to\mathbb R^n$ 全局 $m$-强单调及 $L$-Lipschitz，$0<m\le L$。固定 $\beta\in\mathbb R^n$，原问题是在 $C$ 上解 $x_*\ge0$、$y_*=F(x_*)-\beta\ge0$、$x_{*j}y_{*j}=0$。这是第149章由坐标测试得到的变分不等式，存在唯一解。给定尺度 $a>0$，平滑方程取

$$
\Phi_{\mu,a}(z)=aF(p_\mu(z))+z-p_\mu(z)=a\beta.
$$

若 $z$ 解此式，令 $x=p_\mu(z)$、$y=(x-z)/a$，便得到

$$
x_j>0,\quad y_j>0,\quad x_j y_j=\mu^2/a,\quad y=F(x)-\beta .
$$

反过来，若 $x,y$ 满足这些条件，则 $z=x-ay$ 满足 $p_\mu(z)=x$，代入即是平滑方程的根。因而把 $\tau=\mu/\sqrt a$ 固定时，平滑原变量的方程不依赖 $a$；改变 $a$ 同时要改变 $\mu$，不能只改一个而把解当成同一条路径。

**定理（双射与统一残差界）。** 对任意 $\mu>0,a>0$，映射 $\Phi_{\mu,a}:\mathbb R^n\to\mathbb R^n$ 是双射。记 $q_a=\sqrt{1-2am+a^2L^2}$、$K_a=1+q_a/(am)$，则对任意 $z,z'\in\mathbb R^n$、$e=\Phi_{\mu,a}(z)-\Phi_{\mu,a}(z')$，

$$
\|p_\mu(z)-p_\mu(z')\|\le \frac{\|e\|}{am},\qquad
K_a^{-1}\|z-z'\|\le\|e\|\le(1+aL)\|z-z'\|.
$$

**证明。** 写 $p=p_\mu(z)-p_\mu(z')$、$r=(z-p_\mu(z))-(z'-p_\mu(z'))$、$\Delta F=F(p_\mu(z))-F(p_\mu(z'))$。由第1节 $\langle p,r\rangle\ge0$，所以 $am\|p\|^2\le\langle p,e\rangle$，结合 Cauchy–Schwarz 得第一个界（$p=0$ 直接成立）。再用 $z-z'=e+p-a\Delta F$、$\|p-a\Delta F\|\le q_a\|p\|$（第147章的平方估计）得到方程误差界。上界由 $\|p\|,\|r\|\le\|z-z'\|$ 与 $\|e\|\le aL\|p\|+\|r\|$ 得到。此时已经证明单射性。

为证明满射，将所给右端写成 $a\beta$，令 $\tau=\mu/\sqrt a$。另取任意 $0<s<2m/L^2$，设 $\nu=\sqrt s\,\tau$。映射

$$
z\longmapsto p_\nu(z)-s(F(p_\nu(z))-\beta)
$$

由 $p_\nu$ 的非扩张性及第147章的平方估计，是整个 $\mathbb R^n$ 上的 $q_s$-收缩。迭代的相邻差按 $q_s^k$ 衰减，所以由几何级数得 Cauchy 性；空间完备且映射连续，极限是唯一不动点。由平滑方程等价性，这个根给出 $x>0,y=F(x)-\beta>0$、$x_jy_j=\nu^2/s=\tau^2$。在原尺度令 $z=x-ay$，因 $a x_jy_j=a\tau^2=\mu^2$，仍有 $p_\mu(z)=x$，所以 $\Phi_{\mu,a}(z)=a\beta$。证毕。

因此对每个 $\tau>0$ 可以无歧义地写正乘积解为 $(x_\tau,y_\tau)$；方程变量记为 $z_{\tau,a}=x_\tau-ay_\tau$。这种只要求强单调的构造，不需要把向量场积分成带对数障碍的标量目标。

## 153.3 退化时是一阶，严格互补时可以是二阶

先不假设严格互补。直接展开单调性内积，

$$
\begin{aligned}
m\|x_\tau-x_*\|^2
&\le\langle x_\tau-x_*,y_\tau-y_*\rangle\\
&=n\tau^2-\langle x_\tau,y_*\rangle-\langle x_*,y_\tau\rangle\\
&\le n\tau^2 .
\end{aligned}
$$

中间等式使用了原解的零乘积；两个被减项非负。于是 $\|x_\tau-x_*\|\le\sqrt{n/m}\,\tau$，且 $\|y_\tau-y_*\|\le L\sqrt{n/m}\,\tau$。方程变量也因此趋于 $z_*=x_*-ay_*$。

**推论（严格互补下的二阶偏差）。** 若 $\gamma=\min_j(x_{*j}+y_{*j})>0$，则对充分小的 $\tau>0$，

$$
\|x_\tau-x_*\|\le
\frac{2\sqrt n\max(1,a)}{\gamma}\left(1+\frac{q_a}{am}\right)\tau^2 .
$$

**证明。** 每个坐标至少有 $x_{*j}$ 或 $y_{*j}$ 不小于 $\gamma$，且另一项为0。由上一段的收敛估计，取 $\tau$ 小到两个误差范数均不超过 $\gamma/2$；则每一对 $(x_{\tau j},y_{\tau j})$ 至少有一个不小于 $\gamma/2$。乘积等式给较小分量不超过 $2\tau^2/\gamma$，从而 $\min(x_{\tau j},a y_{\tau j})\le 2\max(1,a)\tau^2/\gamma$。令 $w=p_0(z_{\tau,a})$，按坐标有

$$
x_{\tau j}-w_j=x_{\tau j}-\max(x_{\tau j}-ay_{\tau j},0)=\min(x_{\tau j},a y_{\tau j}).
$$

所以两点距离至多 $2\sqrt n\max(1,a)\tau^2/\gamma$。对硬投影的法映射 $\Phi_a$，用 $z_{\tau,a}=x_\tau-a(F(x_\tau)-\beta)$ 展开得

$$
\|\Phi_a(z_{\tau,a})-a\beta\|
=\|(x_\tau-aF(x_\tau))-(w-aF(w))\|
\le q_a\|x_\tau-w\|.
$$

第147章给 $\|w-x_*\|\le q_a\|x_\tau-w\|/(am)$；加上 $\|x_\tau-w\|$ 即得。证毕。

在一维令 $F(x)=mx+b,\ \beta=0$。若 $b=0$，原解与法向量同时为0，乘积条件给 $x_\tau=\tau/\sqrt m$，所以一阶界恰取等。若 $b>0$，原解仍为0但 $y_*=b$，此时

$$
x_\tau=\frac{2\tau^2}{b+\sqrt{b^2+4m\tau^2}},
\qquad \lim_{\tau\downarrow0}\frac{x_\tau}{\tau^2}=\frac1b .
$$

两例只差一个常数项，误差阶不同正是因为零逐坐标乘积在基点的退化程度不同。

## 习题

<div data-mb-exercise="ch153-ex01">

推导当 $s<0$ 时 $p_\mu(s)$ 的无相近大数相减的表达式。对 $\mu=3,s=-8$ 计算平滑正部及其配对的另一因子，并用乘积核对。

</div>

<div data-mb-exercise="ch153-ex02">

利用标量导数范围，证明当 $u\ne v$ 时第153.1节的内积 $\langle p,r\rangle$ 实际严格正。再对标量差 $u=t+1,v=t$ 令 $t\to+\infty$，证明 $I-p_\mu$ 仍不是全局强单调映射。

</div>

<div data-mb-exercise="ch153-ex03">

令 $F(x)=2x+1$、$\beta=0$、$\tau=\sqrt3$。算出 $x_\tau,y_\tau$，并分别取 $a=2$ 和 $a=1/3$ 求相应 $\mu,z_{\tau,a}$。在两个尺度里直接代入平滑法映射核对。

</div>

<div data-mb-exercise="ch153-ex04">

若某个试点 $x\ge0$ 满足 $y=F(x)-\beta\ge0$，且 $x_jy_j\le B_j$、$B_j\ge0$，给出用 $\sum B_j$ 认证 $\|x-x_*\|$ 的公式。不要求乘积相等。构造一个一维例，说明若漏验 $y\ge0$，每个乘积为零仍不足以保证正确。

</div>

<div data-mb-exercise="ch153-ex05">

在 $n=3$ 时令 $F(x)=(x_1,x_2-1,x_3+2)^T$、$\beta=0$。求原解和各坐标的正乘积路径，判定哪些坐标偏差是 $O(\tau^2)$，并计算 $\lim_{\tau\downarrow0}\|x_\tau-x_*\|/\tau$。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十三章)
