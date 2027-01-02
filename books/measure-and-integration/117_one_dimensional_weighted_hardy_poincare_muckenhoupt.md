# 第一百一十七章　一维加权 Hardy 不等式与 Poincaré 不等式的 Muckenhoupt 判据

第115、116章通过运输熵或曲率条件得到 Poincaré 不等式，并以谱隙推导指数集中。对一维的给定密度，能够不依赖曲率，更直接地刻画何时具有谱隙。本章从固定一点为零的加权 Hardy 不等式出发，证明必要充分的尾部—倒密度积分判据，并给出普适常数的上下界。

## 117.1 单侧加权积分算子的判据

设 $m<b\le+\infty$，$w$ 为 $[m,b)$ 上连续正函数，$v\ge0$ 可测且在 $(m,b)$ 可积。记
$$
W(x)=\int_m^x\frac{dt}{w(t)},\qquad
V(x)=\int_x^b v(t)dt,\qquad
B=\sup_{m<x<b}V(x)W(x).
$$
考虑局部绝对连续函数 $F$，满足 $F(m)=0$，其导数能量为 $\int_m^b |F'|^2w$。最佳常数 $C_H$ 定义为使所有这样的函数（右端有限）满足
$$
\int_m^b |F(x)|^2 v(x)dx\le C_H\int_m^b|F'(x)|^2w(x)dx
$$
的最小常数，若不存在有限常数则记为无穷。我们将证明
$$
\boxed{B\le C_H\le4B.}
$$
当 $v=0$ 几乎处处，两边皆零；其余情形 $B>0$，可直接处理有限与无限的情形。$w$ 和 $v$ 可以是不同的权重，因此该结论不只涉及概率测度。

必要性：固定 $a\in(m,b)$，取 $F_a(x)=W(\min(x,a))$。它在 $m$ 为零，导数在 $x<a$ 为 $1/w(x)$，在 $x>a$ 为零。于是导数能量为 $W(a)$，左端至少为 $V(a)W(a)^2$，故 $C_H\ge V(a)W(a)$。对 $a$ 取上确界便得下界；若 $B=+\infty$，这一族函数已经证明不存在有限常数。

## 117.2 带平方根权重的充分性证明

假设 $B<\infty$。固定 $m<x<b$，由 $F(x)=\int_m^x F'(t)dt$ 及 Cauchy–Schwarz，以 $w(t)\sqrt{W(t)}$ 作为权，
$$
|F(x)|^2\le
\left(\int_m^x |F'|^2w\sqrt W\,dt\right)
\left(\int_m^x\frac{dt}{w(t)\sqrt{W(t)}}\right)
=2\sqrt{W(x)}\int_m^x |F'|^2w\sqrt W\,dt .
$$
后一积分使用 $W'=1/w$，$W(m)=0$，按不定积分 $2\sqrt W$ 取极限，零端奇性可积。对于 $m<t<b$，我们控制交换积分时出现的尾积分
$$
I(t)=\int_t^b \sqrt{W(x)}v(x)dx .
$$
非负性允许使用 Tonelli：将 $\sqrt{W(x)}=\sqrt{W(t)}+\int_t^x W'(y)/(2\sqrt{W(y)})dy$ 代入，得到
$$
I(t)=\sqrt{W(t)}V(t)+\int_t^b\frac{W'(y)}{2\sqrt{W(y)}}V(y)dy.
$$
即使某个量先验无穷，这个恒等式也由非负项交换积分给出。利用 $V(y)\le B/W(y)$，
$$
\begin{aligned}
I(t)&\le \frac{B}{\sqrt{W(t)}}+\frac B2\int_t^b\frac{W'(y)}{W(y)^{3/2}}dy\\
&\le \frac{2B}{\sqrt{W(t)}} .
\end{aligned}
$$
最后一个积分在有限上限 $u<b$ 处等于 $2(W(t)^{-1/2}-W(u)^{-1/2})$，令 $u\uparrow b$ 即得估计，不必预设 $W(b)$ 有限。

将 Cauchy–Schwarz 的估计乘 $v(x)$ 积分，交换两个非负积分后，
$$
\int_m^b |F|^2v
\le2\int_m^b |F'|^2 w\sqrt W\,I(t)dt
\le4B\int_m^b |F'|^2 w .
$$
这证明充分性及常数上界。证明的核心是选取 $\sqrt W$，使对偶方向的尾积分出现恰可消去的 $1/\sqrt W$。若简单地用无权 Cauchy–Schwarz 得 $|F(x)|^2\le W(x)\int_m^x|F'|^2w$，交换后需要控制 $\int_t^b Wv$，仅有 $WV\le B$ 一般无法确保其有限。

## 117.3 以中位点分割概率空间

设 $\mu(dx)=\rho(x)dx$ 为开区间 $(a,b)$ 上概率，允许两个端点为无穷，$\rho$ 在区间内连续且严格正。存在唯一中位点 $m$ 使左右各有质量 $1/2$。定义
$$
\begin{aligned}
B_+&=\sup_{m<x<b}\left(\int_x^b\rho(t)dt\right)
\left(\int_m^x\frac{dt}{\rho(t)}\right),\\
B_-&=\sup_{a<x<m}\left(\int_a^x\rho(t)dt\right)
\left(\int_x^m\frac{dt}{\rho(t)}\right),\\
B_*&=\max(B_+,B_-).
\end{aligned}
$$
记 $C_P$ 为 Poincaré 不等式 $\operatorname{Var}_\mu f\le C_P\int|f'|^2d\mu$ 的最优常数，可在所有 $L^2(\mu)$ 的局部绝对连续函数中定义（导数能量有限）。则
$$
\boxed{\frac12 B_*\le C_P\le4B_*.}
$$
为证明上界，利用方差是对常数中心 $c$ 的最小平方偏差，故 $\operatorname{Var}_\mu f\le\int|f-f(m)|^2d\mu$。在右半区使用上一节的 $w=v=\rho$、$F=f-f(m)$，左半区作坐标反射再应用同一结论。两侧相加后得到上界 $4B_*\int|f'|^2d\mu$。

为证明下界，取右侧任意 $x>m$，定义在左半区为零、右半区为 $F_x(t)=\int_m^{\min(t,x)}\rho(u)^{-1}du$ 的截断函数。它有界且在 $[m,x]$ 内导数能量恰为 $W(x)$，左侧为零。因为其非零区的 $\mu$ 质量为 $1/2$，Cauchy–Schwarz 给
$$
(\mu F_x)^2\le \tfrac12\mu(F_x^2),
\qquad \operatorname{Var}_\mu F_x\ge\tfrac12\mu(F_x^2).
$$
而 $\mu(F_x^2)\ge V(x)W(x)^2$，故 $C_P\ge V(x)W(x)/2$。左侧同理，取上确界得下界。

所以 Poincaré 不等式成立当且仅当 $B_*$ 有限；这是一维的 Muckenhoupt 加权 Hardy 判据，并且不要求密度对数凸、对数凹或具有某种多项式形式。其中 $4B_*$ 是上界而非一般的精确最优常数。

## 117.4 光滑测试、伸缩与显式例子

若一开始只在有界光滑函数及有界导数类上假定 Poincaré 不等式，必要性的截断函数仍可使用：其在有界过渡区 $[m,x]$ 上 Lipschitz，外部延为常数，因此可延为整实线有界 Lipschitz 函数。用紧支撑光滑概率核磨光，函数一致收敛，导数在除两个折点外的区间内收敛且有统一界。测度绝对连续，故用支配收敛传递方差和能量。由此得到同样的判据。充分性已经证明对更大局部绝对连续类成立。

若将随机变量 $X$ 变为 $Y=cX+d$，其中 $c>0$，新概率密度 $\widetilde \rho(y)=\rho((y-d)/c)/c$，中位点 $\widetilde m=cm+d$。对应尾概率不变，倒密度积分换元后乘 $c^2$，所以 $\widetilde B_\pm=c^2 B_\pm$。这与 $C_P$ 在平移伸缩下的精确平方尺度相符（第115章）。

例如均匀概率于 $(0,1)$，$m=1/2$，右侧 $V(x)=1-x,\ W(x)=x-1/2$，故 $B_+=1/16$（在 $x=3/4$ 最大），左侧亦同。判据给 $1/32\le C_P\le1/4$，虽不是锐常数，但正确证明存在谱隙。已知精确常数来自相应 Neumann 谱问题，为 $1/\pi^2$；这与所给上下界一致。

对于第116章的双边指数测度 $\rho(x)=e^{-|x|}/2$，$m=0$。在右侧
$$
V(x)=\tfrac12 e^{-x},\qquad W(x)=2(e^x-1),\qquad V(x)W(x)=1-e^{-x}.
$$
因此 $B_+=B_-=1$，上界为四，恰等于前章直接证明的锐 Poincaré 常数。可见上下界中的因子四确会在某些分布上达到，不能一概通过改进有限区间证明来消掉。

## 习题

<div data-mb-exercise="ch117-ex01">

对单侧 Hardy 不等式构造截断倒权积分的试验函数，证明 $C_H\ge B$，包括 $B$ 无穷的情形。

</div>
<div data-mb-exercise="ch117-ex02">

使用平方根倒权积分作 Cauchy–Schwarz 权重，证明尾积分界及充分性 $C_H\le4B$。

</div>
<div data-mb-exercise="ch117-ex03">

证明概率密度的左右中位判据与双侧 Poincaré 常数界，解释为何必要性系数是 $1/2$。

</div>
<div data-mb-exercise="ch117-ex04">

说明光滑测试类的必要性仍成立，并计算伸缩后 $B_\pm$ 与最优常数的变化。

</div>
<div data-mb-exercise="ch117-ex05">

计算均匀概率和双边指数概率的 $B_\pm$，比较判据上下界与已知谱隙常数。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十七章)
