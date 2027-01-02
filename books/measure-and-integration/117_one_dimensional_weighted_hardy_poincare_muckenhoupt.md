# 第一百一十七章　一维加权 Hardy 不等式与 Poincaré 不等式的 Muckenhoupt 判据

本章研究一维密度满足 Poincaré 不等式的充要条件，无须假设曲率下界。先证明具有零初值条件的加权 Hardy 不等式的充要判据与最佳常数估计，再以中位点分割区间，导出一维概率测度的 Muckenhoupt 判据。

## 117.1 单侧加权 Hardy 不等式及必要性

设 $m<b\le+\infty$，$w$ 为 $[m,b)$ 上连续正函数，$v\ge0$ 可测且在 $(m,b)$ 可积。记
$$
W(x)=\int_m^x\frac{dt}{w(t)},\qquad
V(x)=\int_x^b v(t)dt,\qquad
B=\sup_{m<x<b}V(x)W(x).
$$
考虑在每个 $[m,x]$（$x<b$）上绝对连续的函数 $F$，满足 $F(m)=0$，其导数能量为 $\int_m^b |F'|^2w$。最优常数 $C_H$ 定义为使所有这样的函数（右端有限）满足
$$
\int_m^b |F(x)|^2 v(x)dx\le C_H\int_m^b|F'(x)|^2w(x)dx
$$
的最小非负常数，若不存在有限常数则记为正无穷。以下证明
$$
\boxed{B\le C_H\le4B.}
$$
当 $v=0$ 几乎处处，两常数均为零；其余情形 $B>0$，分别讨论有限与无穷情形。$w$ 和 $v$ 可以是不同的权重，因此该结论不限于概率测度。

必要性：固定 $a\in(m,b)$，取 $F_a(x)=W(\min(x,a))$。它在 $m$ 为零，导数在 $x<a$ 为 $1/w(x)$，在 $x>a$ 为零。于是导数能量为 $W(a)$，左端至少为 $V(a)W(a)^2$，故 $C_H\ge V(a)W(a)$。对 $a$ 取上确界便得下界；若 $B=+\infty$，由此族测试函数可知不存在有限常数。

![Hardy 必要性证明中的截断积分测试函数](assets/figures/ch117-hardy-truncated-test.svg)

图117.1　取 m=0、b=1、w=v=1、a=2/5。截断测试函数在 [0,a] 上斜率为 1，在 [a,1) 上恒等于 a。橙色区域标示常值的尾区，尾区上平方积分是 (1−a)a²，导数能量为 a，故比值至少为 a(1−a)。

## 117.2 加权 Cauchy–Schwarz 估计与充分性

假设 $B<\infty$。固定 $m<x<b$，由 $F(x)=\int_m^x F'(t)dt$ 及 Cauchy–Schwarz 不等式，以 $w(t)\sqrt{W(t)}$ 作为权，
$$
|F(x)|^2\le
\left(\int_m^x |F'|^2w\sqrt W\,dt\right)
\left(\int_m^x\frac{dt}{w(t)\sqrt{W(t)}}\right)
=2\sqrt{W(x)}\int_m^x |F'|^2w\sqrt W\,dt .
$$
计算后一积分时利用 $W'=1/w$，$W(m)=0$；因 $w$ 在 $m$ 处连续且严格正，有 $W(t)\asymp t-m$ 当 $t\downarrow m$，利用原函数 $2\sqrt W$ 取极限，下端点的奇性可积。对于 $m<t<b$，需估计交换积分后出现的尾积分
$$
I(t)=\int_t^b \sqrt{W(x)}v(x)dx .
$$
由非负性可应用 Tonelli 定理：将 $\sqrt{W(x)}=\sqrt{W(t)}+\int_t^x W'(y)/(2\sqrt{W(y)})dy$ 代入，得到
$$
I(t)=\sqrt{W(t)}V(t)+\int_t^b\frac{W'(y)}{2\sqrt{W(y)}}V(y)dy.
$$
即使相关积分可能为无穷，这个恒等式也仍由 Tonelli 定理成立。利用 $V(y)\le B/W(y)$，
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
这证明充分性及常数上界。此处选取 $\sqrt W$，使交换积分后尾积分的上界含有可以约去的 $1/\sqrt W$。若改用不含该辅助权重的 Cauchy–Schwarz 不等式得到 $|F(x)|^2\le W(x)\int_m^x|F'|^2w$，交换后需要控制 $\int_t^b Wv$，仅有 $WV\le B$ 一般无法确保其有限。

## 117.3 中位点分割与 Muckenhoupt 判据

设 $\mu(dx)=\rho(x)dx$ 为开区间 $(a,b)$ 上的概率测度，端点可以为无穷，$\rho$ 在区间内连续且严格正。存在唯一中位点 $m$ 使左右半区的概率均为 $1/2$。定义
$$
\begin{aligned}
B_+&=\sup_{m<x<b}\left(\int_x^b\rho(t)dt\right)
\left(\int_m^x\frac{dt}{\rho(t)}\right),\\
B_-&=\sup_{a<x<m}\left(\int_a^x\rho(t)dt\right)
\left(\int_x^m\frac{dt}{\rho(t)}\right),\\
B_*&=\max(B_+,B_-).
\end{aligned}
$$
记 $C_P$ 为 Poincaré 不等式 $\operatorname{Var}_\mu f\le C_P\int|f'|^2d\mu$ 的最优常数，在所有属于 $L^2(\mu)$ 且局部绝对连续的函数上定义（导数能量有限）。则
$$
\boxed{\frac12 B_*\le C_P\le4B_*.}
$$
为证明上界，利用方差是以常数 $c$ 为中心的平方偏差积分的最小值，故 $\operatorname{Var}_\mu f\le\int|f-f(m)|^2d\mu$。在右半区使用上一节的 $w=v=\rho$、$F=f-f(m)$，左半区作坐标反射再应用同一结论。两侧相加后得到上界 $4B_*\int|f'|^2d\mu$。

为证明下界，取右侧任意 $x>m$，定义在左半区为零、右半区为 $F_x(t)=\int_m^{\min(t,x)}\rho(u)^{-1}du$ 的截断函数。它有界且在 $[m,x]$ 内导数能量恰为 $W(x)$，左侧为零。因为其非零集合的 $\mu$ 质量为 $1/2$，由 Cauchy–Schwarz 不等式得
$$
(\mu F_x)^2\le \tfrac12\mu(F_x^2),
\qquad \operatorname{Var}_\mu F_x\ge\tfrac12\mu(F_x^2).
$$
而记 $V(x)=\int_x^b\rho$、$W(x)=\int_m^x\rho^{-1}$，由尾区上函数恒等于 $W(x)$，得 $\mu(F_x^2)\ge V(x)W(x)^2$，故 $C_P\ge V(x)W(x)/2$。左侧同理，取上确界得下界。

因此 Poincaré 不等式成立当且仅当 $B_*$ 有限；这是一维的 Muckenhoupt 加权 Hardy 判据，并且不要求密度对数凸、对数凹或具有某种多项式形式。其中 $4B_*$ 一般只是上界，并非最优常数。

## 117.4 光滑测试函数、仿射变换与典型分布

若仅在有界光滑函数及有界导数类上假定 Poincaré 不等式，仍可借助必要性证明中的截断函数：其在有界过渡区 $[m,x]$ 上 Lipschitz，在过渡区间外取常数，因此可延为整实线有界 Lipschitz 函数。用紧支撑光滑概率核卷积逼近，函数一致收敛，导数在除两个折点外的区间内收敛且有统一界。测度绝对连续，故由支配收敛定理传递方差和能量。由此得到同样的判据。充分性已对更广的局部绝对连续函数类证明。

若将随机变量 $X$ 变为 $Y=cX+d$，其中 $c>0$，新概率密度 $\widetilde \rho(y)=\rho((y-d)/c)/c$，中位点 $\widetilde m=cm+d$。对应尾概率不变，倒密度积分换元后乘以 $c^2$，所以 $\widetilde B_\pm=c^2 B_\pm$。这与 $C_P$ 在平移伸缩下的平方尺度变换相符（第115章）。

考虑 $(0,1)$ 上的均匀概率测度，$m=1/2$，右侧 $V(x)=1-x,\ W(x)=x-1/2$，故 $B_+=1/16$（在 $x=3/4$ 最大），左侧亦同。判据给 $1/32\le C_P\le1/4$，由此可知谱隙严格为正。第107章的 Neumann–Wirtinger 不等式给上界，取 $f(x)=\cos(\pi x)$ 得等号，故最优常数为 $1/\pi^2$；这与所给上下界一致。

对于第116章的双边指数测度 $\rho(x)=e^{-|x|}/2$，$m=0$。在右侧
$$
V(x)=\tfrac12 e^{-x},\qquad W(x)=2(e^x-1),\qquad V(x)W(x)=1-e^{-x}.
$$
因此 $B_+=B_-=1$，常数上界为四，恰等于前章直接证明的最优 Poincaré 常数。因此一般上界中的系数四不能减小。

## 117.5 习题

<div data-mb-exercise="ch117-ex01">

对单侧 Hardy 不等式构造截断倒权积分的测试函数，证明 $C_H\ge B$，包括 $B$ 无穷的情形。

</div>
<div data-mb-exercise="ch117-ex02">

以倒权积分的平方根作为辅助权，应用 Cauchy–Schwarz 不等式证明尾积分估计及充分性 $C_H\le4B$。

</div>
<div data-mb-exercise="ch117-ex03">

证明以中位点分割的概率密度双侧判据与双侧 Poincaré 常数界，解释为何下界中的系数是 $1/2$。

</div>
<div data-mb-exercise="ch117-ex04">

说明仅采用光滑测试函数时，必要性仍成立，并计算伸缩后 $B_\pm$ 与最优常数的变化。

</div>
<div data-mb-exercise="ch117-ex05">

计算均匀概率和双边指数概率的 $B_\pm$，比较判据上下界与已知谱隙常数。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十七章)
