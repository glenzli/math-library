# 第一百章 Bernstein 势测度、预解恒等式与正则变化尺度

前若干章以 Bernstein 指数卷积半群研究了不同尺度下的概率分布与小偏差。现在不再固定半群时间，而是对所有时间加权积分：每个空间位置由全时间的平均占据质量确定，所得势测度与预解算子是卷积演化和积分方程之间的桥梁。本章建立这些测度的严格存在性、预解恒等式、完全 Bernstein 情形的密度结构，并直接由正则变化与 Laplace 变换推导它们在两端的精确尺度。

## 100.1 带时间折扣的势测度

设 $\psi$ 为非零 Bernstein 函数，沿用第69章表示

$$
\psi(\lambda)=a+b\lambda+\int_{(0,\infty)}(1-e^{-\lambda s})\,d\nu(s),
\qquad a,b\ge0.
$$

第70章构造了半轴上的次概率卷积半群 $\mu_t$，其 Laplace 变换为 $e^{-t\psi(\lambda)}$，总质量为 $e^{-ta}$。由半群的弱连续性，$t\mapsto\mu_t(A)$ 对每个 Borel 集 $A$ 都可测：对于有界连续测试函数显然成立，进一步用单调类定理即可推广（开集指标可由连续函数单调逼近）。

对 $z\ge0$，定义势测度

$$
U_z(A)=\int_0^\infty e^{-zt}\mu_t(A)\,dt,
\qquad A\subset[0,\infty)\text{ 为 Borel 集}.
$$

非负积分及单调收敛保证它的可列可加性，且对 $\lambda>0$，Tonelli 给

$$
\widehat U_z(\lambda)=\int e^{-\lambda x}\,dU_z(x)
=\int_0^\infty e^{-t(z+\psi(\lambda))}dt
=\frac1{z+\psi(\lambda)}.
$$

由于非零 Bernstein 函数在 $\lambda>0$ 严格正，该变换有限。特别

$$
U_z([0,R])\le\frac{e^{\lambda R}}{z+\psi(\lambda)}<\infty
$$

对每个 $R<\infty$ 成立，故 $U_z$ 是局部有限测度。总质量由 $\lambda\downarrow0$ 的单调收敛得到 $1/(z+a)$：当 $z+a=0$ 时解释为无穷。即使 $U_0$ 总质量无穷，有限空间区间的质量仍有定义。

我们反复使用局部有限测度的变换唯一性：若两个正测度有相等且有限的全正轴 Laplace 变换，对任意固定 $\lambda_0>0$ 乘以 $e^{-\lambda_0 x}$ 得到有限测度，后者有相等的全部非负参数 Laplace 变换。推前到 $v=e^{-x}\in[0,1]$ 并比较各非负整数矩，由多项式一致逼近得到测度相同，撤销正权也就得到原测度相同。对于由有限变换正测度之差构成的有号测度，同样通过有限加权有号测度使用这一论证。

## 100.2 预解恒等式

令 $0\le z<w$。因为对任意 $t\ge0$，$e^{-zt}\ge e^{-wt}$，所以 $U_z-U_w$ 可定义为一个正测度，其 Laplace 变换为

$$
\frac1{z+\psi(\lambda)}-\frac1{w+\psi(\lambda)}
=\frac{w-z}{(z+\psi(\lambda))(w+\psi(\lambda))}.
$$

右侧恰是 $(w-z)U_z*U_w$ 的 Laplace 变换，且卷积局部有限，因为其质量在 $[0,R]$ 上不超过两者在同一区间质量的乘积。因此由唯一性，

$$
\boxed{U_z-U_w=(w-z)U_z*U_w.}
$$

也可直接从半群推出：把卷积写成 $\int_0^\infty\int_0^\infty e^{-zt-ws}\mu_{t+s}\,dt\,ds$，令 $r=t+s$，内层面积权重为

$$
\int_0^r e^{-zt-w(r-t)}dt
=\frac{e^{-zr}-e^{-wr}}{w-z}.
$$

该式除以分母得到同一结论。此推导说明预解恒等式不是 Laplace 变换中的偶然分式计算，而是时间半群的加法结构。

更一般地，对每个整数 $k\ge1$，有

$$
U_z^{*k}=\int_0^\infty \frac{t^{k-1}}{(k-1)!}e^{-zt}\mu_t\,dt.
$$

由重复卷积和半群可直接得到；也可观察右侧 Laplace 变换是 Gamma 积分 $(z+\psi(\lambda))^{-k}$，与左侧完全相同。于是时间的高阶加权积分恰对应空间势测度的卷积幂。

## 100.3 完全 Bernstein 情形的势密度

再假设 $\psi$ 是非零完全 Bernstein 函数。由第75章的倒数对偶，$1/(z+\psi)$ 是 Stieltjes 函数，故存在非负常数 $A_z,B_z$ 和正测度 $\rho_z$ 于 $(0,\infty)$，满足

$$
\frac1{z+\psi(\lambda)}
=\frac{A_z}{\lambda}+B_z+
\int_{(0,\infty)}\frac{d\rho_z(r)}{\lambda+r},
\qquad
\int \frac{d\rho_z(r)}{1+r}<\infty.
$$

用 $1/(\lambda+r)=\int_0^\infty e^{-(\lambda+r)x}dx$，Tonelli 表明该变换对应的正测度为

$$
U_z=B_z\delta_0+u_z(x)\,dx,\qquad
u_z(x)=A_z+\int_{(0,\infty)}e^{-rx}\,d\rho_z(r),\quad x>0.
$$

由变换唯一性，这正是第100.1节定义的势测度。密度 $u_z$ 完全单调：对任意固定正区间的内部，$r^k e^{-rx}$ 受关于 $(1+r)^{-1}$ 的常数倍控制，故可在积分下任意阶求导，并得 $(-1)^ku_z^{(k)}(x)\ge0$。

常数项 $B_z$ 是原点原子质量。从 $\widehat U_z(\lambda)$ 令 $\lambda\to\infty$，对局部有限测度可用固定正参数的指数变换作为支配，得到

$$
B_z=\frac1{z+\psi(\infty)}
$$

（当 $\psi(\infty)=\infty$ 时等于零）。若 $\psi$ 有界，则由 Lévy 表示的单调收敛知 $b=0$ 且 $\nu$ 总质量有限；其原子项反映了有限跳跃半群在零处的停留，并非可以随意删除的常数。

由 Stieltjes 表示乘 $\lambda$ 后令 $\lambda\downarrow0$，积分项通过 $\lambda/(\lambda+r)\le 1/(1+r)$（$0<\lambda\le1$）支配趋零，故

$$
A_z=\lim_{\lambda\downarrow0}\frac{\lambda}{z+\psi(\lambda)}
=\begin{cases}
0,&z+a>0,\\
1/\psi'(0+),&z=a=0.
\end{cases}
$$

在后一情形 $\psi'(0+)=b+\int s\,d\nu(s)>0$，允许无穷，此时倒数为零；等式由 $(1-e^{-\lambda s})/\lambda\to s$ 的单调收敛得出。密度的极限 $\lim_{x\to\infty}u_z(x)=A_z$ 也由正指数积分的支配收敛得到。完全单调结构从而给出整个势密度的平滑性、单调性及两端常数。

## 100.4 正则变化与势累积量

令 $U=U_0$。若 $\psi$ 在无穷远或零点处正则变化，指标为 $\alpha\in[0,1]$，则按定义对每个 $\lambda>0$ 有 $\psi(\lambda q)/\psi(q)\to\lambda^\alpha$，其中 $q\to\infty$ 或 $q\downarrow0$。在对应的空间尺度 $x=1/q$，定义正测度

$$
M_x(A)=\psi(1/x)U(xA).
$$

其 Laplace 变换趋于

$$
\int e^{-\lambda y}dM_x(y)=\frac{\psi(1/x)}{\psi(\lambda/x)}
\longrightarrow\lambda^{-\alpha}.
$$

当 $\alpha>0$，极限变换对应测度 $y^{\alpha-1}dy/\Gamma(\alpha)$；当 $\alpha=0$，对应 $\delta_0$。为了严格从变换获得有限区间质量，而不只陈述形式上的 Laplace 反演，定义有限测度 $dN_x(y)=e^{-y}dM_x(y)$。其总质量恰为1。以 $v=e^{-y}$ 推前到 $[0,1]$，非负整数阶矩为

$$
\int v^k\,dN_x=\frac{\psi(1/x)}{\psi((k+1)/x)}
\to(k+1)^{-\alpha}.
$$

这些恰是上述极限测度乘 $e^{-y}$ 后的推前矩；极限总质量一。因此由多项式稠密性，推前测度弱收敛。对任意 $t>0$，函数 $v^{-1}\mathbf1_{[e^{-t},1]}(v)$ 是有界（在区间外记为零）的测试函数，仅在 $v=e^{-t}$ 可能不连续，而极限推前测度在那里无原子：$\alpha>0$ 时原测度有密度，$\alpha=0$ 时原子只在 $v=1$。故

$$
M_x([0,t])\longrightarrow
\begin{cases}
t^\alpha/\Gamma(1+\alpha),&\alpha>0,\\
1,&\alpha=0.
\end{cases}
$$

取 $t=1$，得到统一 Abel–Tauber 型首项

$$
\boxed{U([0,x])\sim\frac1{\Gamma(1+\alpha)\psi(1/x)}.}
$$

该结论在所选的对应端点成立，不要求 $\psi$ 完全 Bernstein。

## 100.5 从势累积量到势密度

现在假设完全 Bernstein 且 $\alpha>0$。由前式，累积量 $G(x)=U([0,x])$ 在对应端点正则变化，指数为 $\alpha$。上一节的势密度 $u=u_0$ 非增。固定 $h>1$，$0<l<1$，由平均值夹逼

$$
\frac{G(hx)-G(x)}{(h-1)x}\le u(x)\le
\frac{G(x)-G(lx)}{(1-l)x}.
$$

原点可能的原子在这些正长度区间差中自动抵消。除以 $G(x)/x$，在所选端点取下极限和上极限，再令 $h\downarrow1,l\uparrow1$，两差商均趋于 $\alpha$。因而

$$
u(x)\sim
\frac{\alpha}{x\Gamma(1+\alpha)\psi(1/x)}
=\frac1{\Gamma(\alpha)x\psi(1/x)}.
$$

例如 $\psi(\lambda)=\lambda^\alpha$（$0<\alpha\le1$）给 $U(dx)=x^{\alpha-1}dx/\Gamma(\alpha)$，两种首项都是精确恒等式。指标 $\alpha=0$ 时夹逼的常数为零，只得到 $u(x)=o(G(x)/x)$，不能把上述密度首项中的 $1/\Gamma(\alpha)$ 直接当成非零渐近常数。这个边界说明单调差商的作用与限度。

## 习题

<div data-mb-exercise="ch100-ex01">

证明 $U_z$ 局部有限，并计算其总质量、原点原子质量。对 $\psi(\lambda)=a+b\lambda$、$b>0$ 直接求出 $U_z$。

</div>
<div data-mb-exercise="ch100-ex02">

独立利用半群的双积分证明预解恒等式。解释 $z=0,a=0$ 时总质量无穷为何不影响局部等式。

</div>
<div data-mb-exercise="ch100-ex03">

对完全 Bernstein 函数 $\psi(\lambda)=\lambda/(1+\lambda)$，分别求 $U_0$ 与 $U_z$（$z>0$）的原子和势密度，核对总质量。

</div>
<div data-mb-exercise="ch100-ex04">

证明 $U_z^{*k}$ 的时间加权积分恒等式，并对 $\psi(\lambda)=\lambda^\alpha$（$0<\alpha\le1$）、$z=0$ 显式计算卷积幂。

</div>
<div data-mb-exercise="ch100-ex05">

设完全 Bernstein 指数 $\psi(\lambda)=\lambda^\alpha+\lambda^\beta$，$0<\alpha<\beta\le1$。求 $U([0,x])$ 和 $u(x)$ 在零点与无穷远的精确首项；说明原点原子为何为零。

</div>

[本章习题解答](SOLUTIONS.md#第一百章)
