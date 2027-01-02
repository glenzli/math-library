# 第一百章　Bernstein 势测度、预解恒等式与正则变化渐近

前述各章研究 Bernstein 指数所确定的卷积半群及其尺度极限。本章对半群测度沿时间作加权积分，建立势测度和预解恒等式，并讨论完全 Bernstein 情形的势密度结构。最后利用 Laplace 变换和正则变化，确定势累积量及势密度在对应端点的渐近首项。

## 100.1　带折扣的势测度

设 $\psi$ 为非零 Bernstein 函数，采用第69章的 Lévy 积分表示

$$
\psi(\lambda)=a+b\lambda+\int_{(0,\infty)}(1-e^{-\lambda s})\,d\nu(s),\qquad a,b\ge0,\quad\int(1\wedge s)d\nu(s)<\infty .
$$

第70章构造了半轴上的次概率卷积半群 $\mu_t$，其 Laplace 变换为 $e^{-t\psi(\lambda)}$，总质量为 $e^{-ta}$。由半群的弱连续性，$t\mapsto\mu_t(A)$ 对每个 Borel 集 $A$ 都可测：对有界连续测试函数的积分，该性质由弱连续性成立。半轴的相对开集指标可由有界连续函数单调逼近；可测集合类在补集和互不相交可列并下封闭（总质量 $e^{-ta}$ 可测），由 Dynkin 类定理推广至全体 Borel 集。于是 $\mu_t$ 是时间变量的次概率测度核。

对 $z\ge0$，定义势测度

$$
U_z(A)=\int_0^\infty e^{-zt}\mu_t(A)\,dt,
\qquad A\subset[0,\infty)\text{ 为 Borel 集}.
$$

由单调收敛定理可知该非负集函数可列可加，且对 $\lambda>0$，由 Tonelli 定理得

$$
\widehat U_z(\lambda)=\int e^{-\lambda x}\,dU_z(x)
=\int_0^\infty e^{-t(z+\psi(\lambda))}dt
=\frac1{z+\psi(\lambda)}.
$$

由于非零 Bernstein 函数在 $\lambda>0$ 严格正，该变换有限。特别

$$
U_z([0,R])\le\frac{e^{\lambda R}}{z+\psi(\lambda)}<\infty
$$

对每个 $R<\infty$ 成立，故 $U_z$ 是局部有限测度。令 $\lambda\downarrow0$，由单调收敛得到总质量 $1/(z+a)$：当 $z+a=0$ 时解释为无穷。即使 $U_0$ 总质量无穷，有限空间区间的质量仍有定义。

下文将反复使用局部有限测度的 Laplace 变换唯一性：若两个正测度在整个正实轴上具有相同的有限 Laplace 变换，对任意固定 $\lambda_0>0$ 乘以 $e^{-\lambda_0 x}$ 得到有限测度，所得有限测度具有相同的全部非负参数 Laplace 变换。推前到 $v=e^{-x}\in[0,1]$ 并比较各非负整数矩，由多项式一致逼近得到测度相同，去掉严格正的权函数也就得到原测度相同。对于由有限变换正测度之差构成的局部有号测度（分离其可能无限的正负总质量），同样通过有限加权有号测度使用这一论证。

## 100.2　预解恒等式与势卷积幂

令 $0\le z<w$。因为对任意 $t\ge0$，$e^{-zt}\ge e^{-wt}$，所以以 $\int_0^\infty(e^{-zt}-e^{-wt})\mu_t\,dt$ 定义局部有限正测度 $U_z-U_w$，避免在具有无限总质量的集合上作 $\infty-\infty$，其 Laplace 变换为

$$
\frac1{z+\psi(\lambda)}-\frac1{w+\psi(\lambda)}
=\frac{w-z}{(z+\psi(\lambda))(w+\psi(\lambda))}.
$$

右端为 $(w-z)U_z*U_w$ 的 Laplace 变换（由 Tonelli），且卷积局部有限，因为其质量在 $[0,R]$ 上不超过两者在同一区间质量的乘积。因此由唯一性，

$$
\boxed{U_z-U_w=(w-z)U_z*U_w.}
$$

也可直接从半群推出：把卷积写成 $\int_0^\infty\int_0^\infty e^{-zt-ws}\mu_{t+s}\,dt\,ds$，令 $r=t+s$，内层面积权重为

$$
\int_0^r e^{-zt-w(r-t)}dt
=\frac{e^{-zr}-e^{-wr}}{w-z}.
$$

因此得到相同的预解恒等式。该推导直接反映卷积半群的时间加法性质。

更一般地，对每个整数 $k\ge1$，有

$$
U_z^{*k}=\int_0^\infty \frac{t^{k-1}}{(k-1)!}e^{-zt}\mu_t\,dt.
$$

右端定义局部有限测度（其 Laplace 变换有限）。该式可由重复卷积及半群性质得到；也可直接计算右端的 Laplace 变换为 Gamma 积分 $(z+\psi(\lambda))^{-k}$，与左侧完全相同。于是时间的高阶加权积分对应于空间势测度的卷积幂。

## 100.3　完全 Bernstein 函数的势密度

再假设 $\psi$ 是非零完全 Bernstein 函数。由第75章的倒数对偶，$1/(z+\psi)$ 是 Stieltjes 函数，故存在非负常数 $A_z,B_z$ 和正测度 $\rho_z$ 于 $(0,\infty)$，满足

$$
\frac1{z+\psi(\lambda)}
=\frac{A_z}{\lambda}+B_z+
\int_{(0,\infty)}\frac{d\rho_z(r)}{\lambda+r},
\qquad
\int \frac{d\rho_z(r)}{1+r}<\infty.
$$

用 $1/(\lambda+r)=\int_0^\infty e^{-(\lambda+r)x}dx$，利用 Tonelli 定理知该变换对应的正测度为

$$
U_z=B_z\delta_0+u_z(x)\,dx,\qquad
u_z(x)=A_z+\int_{(0,\infty)}e^{-rx}\,d\rho_z(r),\quad x>0.
$$

由变换唯一性，该测度即为第100.1节定义的势测度。密度 $u_z$ 完全单调：在任意紧正区间 $[x_0,x_1]$（$x_0>0$）上，对整数 $k\ge0$，$r^ke^{-rx}\le (1+r)^{-1}\sup_{r\ge0}(1+r)r^ke^{-x_0r}$；该上确界有限，故可在积分号下任意阶求导，并得 $(-1)^ku_z^{(k)}(x)\ge0$。

常数项 $B_z=U_z(\{0\})$ 是原点原子质量。从 $\widehat U_z(\lambda)$ 令 $\lambda\to\infty$，对局部有限测度采用固定正参数的指数权作为可积控制函数，得到

$$
B_z=\frac1{z+\psi(\infty)}
$$

（当 $\psi(\infty)=\infty$ 时等于零）。若 $\psi$ 有界，则由 Lévy 表示的单调收敛知 $b=0$ 且 $\nu$ 总质量有限；该原子项与有限跳跃半群在原点的质量相对应，不可随意省略。

由 Stieltjes 表示乘 $\lambda$ 后令 $\lambda\downarrow0$，积分项由 $\lambda/(\lambda+r)\le 1/(1+r)$（$0<\lambda\le1$）控制，因支配收敛而趋于零，故

$$
A_z=\lim_{\lambda\downarrow0}\frac{\lambda}{z+\psi(\lambda)}
=\begin{cases}
0,&z+a>0,\\
1/\psi'(0+),&z=a=0.
\end{cases}
$$

在后一情形 $\psi'(0+)=b+\int s\,d\nu(s)>0$，允许无穷，此时倒数为零；等式由 $(1-e^{-\lambda s})/\lambda\to s$ 的单调收敛得出。密度的极限 $\lim_{x\to\infty}u_z(x)=A_z$ 同样由支配收敛定理得到。由完全单调性得到整个势密度的平滑性、单调性及两端常数。

## 100.4　正则变化下的势累积量

令 $U=U_0$。若 $\psi$ 在无穷端或零端正则变化，指数为 $\alpha\in[0,1]$，则按定义对每个 $\lambda>0$ 有 $\psi(\lambda q)/\psi(q)\to\lambda^\alpha$，其中 $q\to\infty$ 或 $q\downarrow0$。在对应的空间尺度 $x=1/q$，定义正测度

$$
M_x(A)=\psi(1/x)U(xA).
$$

其 Laplace 变换趋于

$$
\int e^{-\lambda y}dM_x(y)=\frac{\psi(1/x)}{\psi(\lambda/x)}
\longrightarrow\lambda^{-\alpha}.
$$

当 $\alpha>0$，极限变换对应测度 $y^{\alpha-1}dy/\Gamma(\alpha)$；当 $\alpha=0$，对应 $\delta_0$。为由 Laplace 变换严格恢复有限区间上的累积质量，定义概率测度 $dN_x(y)=e^{-y}dM_x(y)$，其总质量为一。以 $v=e^{-y}$ 推前到 $[0,1]$，记推前概率为 $\tau_x=(e^{-\cdot})_*N_x$。其非负整数阶矩为

$$
\int_{[0,1]}v^k\,d\tau_x(v)=\frac{\psi(1/x)}{\psi((k+1)/x)}
\to(k+1)^{-\alpha}.
$$

这些极限值等于候选测度乘 $e^{-y}$ 后的推前矩（$\alpha>0$ 用 Gamma 积分，$\alpha=0$ 则推前概率为 $\delta_1$）；候选加权概率的总质量为一。因此由多项式稠密性，推前测度弱收敛。对任意 $t>0$，函数 $v^{-1}\mathbf1_{[e^{-t},1]}(v)$ 等于 $[e^{-t},1]$ 上的 $1/v$，在其余点（包括 $v=0$）定义为零，因此是有界 Borel 测试函数，仅在 $v=e^{-t}$ 可能不连续，而极限推前测度在那里无原子：$\alpha>0$ 时原测度有密度，$\alpha=0$ 时原子只在 $v=1$。故

$$
M_x([0,t])\longrightarrow
\begin{cases}
t^\alpha/\Gamma(1+\alpha),&\alpha>0,\\
1,&\alpha=0.
\end{cases}
$$

取 $t=1$，得到统一的 Abel–Tauber 型渐近首项

$$
\boxed{U([0,x])\sim\frac1{\Gamma(1+\alpha)\psi(1/x)}.}
$$

该结论在所选的对应端点成立，不要求 $\psi$ 完全 Bernstein。

## 100.5　由势累积量恢复势密度

以下假设 $\psi$ 为非零完全 Bernstein 函数，并先考虑 $0<\alpha\le1$。由前式，累积量 $G(x)=U([0,x])$ 在对应端点正则变化，指数为 $\alpha$。第100.3节的势密度 $u=u_0$ 非增。固定 $h>1$，$0<l<1$，由单调性得到前后区间平均值的夹逼

$$
\frac{G(hx)-G(x)}{(h-1)x}\le u(x)\le
\frac{G(x)-G(lx)}{(1-l)x}.
$$

原点可能的原子在这些正长度区间差中相消。除以 $G(x)/x$，在所选端点取下极限和上极限，再令 $h\downarrow1,l\uparrow1$，两差商均趋于 $\alpha$。因而

$$
u(x)\sim
\frac{\alpha}{x\Gamma(1+\alpha)\psi(1/x)}
=\frac1{\Gamma(\alpha)x\psi(1/x)}.
$$

例如 $\psi(\lambda)=\lambda^\alpha$（$0<\alpha\le1$）给出 $U(dx)=x^{\alpha-1}dx/\Gamma(\alpha)$，两个渐近首项在此情形均为精确等式。若 $\alpha=0$，第100.4节的结论仍保证 $G$ 最终严格正且慢变，可用同一差商夹逼；此时夹逼的常数为零，只得到 $u(x)=o(G(x)/x)$，不能把上述密度首项中的 $1/\Gamma(\alpha)$ 直接当成非零渐近常数。该边界情形表明单调差商只能给出小量关系，不能给出非零首项。

## 100.6　习题

<div data-mb-exercise="ch100-ex01">

**习题 100.1（势测度的质量与线性实例）。** 证明 $U_z$ 局部有限，并计算其总质量、原点原子质量。对 $\psi(\lambda)=a+b\lambda$、$b>0$ 直接求出 $U_z$。

</div>
<div data-mb-exercise="ch100-ex02">

**习题 100.2（半群积分与预解恒等式）。** 独立利用半群的双积分证明预解恒等式。解释 $z=0,a=0$ 时总质量无穷为何不影响局部等式。

</div>
<div data-mb-exercise="ch100-ex03">

**习题 100.3（有界完全 Bernstein 势测度）。** 对完全 Bernstein 函数 $\psi(\lambda)=\lambda/(1+\lambda)$，分别求 $U_0$ 与 $U_z$（$z>0$）的原子和势密度，核对总质量。

</div>
<div data-mb-exercise="ch100-ex04">

**习题 100.4（势卷积幂及 Gamma 公式）。** 证明 $U_z^{*k}$ 的时间加权积分恒等式，并对 $\psi(\lambda)=\lambda^\alpha$（$0<\alpha\le1$）、$z=0$ 显式计算卷积幂。

</div>
<div data-mb-exercise="ch100-ex05">

**习题 100.5（混合幂的势密度渐近）。** 设完全 Bernstein 指数 $\psi(\lambda)=\lambda^\alpha+\lambda^\beta$，$0<\alpha<\beta\le1$。求 $U([0,x])$ 和 $u(x)$ 在零点与无穷远的精确首项；说明原点原子为何为零。

</div>

[本章习题解答](SOLUTIONS.md#第一百章)
