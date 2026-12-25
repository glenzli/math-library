# 第二十九章　只在原点放一个热汇，怎样求整个格上的剩余质量

上一章计算了一个格点被反复访问时，占据时间会怎样积累。现在让这个点吸收热：只有经过原点的质量才会衰减，而且在原点停得越久，吸收就越充分。尽管整个无限格上的分布会改变，这个改动在算子上只发生在一个坐标。关键是把历次经过原点的等待折成一次卷积；变换后，剩余总量只需要两个自由 Green 值就能算出，也能直接区分最终会完全吸收和最终仍有余量的情形。

## 29.1　吸收时钟只在原点走

沿用[第二十八章](28_lattice_recurrence_and_massive_green_asymptotics.md)的最近邻游走，每条边的速率为 $\kappa>0$。设吸收强度 $q>0$，累积的原点占据时间为 $A_t=\int_0^t\mathbf 1_{\{X_s=0\}}\,ds$。在路径上独立选一个速率为 $q$ 的指数变量 $\xi$，当 $A_t$ 首次达到 $\xi$ 时吸收。这样条件于整条路径，在时间 $t$ 仍留下的质量恰为 $e^{-q A_t}$。

记 $S_x(t)=\mathbb E_x e^{-q A_t}$，以及到达 $y$ 的保留核 $p_t^{(q)}(x,y)=\mathbb E_x[e^{-qA_t}\mathbf1_{\{X_t=y\}}]$。因此 $\sum_y p_t^{(q)}(x,y)=S_x(t)$，其值在 $[0,1]$ 且随时间非增。沿路径积分 $d(e^{-qA_t})/dt$，由 Tonelli 可得
$$
                  1-S_x(t)=q\int_0^t p_s^{(q)}(x,0)\,ds .
\tag{29.1}
$$
这说的是瞬时流失只发生在原点，不是整个格同时以指数速率均匀衰减。

## 29.2　在变换域中，一处吸收只改一个分母

自由核 $p_t(x,y)$ 按平移和反演对称，记 $G_\mu(x)=\int_0^\infty e^{-\mu t}p_t(x,0)\,dt$。剩余总量的变换写作 $\widehat S_x(\mu)=\int_0^\infty e^{-\mu t}S_x(t)\,dt$。

**定理 29.1（单点热汇的剩余量变换）。** 对 $\mu>0$，有
$$
  \int_0^\infty e^{-\mu t}p_t^{(q)}(x,0)\,dt
        =\frac{G_\mu(x)}{1+qG_\mu(0)},\qquad
  \mu\widehat S_x(\mu)
        =\frac{q^{-1}+G_\mu(0)-G_\mu(x)}{q^{-1}+G_\mu(0)}.
\tag{29.2}
$$

**证明。** 固定 $t$，沿路径对 $s\mapsto e^{-q\int_s^t\mathbf1_{\{X_u=0\}}du}$ 积分给
$$
  e^{-qA_t}=1-q\int_0^t \mathbf1_{\{X_s=0\}}
           e^{-q\int_s^t\mathbf1_{\{X_u=0\}}du}\,ds .
$$
乘 $\mathbf1_{\{X_t=y\}}$，再对前半段条件化；在 $X_s=0$ 时，之后按从原点出发的独立 Markov 演化，用到的是吸收核，故
$$
 p_t^{(q)}(x,y)=p_t(x,y)-q\int_0^t p_s(x,0)p_{t-s}^{(q)}(0,y)\,ds .
$$
取 $y=0$、从 $x=0$ 解变换方程，得到 $\widehat p_\mu^{(q)}(0,0)=G_\mu(0)/(1+qG_\mu(0))$；代回一般 $x$ 的方程即得第一式。卷积变换可用 Tonelli，因为卷积项非负且变换有限。式 (29.1) 的变换给 $\mu\widehat S_x=1-q\widehat p_\mu^{(q)}(x,0)$，整理即得第二式。$\square$

## 29.3　起点的影响来自两个 Green 值的有限差

记 $D_\mu(x)=G_\mu(0)-G_\mu(x)$。用第27章的自由 Fourier 核，写 $\lambda(\theta)=2\kappa\sum_{j=1}^d(1-\cos\theta_j)$，则
$$
 D_\mu(x)=\frac{1}{(2\pi)^d}\int_{[-\pi,\pi]^d}
        \frac{1-\cos(x\cdot\theta)}{\mu+\lambda(\theta)}\,d\theta .
\tag{29.3}
$$
分子在零点是 $O(|\theta|^2)$，$\lambda(\theta)$ 在附近有正的平方下界；远离零点分母有统一正下界。因此 $D_\mu(x)\to D(x)<\infty$，其值由 (29.3) 令 $\mu=0$ 得到。$x\ne0$ 时分子不在全域为零，故 $D(x)>0$；$D(0)=0$。

由于 $\mu\widehat S_x(\mu)=\int_0^\infty e^{-u}S_x(u/\mu)\,du$，又 $S_x$ 有有限极限，这个变换在 $\mu\downarrow0$ 时趋于 $S_x(\infty)$。所以在一维和二维，$G_\mu(0)$ 发散而分子有界，全部质量最终吸收。三维及以上则
$$
 S_x(\infty)=1-\frac{q G_0(x)}{1+qG_0(0)}
             =\frac{q^{-1}+D(x)}{q^{-1}+G_0(0)}>0 .
\tag{29.4}
$$
复返性决定是否有最终余量，但两个 Green 值在原点附近的精确量级还决定衰减速度。

## 习题

<div data-mb-exercise="ch29-ex01">

**29.1　吸收项设得极弱。** 固定 $\mu>0$，求 $\mu\widehat S_x(\mu)$ 在 $q\downarrow0$ 时的前两项，并解释导数的符号。

</div>

<div data-mb-exercise="ch29-ex02">

**29.2　最近一步的 Green 差不用做谱积分。** 设 $e$ 是一个单位格向量。从自由解算子在原点的方程推导 $D(e)=1/(2d\kappa)$。

</div>

<div data-mb-exercise="ch29-ex03">

**29.3　一维从原点走远 $m$ 格，差值增加多少？** 解自由变换的离散递推，证明一维下
$$
 G_\mu(x)=G_\mu(0)r^{|x|},\qquad
 r=\frac{2\kappa+\mu-\sqrt{\mu(\mu+4\kappa)}}{2\kappa},
$$
并求 $D(x)$。

</div>

<div data-mb-exercise="ch29-ex04">

**29.4　三维从热汇所在点开始。** 若 $d=3$ 且 $G_0(0)=g$，求最终保留的质量比例，并讨论其对吸收强度 $q$ 的依赖。

</div>

<div data-mb-exercise="ch29-ex05">

**29.5　无限快的热汇。** 对 $x\ne0$，令 $T_0$ 为首次到原点的时间。用强 Markov 性证明 $\mathbb E_x[e^{-\mu T_0};T_0<\infty]=G_\mu(x)/G_\mu(0)$，并核对 $q\to\infty$ 时 (29.2) 的结果。

</div>

[查看本章题解](SOLUTIONS.md#第二十九章)
