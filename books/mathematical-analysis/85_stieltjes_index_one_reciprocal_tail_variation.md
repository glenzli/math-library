# 第八十五章　Stieltjes 正则变化的单位指数与倒数尺度尾部

第83、84章研究正则变化指数介于零和一之间及指数为零时的 Stieltjes 渐近关系。本章讨论指数一的边界情形：原累积质量与积分部分不再渐近成正比，须考察以 $1/s$ 加权的右尾。通过倒数尺度变换，将加权右尾转化为新测度的累积质量，从而应用零指数 Abel 型与 Tauber 型定理。

## 85.1　倒数尺度的加权测度

设 $\rho\ne0$ 为 $(0,\infty)$ 上的正 Borel 测度、$\int(1+s)^{-1}d\rho(s)<\infty$，令 $I(x)=\int x/(x+s)d\rho(s)$。定义倒数尺度 $u=1/s$ 上的正测度 $\widetilde\rho$ 为 $s^{-1}d\rho(s)$ 的推前测度，即对非负 Borel 函数 $g$，

$$
\int g(u)\,d\widetilde\rho(u)=\int g(1/s)\frac{d\rho(s)}s.
$$

反演映射是 $(0,\infty)$ 上的 Borel 双射，$\widetilde\rho\ne0$。虽然 $s^{-1}d\rho(s)$ 总质量可能无穷，仍满足相应的加权可积条件：

$$
\int\frac{d\widetilde\rho(u)}{1+u}
=\int\frac{d\rho(s)}{1+s}<\infty.
$$

它的累积质量与积分部分分别为

$$
\widetilde R(z)=\widetilde\rho((0,z])=\int_{[1/z,\infty)}\frac{d\rho(s)}s,\qquad
\widetilde I(z)=\int\frac{z}{z+u}d\widetilde\rho(u)=z I(1/z).
$$

最后一个等式可通过代入 $u=1/s$ 验证：$z/(z+1/s)\cdot1/s=z/(1+zs)=1/(1/z+s)$，其积分为 $zI(1/z)$。进一步定义

$$
K(x)=\int_{[x,\infty)}\frac{d\rho(s)}s,\qquad H(x)=I(x)/x,
$$

则 $\widetilde R(z)=K(1/z)$、$\widetilde I(z)=H(1/z)$。在 $x>0$ 时 $K(x)<\infty$，因为 $s\ge x$ 时 $1/s\le(1+1/x)/(1+s)$。

## 85.2　单位指数的 Abel 型与 Tauber 型等价

**定理 85.1。** 在无穷端或零端，$I$ 以指数一正则变化，当且仅当 $K$ 在同一端点最终正且慢变；此时

$$
\boxed{I(x)\sim xK(x).}
$$

**证明。** $I$ 的指数一正则变化等价于 $H(x)=I(x)/x$ 慢变。作变量代换 $x=1/z$，无穷端与零端互换，慢变性仍为慢变性，因为乘子 $\lambda$ 被换成 $\lambda^{-1}$。故这等价于 $\widetilde I(z)$ 在互换后的端点慢变。由第84.2节 Abel 方向及第84.3节 Tauber 方向，$\widetilde I$ 慢变当且仅当 $\widetilde R$ 最终严格正且慢变，且任一条件成立时 $\widetilde I\sim\widetilde R$。还原变量 $x$，得到 $I(x)/x\sim K(x)$ 以及所述充要条件。

上述加权右尾包含下限 $x$ 处的原子，严格右尾 $K_>(x)=\int_{(x,\infty)}s^{-1}d\rho(s)$ 亦可用于刻画该条件。若 $K$ 慢变且最终正，因 $\lambda>1$ 时

$$
K(\lambda x)\le K_>(x)\le K(x),
$$

两侧除以 $K(x)$ 均趋一，故严格尾也慢变且与 $K$ 渐近相等。反之，若 $K_>$ 慢变且最终正，则 $K_>(x)\le K(x)\le K_>(x/\lambda)$，得到同样结论。不需要事先假定 $\rho$ 无原子。

## 85.3　紧化概率的端点集中与累积质量

定义 $R(x)=\rho((0,x])$。当 $I$ 在指定端点具有指数一时，另可证明

$$
\boxed{R(x)/I(x)\longrightarrow0.}
$$

沿用第83章的紧化概率 $\tau_x$，此时

$$
\int\frac2{1+y}d\tau_x(y)=I(2x)/I(x)\longrightarrow2.
$$

因为 $2-2/(1+y)=2y/(1+y)\ge y$ 对 $0\le y\le1$，便有 $\int y\,d\tau_x\to0$。由 Markov 不等式，对 $0<\delta\le1$ 有 $\tau_x([\delta,1])\le[2-I(2x)/I(x)]/\delta\to0$，故概率质量集中于 $y=0$，故 $\tau_x\Rightarrow\delta_0$。原累积质量的恢复公式给

$$
R(x)/I(x)=\int\mathbf1_{[1/2,1]}(y)y^{-1}d\tau_x(y)
\le2\tau_x([1/2,1])\longrightarrow0.
$$

对于同一紧化概率，指数零和一分别对应右、左端点上的 Dirac 极限，内部指数对应在开区间 $(0,1)$ 内具有连续密度的极限概率。因此指数一时应由加权尾部而非原累积质量刻画渐近首项。

还可由紧化概率直接恢复加权右尾：

$$
\frac{xK(x)}{I(x)}=\int_{[0,1]}\frac{\mathbf1_{[0,1/2]}(y)}{1-y}d\tau_x(y).
$$

在 $y=1$ 处定义右端积分函数为零。闭区间 $[0,1/2]$ 包含原概率 $\tau_x$ 的零质量端点 $0$，因此不影响等式。该式根据 $s\ge x$ 即 $t\ge1$ 对应 $y\le1/2$，且 $x/s=1/t$、$d\nu_x=(1+t)d\eta_x$ 得到。测试函数全局有界，且在集中点 $y=0$ 连续、取值一，故积分趋一，与定理 85.1 一致。

## 85.4　两端实例及常数、漂移的影响

零端取 $d\rho(s)=\mathbf1_{(0,1)}(s)ds$。对 $0<x<1$，$R(x)=x$、$K(x)=\log(1/x)$。直接积分得到

$$
I(x)=x\log(1+1/x)\sim x\log(1/x).
$$

故 $I$ 指数一而 $R/I\to0$；内部指数情形的常数比例不能直接推广至指数一。

无穷端取 $d\rho(s)=\mathbf1_{\{s\ge e\}}ds/[\log s]^2$。可积性由 $\int_e^\infty ds/[s(\log s)^2]=1$ 保证；当 $x\ge e$，$K(x)=1/\log x$，故 $I(x)\sim x/\log x$。同时 $R(x)=\int_e^x ds/(\log s)^2\sim x/(\log x)^2$：两者都趋于无穷：$x\ge2e$ 时 $R(x)\ge x/[2(\log x)^2]$。由 L’Hôpital 法则，后者函数的导数为 $(\log x)^{-2}(1-2/\log x)$，与 $R'(x)$ 之比趋一。比例 $R/I$ 也趋零。

若整个完全 Bernstein 函数为 $F(x)=a+bx+I(x)$，边界时必须区分已有常数及线性项。例如在无穷端，对任意此类表示，由支配收敛

$$
I(x)/x=\int\frac{d\rho(s)}{x+s}\longrightarrow0\quad(x\to\infty),
$$

因为 $x\ge1$ 时被 $(1+s)^{-1}$ 控制。因此若 $b>0$，$F(x)\sim bx$ 自动具有指数一，由此不能判定积分部分 $I$ 或尾部 $K$ 是否慢变。类似地，在零端 $I(x)\to0$，因为 $0<x\le1$ 时 $x/(x+s)\le1/(1+s)$（等价于 $xs\le s$），可应用支配收敛定理。若 $a>0$，则整个函数 $F(x)\to a$ 自动慢变。边界 Tauber 型定理针对积分部分。若由整个函数的边界指数推断表示测度的渐近性质，必须先辨明常数项或漂移项是否产生该指数。

## 85.5 习题

<div data-mb-exercise="ch85-ex01">

**习题 85.1（倒数尺度测度与变换）。** 构造倒数尺度测度 $\widetilde\rho$，核查其表示条件，并证明 $\widetilde R(z)=K(1/z)$、$\widetilde I(z)=zI(1/z)$。

</div>

<div data-mb-exercise="ch85-ex02">

**习题 85.2（单位指数与加权尾的等价）。** 利用第84章定理证明单位指数与加权尾部慢变的双向等价；证明闭尾和严格尾慢变时可相互替代。

</div>

<div data-mb-exercise="ch85-ex03">

**习题 85.3（紧化概率的左端点集中）。** 从尺度二的变换读数直接证明单位指数下的紧化概率集中于零，并推导 $R(x)/I(x)\to0$ 及 $xK(x)/I(x)\to1$。

</div>

<div data-mb-exercise="ch85-ex04">

**习题 85.4（两类加权尾的计算）。** 分别对均匀截断 Lebesgue 密度及无穷端对数密度例子验证积分条件、求 $K$ 与 $I$ 的首项，计算 $R/I$ 极限。

</div>

<div data-mb-exercise="ch85-ex05">

**习题 85.5（边界指数与非积分项）。** 证明任一允许的测度满足 $I(x)/x\to0$ 于无穷端及 $I(x)\to0$ 于零端。构造一个整体函数 $F$ 具有边界指数一、积分部分却不是指数一的例子，并说明相似的零端指数零现象。

</div>

[本章习题解答](SOLUTIONS.md#第八十五章)
