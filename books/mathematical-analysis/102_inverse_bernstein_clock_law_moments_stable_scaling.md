# 第一百零二章　逆 Bernstein 时钟的分布、矩与稳定尺度极限

前两章通过 Bernstein 卷积半群及势测度研究了卷积互逆关系。本章考察逆时钟的一维分布，即由给定空间阈值确定达到阈值所需时间的分布。直接从卷积半群构造这一概率族，不预先要求路径构造，证明其双重 Laplace 公式、正阶矩公式及正则变化下的尺度极限。

## 102.1　由卷积半群构造逆时钟分布

设 $\psi$ 为非零 Bernstein 函数，$\mu_s$ 为第70章的次概率卷积半群，即 $\widehat\mu_s(\lambda)=e^{-s\psi(\lambda)}$，总质量为 $e^{-sa}$，其中 $a=\psi(0+)\ge0$，以下以 $\psi(0)=a$ 记连续延拓。对固定阈值 $t>0$，定义

$$
S_t(s)=\mu_s([0,t)),\qquad s\ge0.
$$

由半群性质，对于 $h\ge0$，

$$
\mu_{s+h}([0,t))=\int_{[0,\infty)}\mu_s([0,t-y))\,d\mu_h(y)
\le\mu_s([0,t)).
$$

约定上界小于或等于零的区间为空集，且 $\mu_h$ 总质量不超过一。因此 $S_t$ 非增。该函数亦右连续：由第70章的弱连续性（有限测度；也可在紧化空间补上杀灭质量以得到概率），对相对开集 $[0,t)$ 应用 Portmanteau 下半连续性给 $\liminf_{h\downarrow0}S_t(s+h)\ge S_t(s)$，而非增性给相反方向的上界。因为 $\mu_0=\delta_0$，$S_t(0)=1$；同时对任意 $\lambda>0$，

$$
0\le S_t(s)\le e^{\lambda t-s\psi(\lambda)}\longrightarrow0
\quad(s\to\infty).
$$

故它确定一个集中于 $(0,\infty)$ 的概率测度 $\eta_t$（因为 $S_t(0)=1$ 且 $S_t(s)\to0$）的生存函数：

$$
\mathbb P(E_t>s)=S_t(s),\qquad \mathcal L(E_t)=\eta_t.
$$

该式给出达到阈值的逆时钟的一维分布。如果已经构造具有非减右连续路径的从属过程 $D_s$，将杀灭后的状态记为无穷远，那么取 $E_t=\inf\{s\ge0:D_s\ge t\}$（空集的下确界为无穷），由非减性和右连续性（若 $D_s<t$，则其右侧某时间邻域仍低于 $t$）有相同的生存事件 $\{E_t>s\}=\{D_s<t\}$。此处使用严格阈值 $D_s<t$，以保持与达到阈值时刻的定义一致，尤其适用于确定性漂移及含原子的分布。

当阈值 $t$ 增大时 $S_t(s)$ 非减，故逆时钟的概率分布关于一阶随机序单调不减。对每个 $s$，$t\mapsto S_t(s)$ 非减，故 Borel 可测。由于半轴上的严格右尾生成 Borel 集，且 $\eta_t$ 为概率测度，由单调类定理知 $t\mapsto\eta_t(A)$ 对任意 Borel 集 $A$ 可测。

## 102.2　双重 Laplace 变换

由定义和 Tonelli，任意 $\lambda>0,s\ge0$ 满足

$$
\begin{aligned}
\int_0^\infty e^{-\lambda t}\mathbb P(E_t>s)\,dt
&=\int_{[0,\infty)}\int_x^\infty e^{-\lambda t}dt\,d\mu_s(x)\\
&=\frac{e^{-s\psi(\lambda)}}{\lambda}.
\end{aligned}
$$

积分中单点 $t=x$ 的开闭不影响结果。定义关于运行时间变量 $s$ 的有限混合测度 $\xi_\lambda(A)=\int_0^\infty e^{-\lambda t}\eta_t(A)\,dt$，总质量 $1/\lambda$。上式给出其全部生存尾质量。因为密度 $(\psi(\lambda)/\lambda)e^{-v\psi(\lambda)}$（$v\ge0$）在 $(s,\infty)$ 上关于 $v$ 的积分同为 $e^{-s\psi(\lambda)}/\lambda$，从而测度相等：

$$
\boxed{
\int_0^\infty e^{-\lambda t}\eta_t(ds)\,dt
=\frac{\psi(\lambda)}{\lambda}e^{-s\psi(\lambda)}\,ds.
}
$$

该式不意味着每个固定阈值的 $\eta_t$ 都具有密度；例如，当 $\psi(\lambda)=b\lambda$ 为确定性漂移指数时 $\eta_t$ 是Dirac 测度 $\delta_{t/b}$。该式表明对阈值变量 $t$ 作 Laplace 积分后，所得混合测度具有指数密度。

## 102.3　正阶矩与初始行为

由尾积分公式，任意 $r>0$ 有

$$
\mathbb E E_t^r=r\int_0^\infty s^{r-1}S_t(s)ds.
$$

由前节的指数尾界知每个 $t>0$ 的矩有限；再对阈值方向取 Laplace 变换，

$$
\begin{aligned}
\int_0^\infty e^{-\lambda t}\mathbb EE_t^r\,dt
&=\frac r\lambda\int_0^\infty s^{r-1}e^{-s\psi(\lambda)}ds\\
&=\frac{\Gamma(1+r)}{\lambda\psi(\lambda)^r}.
\end{aligned}
$$

对整数 $j\ge1$，第100.2节的势卷积幂公式给出不依赖 Laplace 变换反演的逐点恒等式：

$$
\mathbb EE_t^j=j!\,U_0^{*j}([0,t)).
$$

具体地 $j!U_0^{*j}([0,t))=j\int_0^\infty s^{j-1}\mu_s([0,t))ds$。特别 $\mathbb EE_t$ 等于势测度在 $[0,t)$ 内的质量。若 $\psi$ 完全 Bernstein 且无界，$U_0$ 无原点原子并有密度，其卷积幂也有局部可积密度，故整数矩对 $t$ 为局部绝对连续函数。

逆时钟的初始行为受 $\psi(\infty)$ 控制。当 $t\downarrow0$，对每个 $s>0$，

$$
S_t(s)\downarrow\mu_s(\{0\})=\exp[-s\psi(\infty)].
$$

第二个等式由 $\lambda\to\infty$ 的 Laplace 极限得到。若 $\psi$ 无界，则对任意固定 $s>0$ 有 $S_t(s)\to0$，即 $\mathbb P(E_t>s)\to0$，故 $\eta_t\Rightarrow\delta_0$。若把这些变量取在同一概率空间，此即依概率收敛于零。若 $\psi$ 有界，记其严格正极限为 $M$，则 $S_t(s)\to e^{-sM}$，逆时钟则弱收敛至参数为 $M$ 的指数分布。这一差别与第101章讨论的有界指数下的连续初值问题相对应。

## 102.4　正则变化下的逆时钟尺度极限

假设 $\psi$ 在无穷端或零端正则变化，指数为 $\alpha\in[0,1]$。分别令 $t\downarrow0$ 或 $t\to\infty$，置 $Y_t=\psi(1/t)E_t$。对任意固定 $u>0$，

$$
\mathbb P(Y_t>u)=\mu_{u/\psi(1/t)}([0,t)).
$$

将右端次概率测度按空间尺度 $t$ 缩放，记为 $\kappa_{t,u}$，即 $\kappa_{t,u}(A)=\mu_{u/\psi(1/t)}(tA)$。其 Laplace 变换满足

$$
\widehat\kappa_{t,u}(\lambda)
=\exp\left[-u\frac{\psi(\lambda/t)}{\psi(1/t)}\right]
\longrightarrow e^{-u\lambda^\alpha}.
$$

若 $0<\alpha<1$，极限对应于 Bernstein 指数 $\lambda^\alpha$ 的正稳定半群在时间 $u$ 的概率测度 $\mu_u^\alpha$（第88、90章）；若 $\alpha=1$，对应于 $\delta_u$。以下由变换极限证明区间 $[0,1)$ 的质量收敛：将 $\kappa_{t,u}$ 乘以 $e^{-x}$ 后推前至 $v=e^{-x}\in[0,1]$，其非负整数阶矩为 $\widehat\kappa_{t,u}(j+1)$（$j\ge0$），收敛到上述候选极限测度的加权推前矩。所得测度总质量至多一，由多项式一致逼近得到加权推前测度的弱收敛。还原原测度时，只需应用有界测试函数 $v^{-1}\mathbf1_{(e^{-1},1]}(v)$（在 $v=0$ 及其余指标为零的点定义为零），且边界 $v=e^{-1}$ 在极限测度没有原子（当 $0<\alpha<1$ 时由第90章的稳定密度以及时间缩放知 $\mu_u^\alpha$ 绝对连续；当 $\alpha=1$ 时须有 $u\ne1$）。因此

$$
\mathbb P(Y_t>u)\longrightarrow\mu_u^\alpha([0,1))
$$

对 $0<\alpha<1$ 的每个 $u>0$ 成立；对 $\alpha=1$，在 $u\ne1$ 的极限分布连续点成立。即 $Y_t\Rightarrow E_1^\alpha$，其中 $E^\alpha$ 按第102.1节由指数 $\lambda^\alpha$ 定义；当 $\alpha=1$，它恒为1。

若 $\alpha=0$，上式的变换极限为 $e^{-u}$（与 $\lambda>0$ 无关），不能当成非负半轴上概率测度的 Laplace 变换（它对应次概率测度 $e^{-u}\delta_0$）。仍可直接夹逼所需区间质量：对任意 $\lambda>0$，

$$
\kappa_{t,u}([0,1))\le e^\lambda\widehat\kappa_{t,u}(\lambda),
\quad
\widehat\kappa_{t,u}(\lambda)\le\kappa_{t,u}([0,1))+e^{-\lambda}.
$$

后式用总质量至多一。先令尺度趋于相应端点，再分别令 $\lambda\downarrow0$ 与 $\lambda\to\infty$，得该区间质量趋 $e^{-u}$。所以 $\alpha=0$ 的逆时钟尺度极限为均值一的指数分布。

![指数零、二分之一及一对应的逆时钟尺度极限生存函数](figures/102_inverse_clock_scale_survival.svg)

**图 102.1**　比较三个指数下归一化逆时钟 $Y$ 的极限生存函数 $\mathbb P(Y>u)$。指数零对应 $e^{-u}$，指数一对应右连续阶梯函数 $\mathbf1_{\{0\le u<1\}}$。当 $\alpha=1/2$，正稳定半群在时间 $u>0$ 的分布为 $u^2S_{1/2}$，故逆时钟在阈值一处的生存概率为 $\mathbb P(u^2S_{1/2}<1)=\operatorname{erfc}(u/2)$（由第90章显式分布函数及绝对连续性，严格不等号不改变值），在 $u=0$ 处连续延拓为一。图示均为极限分布，不表示一般 $\psi$ 在有限阈值下的精确分布。指数一在 $u=1$ 处取零，虚线仅标示跳跃。

## 102.5　尺度矩的精确渐近

上述分布极限同时蕴含各固定正阶矩的收敛。取阈值估计中的 $\lambda=1/t$，得到统一尾界

$$
\mathbb P(Y_t>u)
=\mu_{u/\psi(1/t)}([0,t))
\le e^{1-u}.
$$

将该界与一取最小值是一个可积的指数尾上界；对任意 $r>0$，乘 $ru^{r-1}$ 仍在正半轴可积。由尾积分和支配收敛，$\mathbb E Y_t^r$ 收敛到相应极限变量的 $r$ 阶矩。

当 $0<\alpha\le1$，由稳定分布的变换关系知 $\mu_s^\alpha$ 等于 $\mu_1^\alpha$ 按 $s^{1/\alpha}$ 的缩放；于是 $S_t^\alpha(s)=S_1^\alpha(s/t^\alpha)$，即 $E_t^\alpha\stackrel{d}{=}t^\alpha E_1^\alpha$。第102.3节的矩变换给

$$
\int_0^\infty e^{-\lambda t}t^{\alpha r}\mathbb E(E_1^\alpha)^r\,dt
=\frac{\Gamma(1+r)}{\lambda^{1+\alpha r}}.
$$

直接计算左侧 Gamma 积分得到 $\mathbb E(E_1^\alpha)^r=\Gamma(1+r)/\Gamma(1+\alpha r)$。$\alpha=0$ 的指数极限矩也是 $\Gamma(1+r)$，与同一公式一致。因此统一结论为

$$
\boxed{
\mathbb E E_t^r\sim\frac{\Gamma(1+r)}
{\Gamma(1+\alpha r)\psi(1/t)^r}.}
$$

当 $r=1$，由 $\mathbb EE_t=U_0([0,t))$，得到与第100章闭区间势累积量相同的渐近首项：对任意 $0<\epsilon<1$，$U_0([0,(1-\epsilon)t])\le U_0([0,t))\le U_0([0,t])$，再用第100章指数 $\alpha$ 的正则变化及 $\epsilon\downarrow0$，即知开、闭端点的渐近比例为一；这里还得到了整个逆时钟的概率尺度及全部有限正阶矩。

## 102.6　习题

<div data-mb-exercise="ch102-ex01">

**习题 102.1（逆时钟生存函数及边界约定）。** 验证 $S_t(s)=\mu_s([0,t))$ 是合法的生存函数，并说明用开端点为何与确定性漂移的逆时钟相符。

</div>
<div data-mb-exercise="ch102-ex02">

**习题 102.2（混合密度与正阶矩变换）。** 推导双重 Laplace 测度公式及所有正阶矩的 Laplace 公式。解释为什么双重公式并不保证每个固定阈值的逆时钟有密度。

</div>
<div data-mb-exercise="ch102-ex03">

**习题 102.3（确定性逆时钟与初始指数极限）。** 对于 $\psi(\lambda)=b\lambda$、$b>0$，直接写出 $\eta_t$ 及其矩。对有界非零 Bernstein 指数证明 $\eta_t$ 在阈值趋零时趋于参数 $\psi(\infty)$ 的指数分布。

</div>
<div data-mb-exercise="ch102-ex04">

**习题 102.4（零指数的尺度及矩极限）。** 在指标 $\alpha=0$ 的正则变化情形中，严格从 Laplace 极限推出 $Y_t$ 的指数极限，并用统一尾上界计算全部矩极限。

</div>
<div data-mb-exercise="ch102-ex05">

**习题 102.5（混合幂在两端的逆时钟渐近）。** 对 $\psi(\lambda)=\lambda^\alpha+\lambda^\beta$，$0<\alpha<\beta\le1$，给出 $t\downarrow0,t\to\infty$ 两端逆时钟的尺度极限，并计算 $\mathbb EE_t^r$ 的精确首项。

</div>

[本章习题解答](SOLUTIONS.md#第一百零二章)
