# 第一百零二章 逆 Bernstein 时钟、矩公式及稳定尺度极限

第100章将 Bernstein 卷积半群对全部时间积分，得到势测度；第101章以该势测度和 Lévy 尾核建立广义记忆导数的逆关系。现在引入反向读时的概率对象：不是给定运行时间求空间增量，而是给定距离阈值求需要运行的时间。本章不必先在同一概率空间构造所有路径，直接由卷积半群的分布定义逆时钟，并证明它的双重 Laplace 公式、各阶矩和正则变化下的稳定尺度极限。这个对象为下一章时间变换算子半群提供概率核。

## 102.1 由分布构造逆时钟

设 $\psi$ 为非零 Bernstein 函数，$\mu_s$ 为第70章的次概率卷积半群，即 $\widehat\mu_s(\lambda)=e^{-s\psi(\lambda)}$，总质量 $e^{-sa}$，其中 $a=\psi(0)\ge0$。对固定阈值 $t>0$，定义

$$
S_t(s)=\mu_s([0,t)),\qquad s\ge0.
$$

由半群性质，对于 $h\ge0$，

$$
\mu_{s+h}([0,t))=\int_{[0,\infty)}\mu_s([0,t-y))\,d\mu_h(y)
\le\mu_s([0,t)).
$$

这里负或零上界的区间解释为空集，且 $\mu_h$ 总质量不超过一。因此 $S_t$ 非增。它也右连续：第70章的弱连续性与相对开集 $[0,t)$ 的 Portmanteau 下半连续性给 $\liminf_{h\downarrow0}S_t(s+h)\ge S_t(s)$，而非增性给相反上界。因为 $\mu_0=\delta_0$，$S_t(0)=1$；同时对任意 $\lambda>0$，

$$
0\le S_t(s)\le e^{\lambda t-s\psi(\lambda)}\longrightarrow0
\quad(s\to\infty).
$$

故它恰是一份支撑于 $[0,\infty)$ 的概率 $\eta_t$ 的存活函数：

$$
\mathbb P(E_t>s)=S_t(s),\qquad \mathcal L(E_t)=\eta_t.
$$

这是“到达阈值”的反向时钟的一维分布定义。如果已经构造具有非减右连续路径的从属过程 $D_s$，含杀死时以无穷状态表示，那么取 $E_t=\inf\{s:D_s\ge t\}$ 有相同的生存事件 $\{E_t>s\}=\{D_s<t\}$。这里使用严格小于 $t$ 而不是小于等于，确保遇到确定性漂移或有原子的分布时边界约定正确。

当阈值 $t$ 增大时 $S_t(s)$ 非减，故逆时钟的概率分布按一阶随机序单调增大。映射 $t\mapsto\eta_t(A)$ 可由存活函数关于 $t$ 的 Borel 可测性和单调类定理对任意 Borel 集 $A$ 建立。

## 102.2 双重 Laplace 变换

由定义和 Tonelli，任意 $\lambda>0,s\ge0$ 满足

$$
\begin{aligned}
\int_0^\infty e^{-\lambda t}\mathbb P(E_t>s)\,dt
&=\int_{[0,\infty)}\int_x^\infty e^{-\lambda t}dt\,d\mu_s(x)\\
&=\frac{e^{-s\psi(\lambda)}}{\lambda}.
\end{aligned}
$$

积分中单点 $t=x$ 的开闭不影响结果。定义关于运行时间变量 $s$ 的有限混合测度 $\xi_\lambda(A)=\int_0^\infty e^{-\lambda t}\eta_t(A)\,dt$，总质量 $1/\lambda$。上式给出它的全部存活函数。因为密度 $(\psi(\lambda)/\lambda)e^{-s\psi(\lambda)}$ 积分到 $[s,\infty)$ 的值同为 $e^{-s\psi(\lambda)}/\lambda$，从而测度相等：

$$
\boxed{
\int_0^\infty e^{-\lambda t}\eta_t(ds)\,dt
=\frac{\psi(\lambda)}{\lambda}e^{-s\psi(\lambda)}\,ds.
}
$$

这不是断言每个固定阈值的 $\eta_t$ 都有密度；例如 $\psi(\lambda)=b\lambda$ 的确定性漂移下 $\eta_t$ 是点质量 $\delta_{t/b}$。它说的是经过阈值 $t$ 的 Laplace 积分后的测度具有指数密度。

## 102.3 所有正阶矩与初始行为

由生存概率的尾积分，任意 $r>0$ 有

$$
\mathbb E E_t^r=r\int_0^\infty s^{r-1}S_t(s)ds.
$$

用上节指数尾界可知每个 $t>0$ 的矩有限；再对阈值方向取 Laplace 变换，

$$
\begin{aligned}
\int_0^\infty e^{-\lambda t}\mathbb EE_t^r\,dt
&=\frac r\lambda\int_0^\infty s^{r-1}e^{-s\psi(\lambda)}ds\\
&=\frac{\Gamma(1+r)}{\lambda\psi(\lambda)^r}.
\end{aligned}
$$

对整数 $j\ge1$，第100.2节的势卷积幂公式可给不带 Laplace 变换的精确逐点恒等式：

$$
\mathbb EE_t^j=j!\,U_0^{*j}([0,t)).
$$

理由是 $j!U_0^{*j}([0,t))=j\int_0^\infty s^{j-1}\mu_s([0,t))ds$。特别 $\mathbb EE_t$ 就是势测度在 $[0,t)$ 内的质量。若 $\psi$ 完全 Bernstein 且无界，$U_0$ 无原点原子并有密度，其卷积幂也有局部可积密度，故整数矩对 $t$ 为局部绝对连续函数。

逆时钟的初始行为受 $\psi(\infty)$ 控制。当 $t\downarrow0$，对每个 $s>0$，

$$
S_t(s)\downarrow\mu_s(\{0\})=\exp[-s\psi(\infty)].
$$

第二等式由 $\lambda\to\infty$ 的 Laplace 极限得到。若 $\psi$ 无界，则 $S_t(s)\to0$ 对全部 $s>0$，所以 $E_t\to0$ 依概率意义下（或等价地，$\eta_t\Rightarrow\delta_0$）。若 $\psi$ 有界，记其严格正极限为 $M$，则 $S_t(s)\to e^{-sM}$，逆时钟反而弱趋于参数为 $M$ 的指数分布。这个差别正对应第101章所见的有界指数连续初值问题。

## 102.4 正则变化下的逆时钟尺度

假设 $\psi$ 在无穷远或者零点处正则变化，指标为 $\alpha\in[0,1]$。分别令 $t\downarrow0$ 或 $t\to\infty$，置 $Y_t=\psi(1/t)E_t$。对任意固定 $u>0$，

$$
\mathbb P(Y_t>u)=\mu_{u/\psi(1/t)}([0,t)).
$$

将右侧的次概率测度按空间尺度 $t$ 推前为 $\kappa_{t,u}$，即 $\kappa_{t,u}(A)=\mu_{u/\psi(1/t)}(tA)$。其 Laplace 变换满足

$$
\widehat\kappa_{t,u}(\lambda)
=\exp\left[-u\frac{\psi(\lambda/t)}{\psi(1/t)}\right]
\longrightarrow e^{-u\lambda^\alpha}.
$$

若 $0<\alpha<1$，极限对应于 Bernstein 指数 $\lambda^\alpha$ 的正稳定半群在时间 $u$ 的概率 $\mu_u^\alpha$（第88、90章）；若 $\alpha=1$，对应于 $\delta_u$。变换收敛严格给阈值 $[0,1)$ 的概率收敛：例如乘固定指数权 $e^{-x}$ 后推前到 $v=e^{-x}$，在紧区间 $[0,1]$ 上所有非负整数矩收敛到上述极限测度的加权矩，故多项式稠密给弱收敛。撤销权重时，仅需对于 $[0,1)$ 对应的 $v>e^{-1}$ 作测试，这一区间上 $1/v$ 有界，且边界 $v=e^{-1}$ 在极限测度没有原子（稳定密度连续，确定性情况则需 $u\ne1$）。因此

$$
\mathbb P(Y_t>u)\longrightarrow\mu_u^\alpha([0,1))
$$

在极限逆时钟的分布连续点 $u$ 成立。即 $Y_t\Rightarrow E_1^\alpha$，其中 $E^\alpha$ 按第102.1节由指数 $\lambda^\alpha$ 定义；当 $\alpha=1$，它恒为1。

若 $\alpha=0$，上式的变换极限是 $e^{-u}$（与 $\lambda>0$ 无关），不能当成总质量为一的正常半轴极限变换。仍可直接夹逼所需区间质量：对任意 $\lambda>0$，

$$
\kappa_{t,u}([0,1))\le e^\lambda\widehat\kappa_{t,u}(\lambda),
\quad
\widehat\kappa_{t,u}(\lambda)\le\kappa_{t,u}([0,1))+e^{-\lambda}.
$$

后式用总质量至多一。先让尺度到达相应端，再分别令 $\lambda\downarrow0$ 与 $\lambda\to\infty$，得该区间质量趋 $e^{-u}$。所以 $\alpha=0$ 的逆时钟尺度极限为均值一的指数分布。

## 102.5 稳定尺度的矩渐近

以上分布极限还伴随所有有限正阶矩收敛。取阈值估计中的 $\lambda=1/t$，得到统一尾界

$$
\mathbb P(Y_t>u)
=\mu_{u/\psi(1/t)}([0,t))
\le e^{1-u}.
$$

其与1取最小值是一个可积的指数尾上界；对任意 $r>0$，乘 $ru^{r-1}$ 仍在正半轴可积。由尾积分和支配收敛，$\mathbb E Y_t^r$ 收敛到相应极限变量的 $r$ 阶矩。

当 $0<\alpha\le1$，稳定变换关系给 $\mu_s^\alpha$ 等于 $\mu_1^\alpha$ 按 $s^{1/\alpha}$ 的缩放；于是 $S_t^\alpha(s)=S_1^\alpha(s/t^\alpha)$，即 $E_t^\alpha$ 依分布等于 $t^\alpha E_1^\alpha$。第102.3节的矩变换给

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

当 $r=1$，它恰恢复第100章势累积量的正则变化首项；这里还得到了整个逆时钟的概率尺度及全部有限正阶矩。

## 习题

<div data-mb-exercise="ch102-ex01">

验证 $S_t(s)=\mu_s([0,t))$ 是合法的存活函数，并说明用开端点为何与确定性漂移的逆时钟相符。

</div>
<div data-mb-exercise="ch102-ex02">

推导双重 Laplace 测度公式及所有正阶矩的 Laplace 公式。解释为什么双重公式并不保证每个固定阈值的逆时钟有密度。

</div>
<div data-mb-exercise="ch102-ex03">

对于 $\psi(\lambda)=b\lambda$、$b>0$，直接写出 $\eta_t$ 及其矩。对有界非零 Bernstein 指数证明 $\eta_t$ 在阈值趋零时趋于参数 $\psi(\infty)$ 的指数分布。

</div>
<div data-mb-exercise="ch102-ex04">

在指标 $\alpha=0$ 的正则变化情形中，严格从 Laplace 极限推出 $Y_t$ 的指数极限，并用统一尾上界计算全部矩极限。

</div>
<div data-mb-exercise="ch102-ex05">

对 $\psi(\lambda)=\lambda^\alpha+\lambda^\beta$，$0<\alpha<\beta\le1$，给出 $t\downarrow0,t\to\infty$ 两端逆时钟的尺度极限，并计算 $\mathbb EE_t^r$ 的精确首项。

</div>

[本章习题解答](SOLUTIONS.md#第一百零二章)
