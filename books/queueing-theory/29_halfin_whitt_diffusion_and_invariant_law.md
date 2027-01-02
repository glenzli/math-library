# 第二十九章　Halfin–Whitt 扩散极限与不变分布

平方根配员告诉我们，平稳时有一部分来客几乎不用等，另一部分遇到小队伍。但那只是任选一个时刻的快照，还看不出大厅在两种状态之间怎么来回变化。把系统人数减去服务台数，再除以其平方根，极限是一条没有反射墙的扩散：超过零表示有人等候，低于零表示有空闲台。只有低于零时，服务能力会随人数变动。这个不对称的动态规律，恰好给出上一章正侧指数、负侧正态的两种形状。

## 29.1　Poisson 时钟分解与缩放漂移

记 $N_s(t)$ 为 $M/M/s$ 的系统人数，仍取每台服务速率 $\mu$ 与 $\beta_s=(s-\lambda_s/\mu)/\sqrt{s}\to\beta>0$。定义 $X_s(t)=(N_s(t)-s)/\sqrt{s}$，用 $x^-=\max(-x,0)$。设 $X_s(0)$ 依分布趋于 $X_0$，且各系统的初值独立于生成未来到达和服务完成的两只单位速率独立 Poisson 时钟。时钟的启动与[第十二章](12_reflection_and_single_server_diffusion.md)的单台表示类似，但是在容量以下不会反射。

**命题 29.1（中心化的路径方程）。** 可写成
$$
X_s(t)=X_s(0)+M_s(t)+\mu\int_0^t[-\beta_s+X_s(u)^-]\,du,
\tag{29.1}
$$
其中 $M_s$ 是到达与完成计数的中心化差除以 $\sqrt{s}$。完成过程使用的时钟为
$$
H_s(t)=\mu\int_0^t(N_s(u)\wedge s)\,du,\qquad
H_s(t)/s=\mu t-\frac{\mu}{\sqrt{s}}\int_0^t X_s(u)^-\,du .
\tag{29.2}
$$

**证明。** 过程死亡率在人数 $k$ 时为 $\mu(k\wedge s)$，所以对单位速率 Poisson 过程 $D$ 用累计强度 $H_s$ 作时标就给完成计数，到达计数则用另一只 Poisson 过程 $A(\lambda_s t)$。给定过去时，时标的瞬时速率是当前应有的完成率；计数的中心化补偿分别是减去 $\lambda_s t,H_s(t)$。因此人数方程减 $s$、除 $\sqrt{s}$ 后，确定漂移项是 $(\lambda_s t-H_s(t))/\sqrt{s}$。利用 $N_s\wedge s=s-\sqrt{s}X_s^-$ 得两个公式。事后在路径上积分时可用左极限代替过程值，结果不变。

## 29.2　噪声极限与分段线性漂移

**定理 29.2（Halfin–Whitt 扩散极限）。** 对每个有限 $T$，$X_s$ 在 $D([0,T])$ 的 Skorokhod $J_1$ 拓扑中依分布收敛到
$$
dX_t=\mu(-\beta+X_t^-)\,dt+\sqrt{2\mu}\,dB_t,\qquad X(0)=X_0,
\tag{29.3}
$$
其中 $B$ 是独立于 $X_0$ 的标准布朗运动。特别地，$X_t$ 可在零的两侧穿越；正侧漂移是 $-\mu\beta$，负侧为 $-\mu(\beta+X_t)$。

**证明。** 先控制路径尺度。两条补偿计数的鞅在除以 $\sqrt{s}$ 后，其预报二次变差的期望分别不超过 $(\lambda_s/s)T$ 与 $\mu T$；因而 Doob 的 $L^2$ 不等式分别控制它们的上确界，得到 $\sup_{t\le T}|M_s(t)|=O_{\mathbb P}(1)$。在 (29.1) 中取上确界，用 $x^-\le|x|$ 与 Gronwall，得
$$
\sup_{t\le T}|X_s(t)|
\le \left(|X_s(0)|+\sup_{t\le T}|M_s(t)|+\mu|\beta_s|T\right)e^{\mu T}
=O_{\mathbb P}(1).
$$
所以 (29.2) 中 $H_s(t)/s$ 一致依概率趋于 $\mu t$，到达的缩放时标 $(\lambda_s/s)t$ 同样趋于 $\mu t$。

单位速率 Poisson 过程的中心化不变性原理给出
$$
\left(\frac{A(su)-su}{\sqrt{s}},\,\frac{D(su)-su}{\sqrt{s}}\right)
\Longrightarrow (B_1(u),B_2(u)),
$$
其中 $B_1,B_2$ 相互独立。这可由独立单位时间增量的函数中心极限定理和最后不满一步的 Poisson 计数余量得到，也正是[第十二章](12_reflection_and_single_server_diffusion.md)所用的时钟近似。联合极限中初值与两布朗运动独立。缩放后的两个时标一致趋于确定连续函数，而极限布朗路径也连续；用随机时标代入的连续映射无需假定 $H_s$ 与 $D$ 在有限 $s$ 下独立。由此 $M_s$ 趋于 $B_1(\mu t)-B_2(\mu t)$，它与 $\sqrt{2\mu}\,B$ 同律。最后 $x\mapsto x^-$ 是全局 Lipschitz 函数，给初值和噪声路径的积分方程有唯一解，且对一致改变的输入以 Gronwall 连续响应。连续极限下 $J_1$ 的路径逼近可使用一致误差，因此将 (29.1) 传到极限即得 (29.3)。噪声在两侧都有，不会在零处制造反射边界。

## 29.3　Halfin–Whitt 扩散的不变密度

**推论 29.3（扩散的不变分布）。** 式 (29.3) 有不变概率密度
$$
p_\beta(x)=A_\beta
\begin{cases}
e^{-\beta x-x^2/2},&x<0,\\
e^{-\beta x},&x\ge0,
\end{cases}
\qquad
A_\beta=\left(\sqrt{2\pi}e^{\beta^2/2}\Phi(\beta)+1/\beta\right)^{-1}.
\tag{29.4}
$$
该密度的正侧质量为 $C(\beta)$。它在零处连续，且一阶导数也接得上，不需另加一个堆在零处的概率质量。

**证明。** 对[上一章](28_many_server_qed_staffing_and_stationary_delay.md)的稳态极限分布在两侧求导，得到负侧密度 $(1-C(\beta))\phi(x+\beta)/\Phi(\beta)$、正侧密度 $C(\beta)\beta e^{-\beta x}$。利用 $(1-C(\beta))/C(\beta)=\beta\Phi(\beta)/\phi(\beta)$，两项公共系数都是 $\beta C(\beta)$；把负半轴指数配方积分，得 (29.4) 的归一化。现在从每个有限系统的稳态分布启动，未来 Poisson 时钟独立于所取初值。用于定理 29.2 的初值收敛已由上一章证明；而对每个 $t$，有限系统的 $X_s(t)$ 与 $X_s(0)$ 同律。过程极限在固定时刻取值连续（极限路径连续），故 $X(t)$ 的边际仍是 (29.4)，这就证明了不变性。并非仅凭固定时距的扩散极限，自动交换了“台数变大”与“时间趋于无穷”两个极限。

还可直接核对零概率流。令 $b(x)=\mu(-\beta+x^-)$，则 $\mu p_\beta'(x)=b(x)p_\beta(x)$ 在两侧都成立；左右导数均为 $-\beta A_\beta$，所以不在拼接处留下源或汇。这个密度所描述的是按平方根缩放的人数，而不是上一章等待时间的零点质量与指数混合。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1（从生成元读出极限）。** 设 $f$ 三次连续可微且紧支撑。写出 $X_s$ 在格点 $x$ 上的生成元，证明对任意固定紧区间，它一致趋于 $\mu f''(x)+\mu(-\beta+x^-)f'(x)$。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2（正侧质量）。** 从 (29.4) 直接积分，求归一系数、正侧质量和给定 $X>0$ 的 $X$ 分布。用 $\phi(\beta)$ 把正侧质量写回 $C(\beta)$。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3（极限中有几个空闲台）。** 若 $X$ 服从 (29.4)，用概率流恒等式求 $\mathbb E X^-$；再直接由正侧指数尾算 $\mathbb E X^+$。和上一章的有限台数计算核对。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4（完成时钟为什么成了确定的时间）。** 根据 (29.1)–(29.2) 给出 $\sup_{t\le T}|H_s(t)/s-\mu t|$ 关于 $\sup_{t\le T}|X_s(t)|$ 的上界。用到达与完成的强度解释二次变差为何有统一上界，以及这为何足以控制随机时标的误差。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5（零处没有边界项）。** 令 $\mathcal L g=\mu g''+b g'$，$p_\beta$ 为 (29.4)。对紧支撑光滑实函数 $f,g$，推导 $\int f\,\mathcal Lg\,p_\beta=-\mu\int f'g'p_\beta$。若分开对零点两侧积分，说明两块在零处的边界项为什么相消。

</div>
