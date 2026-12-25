# 第一百七十三章 Lattès 全局实压力、严格曲率与完整轨道大偏差

上一章证明任意实指数参数下的正本征函数和归一化逆像核的谱隙，使第170–171章的小参数压力能够真正扩展到整个实轴。本章使用局部复谱摄动在各实参数处拼接压力，证明其二阶导数是相应不变概率下的渐近方差，并以零方差余边界判据说明非退化情形的全实严格凸性。最后从指数倾斜和紧覆盖直接证明完整的实标量轨道平均大偏差原理，包括可达斜率区间的端点。

## 173.1 全实参数压力及解析性

设 $f$ 为实 Lipschitz 且 $\mu(f)=0$，$S_N f=\sum_{j=0}^{N-1}f\circ T^j$，初点服从原平衡概率 $\mu$。记

$$
Z_N(z)=\mu(e^{zS_N f})=\mu(\mathcal L_z^N1).
$$

第170章已由转移基本恒等式证明后一等号，且 $z\mapsto\mathcal L_z$ 在 Lipschitz 算子范数下整解析。上一章对任意实 $t$ 给主本征值 $\lambda_t>0$、正本征函数 $h_t$（$\mu(h_t)=1$）及归一化核的唯一不变概率 $\nu_t$，有

$$
\lambda_t^{-N}\mathcal L_t^Ng\longrightarrow
\Pi_tg=h_t\nu_t(g/h_t)
$$

在 Lipschitz 范数下几何收敛。因 $\mu(\Pi_t1)=\nu_t(1/h_t)>0$，于是对于所有实参数

$$
\boxed{\Lambda(t):=\lim_{N\to\infty}N^{-1}\log Z_N(t)=\log\lambda_t.}
$$

为获得导数，固定任意实 $t_0$。由上一章谱隙，围绕 $\lambda_{t_0}$ 的小圆盘与围绕0、半径严格小于 $\lambda_{t_0}$ 的剩余谱圆盘互不交。与第170章相同的预解摄动与 Riesz 谱投影论证，得到 $t_0$ 的小复邻域内简单解析本征值 $\lambda(z)$、解析投影 $\Pi_z$，并且剩余谱幂有统一几何界 $O(r^N)$，其中 $r<\inf|\lambda(z)|$。因为正本征向量在一致范数中作小扰动后仍严格正，对实参数 $z$ 这个局部分支与上一章主本征值相同。具体地，任意另一严格正本征函数 $h$ 可除以已有正函数 $h_z$，得到 $M_z g=\gamma g$、$g>0,\gamma>0$。在 $g$ 的最大、最小点使用 Markov 平均，分别得到 $\gamma\le1$ 和 $\gamma\ge1$，故只能有同一正本征值。

所以 $\log\lambda(t)$ 在整条实轴上实解析。缩小每个局部复邻域使 $\mu(\Pi_z1)$ 非零，取从正实值出发的对数分支，利用谱分解得

$$
\log Z_N(z)=N\log\lambda(z)+B(z)+O(\vartheta^N),\qquad 0<\vartheta<1,
$$

对足够大的 $N$ 局部一致成立，其中 $B$ 解析，误差在更小邻域的任意固定阶导数也以 Cauchy 估计得到几何衰减。这些常数只需要在指定实参数的邻域内统一。对实 $t$，原有限轨道倾斜概率定义为

$$
d\mu_{N,t}=\frac{e^{tS_N f}}{Z_N(t)}\,d\mu .
$$

微分有限概率矩并使用上述局部导数界，得到

$$
\mathbb E_{N,t}(S_N f)=N\Lambda'(t)+O(1),\quad
\operatorname{Var}_{N,t}(S_N f)=N\Lambda''(t)+O(1).
$$

特别 $\Lambda''(t)\ge0$；下一节确定何时严格正。

## 173.2 倾斜不变概率下的渐近方差

上一章的 Markov 转移 $M_t$ 满足 $M_t(g\circ T)=g$、$\nu_t M_t=\nu_t$，并由计重逆像结构满足 $M_t(g\cdot Uv)=(M_tg)v$，$Uv=v\circ T$。因此其加权算子 $M_{t,s}g=M_t(e^{sf}g)$ 满足 $M_{t,s}^Ng=M_t^N(e^{sS_N f}g)$。另由定义，

$$
M_{t,s}=\lambda_t^{-1}h_t^{-1}\mathcal L_{t+s}h_t.
$$

在固定实 $t$ 附近的复增量 $s$，其主本征值为 $\lambda(t+s)/\lambda(t)$ 且有局部统一谱隙。对于 $s=0$，本征投影将1映为1，故 $\nu_t(M_{t,s}^N1)$ 的局部指数谱分解有非零前系数。用 $\nu_t$ 对 $M_{t,s}^N1$ 取积分、再用不变性，得到

$$
\log \nu_t(e^{sS_N f})=
N[\Lambda(t+s)-\Lambda(t)]+O(1)
$$

在 $s=0$ 附近的局部解析意义成立，且 $O(1)$ 的一、二阶导数也有界。因 $T_*\nu_t=\nu_t$，有限 $N$ 就有 $\nu_t(S_N f)=N\nu_t(f)$，故微分给

$$
m_t:=\Lambda'(t)=\nu_t(f),\qquad
\Lambda''(t)=\lim_{N\to\infty}N^{-1}\operatorname{Var}_{\nu_t}(S_N f).
$$

这里的 $\nu_t$ 是与归一化加权逆像核匹配的平稳概率；它不同于有限时刻非平稳的原轨道倾斜概率 $\mu_{N,t}$。两种概率在均值和渐近方差率上相联系，是由谱相似变换建立的，而不是把两概率直接等同。

## 173.3 非余边界观测的全实严格曲率

令 $f_t=f-m_t$。由上一章 $M_t$ 的谱隙，级数

$$
G_t=\sum_{j=1}^\infty M_t^jf_t
$$

在 Lipschitz 空间绝对收敛。定义 $d_t=f_t+G_t-G_t\circ T$。这里 $T$ 在平坦商度量下 Lipschitz（来自原环面倍乘），所以 $d_t$ 连续且 Lipschitz。由于 $M_t(g\circ T)=g$ 和 $M_tG_t=G_t-M_tf_t$，得到 $M_t d_t=0$。对不同时间 $i<j$，用 $\nu_t$ 的 $T$-不变性及乘积恒等式，

$$
\nu_t[(d_t\circ T^i)(d_t\circ T^j)]
=\nu_t[d_t(d_t\circ T^{j-i})]
=\nu_t[(M_t^{j-i}d_t)d_t]=0 .
$$

所以这些中心化增量两两正交（$\nu_t(d_t)=\nu_t(M_td_t)=0$）。而 $S_N f_t=S_Nd_t-G_t+G_t\circ T^N$，最后两项有统一有界范数。由 Cauchy–Schwarz，方差与 $N\nu_t(d_t^2)$ 的差至多 $O(\sqrt N)+O(1)$，从而

$$
\boxed{\Lambda''(t)=\nu_t(d_t^2).}
$$

若此值为零，因 $\nu_t$ 有完整支持、$d_t$ 连续，必在每个点 $d_t=0$。故 $f-m_t=G_t\circ T-G_t$，在原 $\mu$ 下积分用 $\mu(f)=0$ 和原 $T$-不变性，得 $m_t=0$。即原 $f$ 是有界 Lipschitz 余边界。逆之若原 $f$ 为该形态，所有 $S_N f$ 一致有界，故 $\Lambda(t)=0$ 对所有实 $t$、全部二阶导数为零。

因此两种互斥情形准确分开：第169章的零方差情形下压力恒零；若 $\Lambda''(0)>0$，则 $\Lambda''(t)>0$ 对所有实 $t$。后一情形的 $\Lambda$ 严格凸、$\Lambda'$ 严格递增。这个全实非退化结论依赖完整支持，而非仅仅从零处 Hessian 为正推断全轴严格凸。

## 173.4 Legendre 变换与全闭集上界

以下假设非余边界情形，令 $A_N=S_N f/N$。它总位于 $[-F,F]$，$F=\|f\|_\infty$。候选速率函数

$$
I(x)=\sup_{t\in\mathbb R}[tx-\Lambda(t)]
$$

为非负凸下半连续函数（仿射连续函数的上确界、且 $\Lambda(0)=0$），当 $|x|>F$ 时为 $+\infty$，因为 $\Lambda(t)\le F|t|$ 来自有界轨道平均。故 $I$ 的下水平集均为紧集，即良好速率函数。

设闭集 $H\subset\mathbb R$。只需考虑紧集 $H_0=H\cap[-F,F]$，若为空则概率为0。取任意有限 $M<\inf_{x\in H_0}I(x)$，对每个 $x\in H_0$ 选择实参数 $t_x$ 使 $t_x x-\Lambda(t_x)>M$。即使 $I(x)=+\infty$，仍能这样选有限参数。取开邻域半径 $\epsilon_x>0$ 足够小，使 $t_x x-|t_x|\epsilon_x-\Lambda(t_x)>M$。Markov 给

$$
\mathbb P(|A_N-x|<\epsilon_x)
\le Z_N(t_x)e^{-N(t_x x-|t_x|\epsilon_x)}.
$$

由第1节压力极限，归一化对数上界严格小于 $-M$。紧集有限子覆盖、概率并集界及 $\log(\text{有限项数})/N\to0$ 给 $\limsup N^{-1}\log\mathbb P(A_N\in H)\le-M$。若下确界有限，让 $M$ 向其趋近；若为无穷则让 $M\to\infty$。因 $I$ 在支撑外为无穷，得到

$$
\boxed{\limsup_{N\to\infty}N^{-1}\log\mathbb P(A_N\in H)
\le-\inf_{x\in H}I(x).}
$$

## 173.5 全开集下界：斜率内部和端点

令 $\alpha=\lim_{t\to-\infty}\Lambda'(t)$、$\omega=\lim_{t\to+\infty}\Lambda'(t)$。二者有限，因为 $\Lambda'(t)=\nu_t(f)$ 被 $F$ 控制；且 $\alpha<0<\omega$，由中心化与严格递增性。$\Lambda'$ 将 $\mathbb R$ 映到 $(\alpha,\omega)$，对每个内部点 $x$，取唯一实 $t$ 使 $\Lambda'(t)=x$。由凸性切线下界，$I(x)=tx-\Lambda(t)<\infty$。

在有限轨道倾斜概率 $\mu_{N,t}$ 下，第1节给 $A_N\to x$ 在均方意义成立。因此对任意 $\epsilon>0$，

$$
\begin{aligned}
\mathbb P(|A_N-x|<\epsilon)
&= Z_N(t)\mathbb E_{N,t}
[1_{\{|A_N-x|<\epsilon\}}e^{-Nt A_N}]\\
&\ge Z_N(t)e^{-N(tx+|t|\epsilon)}
\mu_{N,t}(|A_N-x|<\epsilon).
\end{aligned}
$$

最后的概率趋一；取归一化对数下界再令 $\epsilon\downarrow0$，给对任一含内部点 $x$ 的开集的下界 $-I(x)$。

还需解释端点和区间之外。由 $\Lambda(t)=\int_0^t\Lambda'(s)ds$，有 $t^{-1}\Lambda(t)\to\omega$ 当 $t\to+\infty$，以及趋 $\alpha$ 当 $t\to-\infty$（单调有界函数的长区间平均）；故若 $x>\omega$ 或 $x<\alpha$，Legendre 上确界无穷。对于有限速率的端点，例如 $I(\alpha)<\infty$，取任意内部点 $x_0$ 及 $x_\epsilon=(1-\epsilon)\alpha+\epsilon x_0$。凸性给 $I(x_\epsilon)\le(1-\epsilon)I(\alpha)+\epsilon I(x_0)$，又下半连续性给反向下极限，故 $I(x_\epsilon)\to I(\alpha)$。右端点同理。若端点速率无穷，开集下界不需要从该点获得非平凡贡献。

因此对任意开集 $G$，若其速率下确界有限，可以取某个有限速率点近似该下确界；如果该点是端点，则以上论证给仍在 $G$ 中的内部点逼近其速率。于是内部点下界已经足够得到

$$
\boxed{\liminf_{N\to\infty}N^{-1}\log\mathbb P(A_N\in G)
\ge-\inf_{x\in G} I(x).}
$$

结合闭集上界，即完整速度 $N$ 的大偏差原理。零方差余边界情形则 $A_N$ 一致趋零且 $S_N f$ 有界，压力恒零的 Legendre 变换为 $I(0)=0$、$I(x)=+\infty$（$x\ne0$）；可像第171章直接验证开闭集不等式。这里严格区分了全部实斜率的速率结论与非退化区间内部的指数倾斜；端点不要求存在有限的倾斜参数。本章也只证明标量轨道平均的对数偏差，不声称概率前因子或精细局部极限定理已获得。

## 习题

<div data-mb-exercise="ch173-ex01">

从上一章主本征投影和局部复谱摄动证明全实压力解析性、原有限轨道倾斜的均值方差渐近。

</div>

<div data-mb-exercise="ch173-ex02">

证明 $M_{t,s}$ 的谱相似变换及平稳概率 $\nu_t$ 的相应指数矩，计算 $\Lambda'(t),\Lambda''(t)$ 的概率解释。

</div>

<div data-mb-exercise="ch173-ex03">

证明全实曲率与余边界的判据，解释为什么完整支持不可简单省略。

</div>

<div data-mb-exercise="ch173-ex04">

利用紧覆盖证明全部闭集大偏差上界，包括速率下确界无穷的情形。

</div>

<div data-mb-exercise="ch173-ex05">

证明斜率内部指数倾斜下界及端点连续逼近，推导全部开集下界；说明零方差情形。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十三章)
