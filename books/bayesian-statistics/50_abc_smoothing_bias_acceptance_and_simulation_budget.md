# 第五十章　容忍度越小越接近后验，为什么不能直接缩到零

把比较的球缩小，通常会减弱上一章中加噪模型的影响，却也会让绝大多数模拟都过不了筛选。要知道某次计算到底有没有用，必须同时估两种量：保留下来的目标分布偏了多少，和预算之内究竟能留下多少次。下面给出一个在摘要密度光滑时可算清的偏差、模拟成本关系。

## 50.1 对球内平均，线性误差有时会消失

继续用欧氏球的摘要模型。设 $p_\theta(s)$ 在 $s_0$ 附近有指定的密度版本，记

$$
 u_0(\theta)=p_\theta(s_0),\qquad
 u_\epsilon(\theta)=\frac1{v_d\epsilon^d}
       \int_{\|s-s_0\|\le\epsilon}p_\theta(s)\,ds,
 \qquad m_0=\int u_0\,d\Pi\in(0,\infty).
$$

目标 $\Pi_0$ 仍指观察准确摘要 $s_0$ 的后验，不必等于观察完整数据的后验。以下假设对先验几乎处处的参数，在同一个固定半径 $\epsilon_0>0$ 的邻域中成立。

**定理 50.1（局部密度界蕴涵总变差界）。** 若每个 $p_\theta$ 在该邻域为 $L(\theta)$-Lipschitz，且 $\int L\,d\Pi<\infty$，则

$$
 \Delta_\epsilon:=\int|u_\epsilon-u_0|\,d\Pi
       \le\frac{d}{d+1}\epsilon\int L\,d\Pi .
\tag{50.1}
$$

若改假设密度二次连续可微、Hessian 的算子范数至多 $H(\theta)$，且 $\int H\,d\Pi<\infty$，则

$$
 \Delta_\epsilon\le
       \frac{d}{2(d+2)}\epsilon^2\int H\,d\Pi .
\tag{50.2}
$$

当 $\epsilon$ 足够小以致 $\Delta_\epsilon<m_0$ 时，写 $m_\epsilon=\int u_\epsilon\,d\Pi$，则 $m_\epsilon>0$，且

$$
 \|\Pi_\epsilon-\Pi_0\|_{\rm TV}\le\frac{\Delta_\epsilon}{m_0},
 \qquad
 A_\epsilon=v_d\epsilon^d m_\epsilon.
\tag{50.3}
$$

**证明。** 令 $U$ 在单位球上均匀，则 $u_\epsilon(\theta)=\mathbb E_U p_\theta(s_0+\epsilon U)$。缩放球体积给 $P(\|U\|\le t)=t^d$ 对 $0\le t\le1$，所以 $\mathbb E\|U\|=d/(d+1)$、$\mathbb E\|U\|^2=d/(d+2)$。Lipschitz 情形逐点用 $L(\theta)\epsilon\|U\|$ 控制差即可。二次可微时，将差展开为 $\epsilon\nabla p_\theta(s_0)^{\mathsf T}U$ 和绝对值不超过 $H(\theta)\epsilon^2\|U\|^2/2$ 的余项。由于球对称，$\mathbb EU=0$，线性项在每个参数下都正好消失；积分余项给（50.2）。

正性来自 $|m_\epsilon-m_0|\le\Delta_\epsilon$。两后验相对于先验的密度分别为 $u_\epsilon/m_\epsilon$、$u_0/m_0$。加减 $u_\epsilon/m_0$，两项绝对差的先验积分分别为 $|m_\epsilon-m_0|/m_0$ 和 $\Delta_\epsilon/m_0$，故半个总绝对差至多为 $\Delta_\epsilon/m_0$。最后直接用（49.2）把总接受率写成球体积乘 $m_\epsilon$。

二次阶需要密度的二阶尾项与对称的接收核。一个只保证 Lipschitz 的尖点，在对称球平均后仍可能留下一次误差；不能把「对称会消掉线性项」应用到没有这个局部线性展开的地方。

## 50.2 用有限模拟预算看两种误差

以 $r=1$ 表示（50.1）、$r=2$ 表示（50.2）给的阶。由（50.3），$A_\epsilon\sim v_d m_0\epsilon^d$。固定做 $N$ 次独立模拟，保留次数 $M$ 服从 $\operatorname{Bin}(N,A_\epsilon)$。对任意 $|g|\le1$ 的参数读数，若 $M>0$，用全部保留值的 $g$ 平均估计 $\int g\,d\Pi_0$；若 $M=0$ 暂记估计为零。无样本的情况不应隐藏，这个取值只为下面的均方误差计算定义完整的估计量。

**命题 50.2（一个可执行的精度选择）。** 在上述条件下，对足够小的 $\epsilon$，该估计的均方误差由常数倍

$$
 \epsilon^{2r}+\frac1{N\epsilon^d}
\tag{50.4}
$$

控制。因此可以取 $\epsilon_N$ 为 $N^{-1/(2r+d)}$ 的常数倍，得到均方误差的上界阶 $N^{-2r/(2r+d)}$。

**证明。** 对 $M=m>0$，已收样本相互独立，均值是 $\mu_\epsilon=\int g\,d\Pi_\epsilon$，平均的方差至多 $1/m$。又 $|\mu_\epsilon-\int g\,d\Pi_0|\le2\|\Pi_\epsilon-\Pi_0\|_{\rm TV}=O(\epsilon^r)$。因此足够控制 $\mathbb E[1_{\{M>0\}}/M]$ 和 $P(M=0)$。写 $p=A_\epsilon$；二项式公式给
$$
 \mathbb E\frac1{M+1}
 =\frac{1-(1-p)^{N+1}}{(N+1)p},
$$
可由对 $(1-p+px)^N$ 在 $[0,1]$ 上积分得到。对 $m\ge1$ 有 $1/m\le2/(m+1)$；另有 $P(M=0)=(1-p)^N\le e^{-Np}\le1/(Np)$。这些误差都受 $O(1/(N\epsilon^d))$ 控制，于是得到（50.4）。平衡两项的幂次给所述容忍度与上界阶。

这里 $d$ 是**所比较摘要的维度**，不是未知参数个数。降低摘要维度可以显著增加接收率，但若因此丢掉关于参数的信息，就会换掉被估计的后验。式（50.4）不是所有模型都必须付出同样误差的下界；例如摘要的似然在球内恰好平坦时，缩小球不会再降低偏差。

## 习题

[查看本章题解](SOLUTIONS.md#第五十章)

<div data-mb-exercise="ch50-ex01">

**练习 50.1（球中半径的矩）。** 对单位 $d$ 维球内均匀的 $U$，计算 $\mathbb E\|U\|^k$，其中 $k>0$。检查定理中用到的两个特例。

</div>

<div data-mb-exercise="ch50-ex02">

**练习 50.2（二次平滑项并不总是零）。** 两参数先验各一半，在 $[-1,1]$ 上条件密度分别为 $1/2$ 和 $3(1+s^2)/8$。观测 $s_0=0$，$0<\epsilon\le1$。求第二个参数的精确摘要后验、ABC 后验与总接受率，给出后验差的首项。

</div>

<div data-mb-exercise="ch50-ex03">

**练习 50.3（六维的模拟代价）。** 若 $d=6$ 且有二阶光滑性，按（50.4）平衡两项。求 $\epsilon_N$、均方误差上界、平均接收次数各自的幂阶。

</div>

<div data-mb-exercise="ch50-ex04">

**练习 50.4（球内恰好平坦）。** 若对先验几乎处处的参数，密度 $p_\theta$ 在同一半径 $\epsilon_0$ 的球内恒等于 $p_\theta(s_0)$，求 $\Pi_\epsilon$ 和 $A_\epsilon$ 当 $0<\epsilon<\epsilon_0$。在这个范围是否值得只为减少偏差而缩小球？

</div>

<div data-mb-exercise="ch50-ex05">

**练习 50.5（一个真正的一次偏差）。** 两参数先验各一半，条件密度在 $[-1,1]$ 上分别为 $1/2$、$1/4+|s|/2$。仍观测 $s_0=0$，求第二个参数 ABC 后验与精确摘要后验之差，说明仅有 Lipschitz 时为何无法普遍保证二次偏差。

</div>
