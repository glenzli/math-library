# 第二章　非线性节点和齐频相位的同步

两个节点可以在各自的方程下都越走越远，却在连接后变得越来越接近。决定这一现象的是节点内部把差异拉大的速度，以及耦合通过边把差异拉回来的速度。对相位方程，还要先选一个实数区间来读角度，因为同一个相位相差整圈的实数代表会给出不同的数值差。下面先检查非线性节点的分歧能量，再证明短弧内的相位始终留在所选区间。

## 2.1 节点伸长与图收缩的比较

沿用[第一章](01_graph_laplacians_and_consensus_rates.md)的有限无向加权图、$\mathcal L$ 和 $\kappa>0$，并假定图连通。取整数 $d\ge1$，设 $f:\mathbb R^d\to\mathbb R^d$ 全局 Lipschitz，常数为 $K$。再假定存在 $\ell\in\mathbb R$ 使

$$
\langle x-y,f(x)-f(y)\rangle\le\ell |x-y|^2
\qquad(x,y\in\mathbb R^d).
\tag{2.1}
$$

这称为单侧 Lipschitz 条件。由 Cauchy-Schwarz 可用 $\ell=K$，有些 $f$ 则允许更小甚至负的 $\ell$。考虑相同的节点方程

$$
\dot z_i=f(z_i)+\kappa\sum_j w_{ij}(z_j-z_i),\qquad
z_i(0)=z_i^0 .
\tag{2.2}
$$

因为合成右端在有限维积空间 $(\mathbb R^d)^N$ 上全局 Lipschitz，短区间上的积分方程是压缩映射，按同一 Lipschitz 上界在每个有限时段逐段拼接，得到任意初值下的唯一整体解。

<a id="synchronization-one-sided-lipschitz-threshold"></a>

**定理 2.1（非线性同步的谱隙条件）。** 在上述假设下，令 $\bar z(t)=N^{-1}\sum_i z_i(t)$。对每个 $t\ge0$，

$$
\left(\sum_i|z_i(t)-\bar z(t)|^2\right)^{1/2}
\le e^{-(\kappa\lambda_2-\ell)t}
\left(\sum_i|z_i^0-\bar z(0)|^2\right)^{1/2}.
\tag{2.3}
$$

若 $\kappa\lambda_2>\ell$，所有节点对的距离都以指数速率趋于零。对整个满足 (2.1) 的类，这个条件的临界值是精确的。

**证明。** 记 $r_i=z_i-\bar z$、$E=\tfrac12\sum_i|r_i|^2$。因 $\sum_i r_i=0$，对 $E$ 求导时减去的 $\bar z'$ 不起作用。在节点项中也可统一减去 $f(\bar z)$。再利用 $z_j-z_i=r_j-r_i$，关于耦合的两项按边配对，得到

$$
\begin{aligned}
E'&=\sum_i\langle r_i,f(z_i)-f(\bar z)\rangle
   -\kappa\sum_{i<j} w_{ij}|z_i-z_j|^2\\
&\le 2(\ell-\kappa\lambda_2)E .
\end{aligned}
$$

最后一步分别用了 (2.1) 和命题 1.1 的向量估计。积分此不等式再取平方根，得到 (2.3)。每个节点对的距离至多为 $\sqrt2(2E)^{1/2}$。

为检验临界值，令标量函数 $f(x)=\ell x$，取分歧初值为 $\lambda_2$ 的特征向量。分歧恰乘 $e^{(\ell-\kappa\lambda_2)t}$，在等号时保持原值，在 $\ell>\kappa\lambda_2$ 时增长，故不能在整个函数类上放宽这一条件。$\square$

平均分量满足 $\bar z'=N^{-1}\sum_i f(z_i)$，可与分歧有截然不同的变化。例如 $f(x)=\ell x$ 且 $0<\ell<\kappa\lambda_2$ 时，分歧趋于零，而非零初始平均按 $e^{\ell t}$ 增长。同步描述的是节点间距离，公共轨道的大小需要另外的估计。

## 2.2 一个短弧内的相位会不会先分散

现取齐频相位模型

$$
\dot\theta_i=\omega+\kappa\sum_j w_{ij}\sin(\theta_j-\theta_i),
\tag{2.4}
$$

其中 $\omega\in\mathbb R$ 是所有节点的共同频率，相位本来属于 $\mathbb R/(2\pi\mathbb Z)$。假定初始相位都位于某条长度小于 $\pi$ 的弧上。选择该弧的一段实区间表示，并在里面给每个初相位取实代表 $\theta_i(0)$。在这些实初值上求解 (2.4)，右端全局 Lipschitz，故解唯一且整体存在。把任一初值加 $2\pi$ 的整数倍时，相应实轨道只平移同一整数倍，投影后的相位不变。

令 $\varphi_i(t)=\theta_i(t)-\omega t$，并记

$$
m_0=\min_i\varphi_i(0),\qquad M_0=\max_i\varphi_i(0),\qquad D_0=M_0-m_0<\pi .
$$

定义 $c_0=\sin(D_0)/D_0$ 若 $D_0>0$，而 $D_0=0$ 时令 $c_0=1$。

<a id="synchronization-phase-arc-invariance"></a>

**定理 2.2（短弧保持与齐频相位同步）。** 在上述连通图和实数提升中，所有 $\varphi_i(t)$ 始终属于 $[m_0,M_0]$，且 $\bar\varphi(t)=\bar\varphi(0)$。对每个 $t\ge0$，

$$
\left(\sum_i|\theta_i(t)-\omega t-\bar\varphi(0)|^2\right)^{1/2}
\le e^{-\kappa c_0\lambda_2 t}
\left(\sum_i|\theta_i(0)-\bar\varphi(0)|^2\right)^{1/2}.
\tag{2.5}
$$

**证明。** 写 $M(t)=\max_i\varphi_i(t)$、$m(t)=\min_i\varphi_i(t)$。因为节点数有限且每条轨道为 $C^1$，最大、最小在每个有限区间局部 Lipschitz，因此绝对连续且几乎处处可微。在最大值可微的时刻，取一个达到最大值的节点 $i$，非负的函数 $M-\varphi_i$ 此时取零，所以 $M'=\varphi_i'$。最小值同理。若 $M(t)-m(t)<\pi$，在最大节点上每个差 $\varphi_j-\varphi_i$ 都在 $(-\pi,0]$，所以 $\sin(\varphi_j-\varphi_i)\le0$，给 $M'\le0$。在最小节点上得到 $m'\ge0$。

任选 $D_1$ 使 $D_0<D_1<\pi$。若直径首次达到 $D_1$，在此前区间上由上述导数符号，最大值非增而最小值非降。由连续性，首次到达时的直径也至多为 $D_0$，矛盾。因此直径始终小于 $D_1$，同样的单调性在整个半轴成立，所有实代表都留在初始区间中。

求和时，耦合项因 $w_{ij}=w_{ji}$ 和正弦的奇性而相消，故 $\bar\varphi(t)=\bar\varphi(0)$。令 $E_\varphi=\tfrac12\sum_i|\varphi_i-\bar\varphi(0)|^2$。将导数按边配对，有

$$
E_\varphi'=-\kappa\sum_{i<j}w_{ij}
  (\varphi_i-\varphi_j)\sin(\varphi_i-\varphi_j).
$$

对 $0<x<\pi$，$\sin x/x$ 非增，因为其导数的分子 $x\cos x-\sin x$ 从零开始，且导数为 $-x\sin x\le0$。所以对 $|x|\le D_0$，$x\sin x\ge c_0 x^2$。用 (1.2) 得 $E_\varphi'\le-2\kappa c_0\lambda_2 E_\varphi$。积分再取平方根，即得 (2.5)。$\square$

短弧假设决定了所有相对角的正弦都朝向缩小分歧。例如两个正权边相连的节点取初始相位 $0,\pi$，两节点的正弦耦合均为零，故两者在旋转坐标中始终相差 $\pi$。这一组反相状态的初始弧最短长度恰是 $\pi$。

## 习题

<div data-mb-exercise="soc-02-two-linear-nodes">

**2.1** 取两个节点、一条权重为 $w>0$ 的边和 $f(x)=ax$。求平均和两节点差的演化。给出一个平均发散但两节点同步的参数区间，并检查临界情形。

</div>

<div data-mb-exercise="soc-02-nonlinear-nonexpansion">

**2.2** 对 $f(x)=-x+\tanh x$，证明它全局 Lipschitz，且可在 (2.1) 中取 $\ell=0$。由此求任意连通图上同步速率的一个下界。

</div>

<div data-mb-exercise="soc-02-phase-two-node-exact">

**2.3** 对两个以权重 $w>0$ 相连的齐频节点，令 $\eta(t)$ 为所选提升中的相位差，设 $|\eta(0)|<\pi$。推导 $\eta'=-2\kappa w\sin\eta$，再用 $p(t)=\tan(\eta(t)/2)$ 写出精确解。

</div>

<div data-mb-exercise="soc-02-symmetric-three-phases">

**2.4** 取三节点完全图，每边权重为 $w>0$。在旋转坐标中取初态 $(-a_0,0,a_0)$，其中 $0<a_0<\pi/2$。证明该对称形状保持，推出关于 $a(t)$ 的标量方程，并说明 $a(t)$ 的长期极限。

</div>

<div data-mb-exercise="soc-02-arc-and-connectivity">

**2.5** 分别构造一个初始弧长小于 $\pi$ 但缺乏连通性的无同步例子，以及一个连通但初始弧长恰为 $\pi$ 的无同步例子。都用旋转坐标解释轨道为何保持分歧。

</div>
