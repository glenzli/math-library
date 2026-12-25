# 第四百三十三章　重启游走、PageRank 与 resolvent：怎样用随机路径给有向图定义稳定的访问权重？

在连通无向图上，简单随机游走的平稳分布由各顶点度数直接确定。对有向图则远没有这么简单：不同的出边与入边角色不再对称，某些顶点可能无法从另一些顶点到达，沿边反复游走还可能被封闭分支永久吸收。若希望得到一个具有明确路径含义、从任意初态都可稳定计算的顶点概率向量，可以给行走加入随机重启机制。每一步或按原图边移动，或舍弃当前位置重新按预定分布选取顶点。本章将严格建立这种过程的平稳公式、迭代收敛、对图转移变化的敏感性及重启稀少时的极限。

## 433.1 一个混合了重启的转移核

设有限状态集合为 $V$（非空），原游走的行随机矩阵为 $P$：各元素非负，每行和一。不假定 $P$ 可逆、不可约或无周期。比如在有向图上，若每个顶点出度为正且均匀选择出边，则 $P$ 就是相应转移矩阵；对于没有出边的顶点，必须先指定一个合法概率行（例如在原处保持），否则还没有定义 Markov 核。

给概率行向量 $\nu$ 和参数 $0\le\alpha<1$，定义重启转移为

$$
 Q=\alpha P+(1-\alpha)\mathbf1\nu.
 \tag{433.1}
$$

其中 $\mathbf1$ 是全一列向量，$\mathbf1\nu$ 的每行都等于 $\nu$。在当前位置 $x$，每步以概率 $\alpha$ 服从 $P(x,\cdot)$，以概率 $1-\alpha$ 独立地从 $\nu$ 选取下一状态。因此 $\alpha$ 称继续概率，$1-\alpha$ 是重启概率。通常将 $\nu$ 取为均匀或某个偏重特定顶点的分布；后者产生个性化 PageRank。

若 $\nu$ 全支撑，则 $Q(x,y)\ge(1-\alpha)\nu(y)>0$，故 $Q$ 不可约且非周期。若 $\nu$ 只是部分支撑，这个性质不一定成立。然而即使无法获得全支撑，重启仍能保证唯一的平稳分布和从任意初态的收敛。

## 433.2 平稳概率与几何长度的路径

定义矩阵

$$
 R_\alpha=\sum_{k=0}^{\infty}\alpha^kP^k.
$$

当 $\alpha=0$ 时这一和为 $I$；当 $0<\alpha<1$ 时，由于 $P^k$ 为行随机矩阵，其各元素不超过一，级数逐元素绝对收敛。有限和的望远镜恒等式为

$$
 (I-\alpha P)\sum_{k=0}^{N}\alpha^kP^k
 =I-\alpha^{N+1}P^{N+1}.
$$

取 $N$ 趋于无穷，右端趋于 $I$；乘法交换方向也成立，得 $R_\alpha=(I-\alpha P)^{-1}$。这个逆矩阵也称参数 $\alpha$ 的 resolvent（预解式）。

**定理（重启游走的平稳概率）。** 对式 (433.1) 的链，存在唯一平稳分布

$$
 \boxed{\ \pi_\alpha=(1-\alpha)\nu(I-\alpha P)^{-1}
 =(1-\alpha)\sum_{k\ge0}\alpha^k\nu P^k.\ }
 \tag{433.2}
$$

**证明。** 各项非负，且概率总质量为 $(1-\alpha)\sum_{k\ge0}\alpha^k=1$，故右端是概率向量。利用几何矩阵级数，有 $\pi_\alpha=\alpha\pi_\alpha P+(1-\alpha)\nu$。由于 $\pi_\alpha\mathbf1=1$，这正是 $\pi_\alpha Q=\pi_\alpha$。反之任何平稳概率 $\mu$ 都满足 $\mu(I-\alpha P)=(1-\alpha)\nu$，而矩阵可逆，故必须等于式 (433.2)，证明唯一性。

这个公式还有直接抽样解释：先从 $\nu$ 取随机起点，然后独立抽取非负整数 $K$，满足 $\Pr(K=k)=(1-\alpha)\alpha^k$；运行原游走 $K$ 步后得到的状态分布，就是 $\pi_\alpha$。$K$ 的均值 $\alpha/(1-\alpha)$ 给出典型路径长度的尺度。因此较小的 $\alpha$ 偏向局部与重启分布，$\alpha$ 接近一时则给较长路径更高权重。

对给定顶点 $y$，还可读出其平稳概率何时为正。若 $\alpha>0$，式 (433.2) 的各项均为非负，故 $\pi_\alpha(y)>0$ 当且仅当存在 $x$ 使 $\nu(x)>0$ 且有某个 $k\ge0$ 使 $P^k(x,y)>0$。这就是说，原图中从重启支撑能够到达的状态正好构成平稳支撑。若 $\alpha=0$，平稳支撑当然就是 $\nu$ 的支撑。

## 433.3 快速收敛与误差控制

对于两概率向量 $\mu,\omega$，有 $(\mu-\omega)\mathbf1=0$，故

$$
 (\mu-\omega)Q=\alpha(\mu-\omega)P,\qquad
 (\mu-\omega)Q^t=\alpha^t(\mu-\omega)P^t.
 \tag{433.3}
$$

后式由归纳法得到，因为零和行向量乘任意行随机矩阵后仍为零和。取总变差利用 Markov 核收缩性质，

$$
 \|\mu Q^t-\omega Q^t\|_{\mathrm{TV}}
 \le\alpha^t\|\mu-\omega\|_{\mathrm{TV}}.
$$

尤其是固定 $\omega=\pi_\alpha$，得到从任意初态出发的误差界

$$
 \|\mu Q^t-\pi_\alpha\|_{\mathrm{TV}}\le\alpha^t.
 \tag{433.4}
$$

若 $0<\alpha<1$ 且目标精度 $0<\eta<1$，充分的迭代次数为 $\lceil\log(1/\eta)/\log(1/\alpha)\rceil$；若 $\alpha=0$，一步即取得平稳分布。该上界甚至不依赖图的连通性。

在大有向图实际计算时，通常使用迭代

$$
 r_{t+1}=\alpha r_tP+(1-\alpha)\nu.
$$

每次沿边聚合概率，再注入重启分布。在不知 $\pi_\alpha$ 的情况下，可用相邻两次迭代的差异作误差证书：由三角不等式及收缩，

$$
 \|r_t-\pi_\alpha\|_{\mathrm{TV}}
 \le \|r_t-r_{t+1}\|_{\mathrm{TV}}+\alpha\|r_t-\pi_\alpha\|_{\mathrm{TV}},
$$

整理得到

$$
 \|r_t-\pi_\alpha\|_{\mathrm{TV}}
 \le \frac{\|r_{t+1}-r_t\|_{\mathrm{TV}}}{1-\alpha}.
 \tag{433.5}
$$

若采用式 (433.2) 的有限项和 $u_N=(1-\alpha)\sum_{k=0}^N\alpha^k\nu P^k$，它是次概率向量，总质量恰为 $1-\alpha^{N+1}$。因缺失项全非负，$\|\pi_\alpha-u_N\|_1=\alpha^{N+1}$。如果将 $u_N$ 归一化为概率 $v_N$，则 $\pi_\alpha=(1-\alpha^{N+1})v_N+\alpha^{N+1}w_N$，其中 $w_N$ 是尾部归一化的概率向量（尾质量为零时不必定义）。所以 $\|v_N-\pi_\alpha\|_{\mathrm{TV}}\le\alpha^{N+1}$。未归一化的误差是向量的一范数，不应直接当作两个概率分布的总变差。

## 433.4 改变重启来源与原图转移的影响

固定 $P,\alpha$，令两份重启分布为 $\nu,\widetilde\nu$，对应平稳分布为 $\pi_\alpha,\widetilde\pi_\alpha$。由式 (433.2) 的线性和总变差收缩，

$$
 \|\pi_\alpha-\widetilde\pi_\alpha\|_{\mathrm{TV}}
 \le(1-\alpha)\sum_{k\ge0}\alpha^k
      \|\nu P^k-\widetilde\nu P^k\|_{\mathrm{TV}}
 \le\|\nu-\widetilde\nu\|_{\mathrm{TV}}.
 \tag{433.6}
$$

因此混合不同重启分布再计算平稳向量，等于先计算各自平稳向量再按同权重混合。

接着让原核 $P$ 变化成 $\widetilde P$，两者共用同一重启分布 $\nu$ 和参数 $\alpha$。记

$$
 \delta=\max_x\|P(x,\cdot)-\widetilde P(x,\cdot)\|_{\mathrm{TV}}.
$$

**定理（转移扰动界）。** 设对应平稳概率为 $\pi,\widetilde\pi$，则

$$
 \|\pi-\widetilde\pi\|_{\mathrm{TV}}
 \le \min\left(1,\frac{\alpha\delta}{1-\alpha}\right).
 \tag{433.7}
$$

**证明。** 两个平稳方程相减，重启项抵消，

$$
 \pi-\widetilde\pi
 =\alpha(\pi-\widetilde\pi)P+\alpha\widetilde\pi(P-\widetilde P).
$$

对零和向量沿用总变差范数的一半一范数表达，第一项至多 $\alpha\|\pi-\widetilde\pi\|_{\mathrm{TV}}$，第二项由 $\widetilde\pi$ 为概率加权的行差凸组合，范数至多 $\alpha\delta$。移项除以 $1-\alpha>0$ 即得第二个上界，另一个上界一来自概率分布的基本性质。证毕。

如果同时变更 $\nu$ 与 $P$，可在两份参数之间插入一个只改重启分布的中间过程，结合式 (433.6) 和式 (433.7)，用两项误差之和作上界。较高继续概率允许更远路径影响平稳权重，却也会放大这个普遍扰动估计中的分母效应；因此稳定性与路径范围并不是同一个选择标准。

## 433.5 当重启变少

假设原核 $P$ 有唯一平稳概率 $\pi$（特别地有限不可约链满足，不要求非周期）。我们证明

$$
 \lim_{\alpha\uparrow1}\pi_\alpha=\pi.
 \tag{433.8}
$$

事实上概率单纯形是紧集。任取一列 $\alpha_j\uparrow1$，任何 $\pi_{\alpha_j}$ 的收敛子列极限 $\mu$ 都是概率向量。沿该子列由 $\pi_{\alpha_j}=\alpha_j\pi_{\alpha_j}P+(1-\alpha_j)\nu$ 取极限，得到 $\mu=\mu P$，故 $\mu=\pi$。所有收敛子列只能趋向同一个概率向量，所以整个序列收敛；由任意性得式 (433.8)。

既然允许原核具有周期性，这个结论不是说固定步长分布 $\nu P^k$ 必然收敛。例如 $P$ 为确定性二状态交换，初态 $a$，取 $\nu=\delta_a$。重启平稳概率为

$$
 \pi_\alpha(a)=\frac{1-\alpha}{1-\alpha^2}=\frac1{1+\alpha},
 \qquad
 \pi_\alpha(b)=\frac{\alpha}{1+\alpha},
$$

当 $\alpha\uparrow1$ 时趋于均匀概率，尽管不带重启的原游走每步来回交替。

若原核存在多份平稳分布，则极限可能依赖 $\nu$；最简单的例子 $P=I$，式 (433.2) 给 $\pi_\alpha=\nu$，与 $\alpha$ 无关。因此不能将稀少重启的极限一律称作某个由原图唯一决定的概率。

## 433.6 有向路径的算例

考虑有向路径 $a\to b\to c$，在终点 $c$ 指定保持不变的转移。取重启分布 $\nu=\delta_a$。长度为零的路径仍在 $a$，恰一步到达 $b$，至少两步则停留于 $c$。由式 (433.2) 直接得到

$$
 \pi_\alpha(a)=1-\alpha,\quad
 \pi_\alpha(b)=(1-\alpha)\alpha,\quad
 \pi_\alpha(c)=\alpha^2.
$$

例如 $\alpha=3/4$，三点概率分别为 $1/4,3/16,9/16$。原图上的终点吸收效应仍体现在较大的 $c$ 概率，却因重启使此前的顶点也获得正概率。若改用 $\nu=\delta_c$，重启始终在吸收点，平稳分布仍是 $\delta_c$；由式 (433.6)，两种重启得到的分布可以按起点混合权重直接叠加。

## 习题

<div data-mb-exercise="ch433-ex01">

给有向路径 $0\to1\to2\to3$，末端 3 保持不变，重启分布为 $\delta_0$，继续概率 $\alpha=1/2$。求重启平稳向量，并用平稳方程核对。

</div>

<div data-mb-exercise="ch433-ex02">

若继续概率 $\alpha=4/5$，当前迭代的总变差相邻差异为 $1/1000$，使用式 (433.5) 给出当前迭代距平稳分布的上界。使用式 (433.4) 求从任意初态保证总变差不超过 $1/100$ 的整数步数上界。

</div>

<div data-mb-exercise="ch433-ex03">

在两状态确定性交换链 $a\leftrightarrow b$ 上，取继续概率 $\alpha=2/3$，重启分布 $\nu_1=\delta_a$ 与 $\nu_2=\delta_b$。求对应平稳分布及其总变差。若重启分布改为 $\nu=(\nu_1+2\nu_2)/3$，求平稳概率。

</div>

<div data-mb-exercise="ch433-ex04">

取 $\alpha=9/10$，原转移矩阵有一行从概率分布 $(1/2,1/4,1/4)$ 变成 $(1/2,3/10,1/5)$，其余行均不变。重启分布保持不变。用式 (433.7) 给平稳概率总变差上界；再说明 $\alpha=1/2$ 时同样修改的上界如何改变。

</div>

<div data-mb-exercise="ch433-ex05">

给原核 $P=I$，任取两状态空间上的重启分布 $\nu$。求 $\pi_\alpha$、从确定初态 $x$ 出发经过 $t$ 步的分布，并证明式 (433.4) 在 $\nu$ 集中于另一状态时精确达到。

</div>
