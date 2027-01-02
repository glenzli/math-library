# 第一百八十章 Lattès 有限长度统一压力误差与周期点偏差计数

固定指数倾斜参数下，解析谱隙给出压力、协方差及大偏差结论。随参数增大，谱隙常数未必保持一致。本章利用正本征函数的对数 Lipschitz 界，建立不依赖谱隙衰减速度的有限长度压力误差；再构造环面周期格网与轨道平均的确定性耦合，把大偏差原理传递至周期点测度，并讨论最小周期恰等于给定长度时的点数估计。

## 180.1 全实倾斜下的有限长度压力界

保持第176–179章记号：$T:X\to X$ 为倍乘 Lattès 映射，$X$ 带平坦商度量 $d_Q$，直径为 $D_Q$，$D=\deg T>1$、$\rho=D^{-1/2}<1$。取 Lipschitz 向量观测 $f:X\to\mathbb R^d$，其 Lipschitz 常数记 $L_f$，$\mu$ 为原平衡概率，$S_n f=\sum_{j=0}^{n-1}f\circ T^j$。定义

$$
Z_n(t)=\mu(e^{t^T S_n f}),\qquad \Lambda(t)=\log\lambda_t,
\qquad t\in\mathbb R^d.
$$

由第172章应用于势 $t^Tf$，存在 $\mu(h_t)=1$ 的正本征函数，且

$$
\operatorname{Lip}(\log h_t)\le K_t=\frac{L_f\rho}{1-\rho}\|t\|.
$$

因 $\mu$ 为概率，用函数值比和积分归一化得 $e^{-K_tD_Q}\le h_t(x)\le e^{K_tD_Q}$ 对所有 $x$。归一化 Markov 转移 $M_t$ 满足

$$
\mathcal L_t^n 1=\lambda_t^n h_t M_t^n(1/h_t),\qquad
Z_n(t)=\mu(\mathcal L_t^n1).
$$

由于 Markov 平均保持常数和正性，$1/h_t$ 经迭代平均后的值仍属于 $[e^{-K_tD_Q},e^{K_tD_Q}]$。乘以 $h_t$ 后积分，并利用 $\mu(h_t)=1$，得

$$
\boxed{|\log Z_n(t)-n\Lambda(t)|\le C_0\|t\|,\qquad
C_0=\frac{D_Q L_f\rho}{1-\rho}.}
$$

此界对所有正整数 $n$ 和全部实向量 $t$ 同时成立。它没有引用随参数变化的谱间隙，也不要求参数位于预设有界区间；代价是误差随参数范数线性增加。第179章已证明不同周期点均匀平均的指数矩

$$
W_n(t)=\frac1{|F_n|}\sum_{p\in F_n}e^{t^TS_nf(p)},\qquad F_n=\{p:T^np=p\}
$$

满足 $|\log W_n(t)-\log Z_n(t)|\le C_2\|t\|$。因此同样有

$$
\boxed{|\log W_n(t)-n\Lambda(t)|\le(C_0+C_2)\|t\|.}
$$

若 $\|t_n\|=o(n)$，则两种有限长度的每步对数矩与 $\Lambda(t_n)$ 的差均为 $o(1)$，即使 $t_n$ 无界也成立。下一章将应用该全实参数误差估计。

## 180.2 周期格网与轨道平均的耦合

记 $A_n(x)=S_nf(x)/n$。将原环面上的均匀随机点 $u$ 按第179章的基本区域分割，与格网点 $g^\pm(u)\in G_n^\pm$ 配对。由于各区域等面积，$g^\pm(u)$ 均匀分布于对应格网。该章证明整段轨道和的差范数不超过 $C_2$，故

$$
\|A_n(\pi u)-A_n(\pi g^\pm(u))\|\le C_2/n.
$$

再独立选择格网符号，概率为 $|G_n^\pm|/(|G_n^+|+|G_n^-|)$，于是配对后球面点分布 $\widetilde\eta_n$ 按两个格网索引总数归一化。由第179章（亦见第164章）的精确重复计数，每个 $F_n$ 中的点恰出现两次：普通正负一对提升在一套格网出现，固定于取负的单个提升则同时出现于两套格网。因此 $\widetilde\eta_n$ 精确等于 $F_n$ 上不同点均匀概率 $\eta_n$，得到两个边缘分别为 $\mu$ 和 $\eta_n$ 的耦合。

设 $F\subset\mathbb R^d$ 闭，记 $F^\delta=\{a:\operatorname{dist}(a,F)\le\delta\}$（空集的邻域取空），$G\subset\mathbb R^d$ 开，$G_{-\delta}=\{a:\operatorname{dist}(a,G^c)>\delta\}$（若 $G^c$ 为空，距离取无穷）。利用上述耦合，

$$
\begin{aligned}
\eta_n(A_n\in F)&\le\mu(A_n\in F^{C_2/n}),\\
\eta_n(A_n\in G)&\ge\mu(A_n\in G_{-C_2/n}).
\end{aligned}
$$

这两个关系控制的是集合事件，不只是连续测试函数的积分。由于两套格网的精确计重，比较不需要附加概率比常数。

上述格网配对可选为 Borel 映射：每套有限格网给出半开平行四边形的有限分割，必要时在零面积公共边界采用固定编号规则分配。由此定义的格网点映射可测，且各索引的概率仍为归一化格胞面积。因而集合事件的概率比较具备真正的联合概率耦合，而非仅点对距离的存在性陈述。

## 180.3 不同周期点轨道平均的大偏差

由第177—178章，$A_n$ 在 $\mu$ 下满足速度为 $n$ 的大偏差原理，良好速率函数 $I$ 为 $\Lambda$ 的凸共轭，有限域为紧旋转向量集 $\mathcal R_f$。由于 $A_n$ 满足 $\|A_n(x)\|\le \sup_x\|f(x)\|$，轨道平均的取值均属于固定紧球。

对闭集 $F$，任意固定 $\delta>0$，足够大 $n$ 有 $F^{C_2/n}\subset F^\delta$；上节和原测度闭集上界给

$$
\limsup_{n\to\infty}n^{-1}\log\eta_n(A_n\in F)
\le-\inf_{a\in F^\delta}I(a).
$$

当 $\delta\downarrow0$，这些下确界趋向 $\inf_F I$：否则可取有限速率的近似极小点序列，其位于某个紧水平集，聚点属于 $F$，由下半连续性矛盾。这也处理了 $\inf_F I=+\infty$ 的情形。对开集 $G$ 和任意 $a\in G$，选开球 $B(a,r)\subset G$，则足够大 $n$ 时 $B(a,r/2)\subset G_{-C_2/n}$。原测度开集下界给

$$
\liminf_{n\to\infty}n^{-1}\log\eta_n(A_n\in G)
\ge-\inf_{b\in B(a,r/2)}I(b)\ge-I(a).
$$

对 $a\in G$ 取上确界，得到开集下界。因此 $\eta_n$ 下的周期轨道平均与原测度下的轨道平均具有相同的大偏差速度及良好速率函数 $I$。

## 180.4 固定倾斜后的周期大偏差

对任何固定 $t$，定义加权周期概率

$$
d\eta_{n,t}(p)=W_n(t)^{-1}e^{n t^T A_n(p)}d\eta_n(p).
$$

其速率函数相对于原始速率作线性倾斜及归一化修正：

$$
\boxed{I_t(a)=I(a)-t^Ta+\Lambda(t).}
$$

证明如下。对开集 $G$、任意 $a\in G$ 且 $I(a)<\infty$，选择小开邻域 $V\subset G$ 使 $t^Tb\ge t^Ta-\epsilon$ 在 $V$ 成立。由原周期下界，加权未归一概率的对数下极限至少为 $t^Ta-\epsilon-I(a)$；让 $\epsilon\downarrow0$ 并优化 $a$。对闭集 $F$，在包含全部轨道平均的紧球内，线性函数 $t^Ta$ 的值域有界，故可用有限个长度 $\epsilon$ 的闭区间覆盖。每个闭片 $F\cap\{v_j\le t^Ta\le v_j+\epsilon\}$ 上的指数权至多 $e^{n(v_j+\epsilon)}$。用原大偏差上界及有限和对数极限的最大值界，得到未归一概率的上极限至多 $\sup_F(t^Ta-I(a))+\epsilon$，再令 $\epsilon\downarrow0$。最后 $n^{-1}\log W_n(t)\to\Lambda(t)$，得到所述速率。

非负性由凸共轭定义推出。速率的零点存在，因为 $\nabla\Lambda(t)$ 实现双对偶等式；零点亦唯一：若 $I_t(a)=0$，则 $a$ 是可微凸函数 $\Lambda$ 在 $t$ 处的次梯度，故必等于 $\nabla\Lambda(t)$。因此固定倾斜下的周期平均指数集中于唯一斜率，即使 Hessian 存在退化方向亦成立。不必据此认为周期加权过程与平稳逆像过程具有相同的有限维分布。

固定倾斜下的指数集中可具体表为：对任意 $\epsilon>0$，若闭集 $\{a:\|a-\nabla\Lambda(t)\|\ge\epsilon\}$ 与有限速率域相交，则在该交集上 $I_t$ 取得严格正的最小值，因为有限域紧、速率下半连续、唯一零点不在交集中。若交集为空，下确界为无穷。于是周期概率的闭集大偏差上界给严格负（或负无穷）的对数上极限。

## 180.5 从概率到周期点数以及准确周期的限制

记 $N_n(E)=|\{p\in F_n:A_n(p)\in E\}|$。第163章给 $|F_n|=D^n+1$，所以概率界准确转换为

$$
\begin{aligned}
\liminf_{n\to\infty}n^{-1}\log N_n(G)&\ge\log D-\inf_G I,\\
\limsup_{n\to\infty}n^{-1}\log N_n(F)&\le\log D-\inf_F I .
\end{aligned}
$$

约定零点数的对数为 $-\infty$。对最小周期恰为 $n$ 的点数 $N_n^{\mathrm{ex}}(E)$，上界自动成立；但下界需要区分较短周期的点。所有最小周期真整除 $n$ 的点位于 $\bigcup_{d\mid n,d<n}F_d$；每个真因子 $d\le n/2$，所以总数不超过 $n(D^{n/2}+1)$。若开集 $G$ 满足 $\inf_G I<\frac12\log D$，则原开集点数的下指数严格大于 $\frac12\log D$，从总点数扣去这个可能的重复周期数不会改变对数下界，于是

$$
\boxed{\liminf_{n\to\infty}n^{-1}\log N_n^{\mathrm{ex}}(G)
\ge\log D-\inf_G I\quad\left(\inf_G I<\tfrac12\log D\right).}
$$

每条最小周期恰为给定长度的轨道包含 $n$ 个点，且轨道平均与起始点无关。因此由点数变为轨道数只需除以 $n$，相应指数界不变。当开集的速率下确界过于接近 $\log D$ 时，上述短周期点数的扣除估计不足以得到相同的下界；全部不动点的大偏差原理本身不能保证普遍的最小周期计数公式。

最小周期计数下界的扣除步骤可写得更明确：设 $a_0=\inf_G I<\frac12\log D$，任取 $\epsilon>0$ 使 $b=\log D-a_0-\epsilon>\frac12\log D$。充分大的 $n$ 下，$N_n(G)\ge e^{nb}$；短周期点数与这一界的比至多 $n(D^{n/2}+1)e^{-nb}\to0$。因此 $N_n^{\mathrm{ex}}(G)\ge e^{nb}(1-o(1))$，再令 $\epsilon\downarrow0$ 即得所述指数下界；不会因相减而失去正性。

## 习题

<div data-mb-exercise="ch180-ex01">

由正本征函数的对数 Lipschitz 界与 Markov 归一化证明全参数有限长度压力误差，并推广至不同周期点指数矩。

</div>

<div data-mb-exercise="ch180-ex02">

构造两套格网混合的轨道平均耦合，证明闭、开集的概率比较，并验证混合后的球面点分布恰为不同点均匀概率。

</div>

<div data-mb-exercise="ch180-ex03">

从原测度的大偏差及耦合比较证明不同周期点平均的大偏差，说明闭集缩小邻域时下确界的极限。

</div>

<div data-mb-exercise="ch180-ex04">

对固定倾斜周期概率证明速率为 $I_t$，并证明其零点唯一。

</div>

<div data-mb-exercise="ch180-ex05">

将不同周期点的大偏差转换成点数指数界；对满足 $\inf_G I<(\log D)/2$ 的开集，证明准确最小周期计数下界仍成立，并解释轨道计数的差别。

</div>

[本章习题解答](SOLUTIONS.md#第一百八十章)
