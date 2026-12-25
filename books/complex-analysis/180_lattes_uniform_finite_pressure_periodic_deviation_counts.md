# 第一百八十章 Lattès 有限长度统一压力误差与周期点偏差计数

固定指数倾斜参数下，解析谱隙给出压力、协方差和大偏差。但谱隙常数可能在倾斜增强时迅速退化，因而不能直接用于随长度改变的参数。借助第172章正本征函数的对数 Lipschitz 界，可以得到不依赖谱隙速度的有限长度压力误差。本章再用环面周期格网构造轨道平均的确定性小位移耦合，把原测度下的偏差原理传到周期点，并区分满足周期方程和具有准确最小周期的点数。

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

由于 Markov 平均保持常数，其对 $1/h_t$ 的平均值仍在 $[e^{-K_tD_Q},e^{K_tD_Q}]$。乘以 $h_t$ 后积分，而 $\mu(h_t)=1$，得到

$$
\boxed{|\log Z_n(t)-n\Lambda(t)|\le C_0\|t\|,\qquad
C_0=\frac{D_Q L_f\rho}{1-\rho}.}
$$

此界对所有正整数 $n$ 和全部实向量 $t$ 同时成立。它没有引用随参数变化的谱间隙，也不要求参数位于预设有界区间；代价是误差随参数范数线性增加。第179章已证明不同周期点均匀平均的指数矩

$$
W_n(t)=\frac1{|F_n|}\sum_{p\in F_n}e^{t^TS_nf(p)},\qquad F_n=\{p:T^np=p\}
$$

满足 $|\log W_n(t)-\log Z_n(t)|\le C_2\|t\|+\log4$。因此同样有

$$
\boxed{|\log W_n(t)-n\Lambda(t)|\le(C_0+C_2)\|t\|+\log4.}
$$

当 $\|t_n\|=o(n)$ 时，两种有限长度的每步对数矩皆与 $\Lambda(t_n)$ 相差 $o(1)$，即使 $t_n$ 自身无界。下一章将利用这个全实误差而非交换固定参数极限。

## 180.2 周期格网与轨道平均的耦合

令 $A_n(x)=S_nf(x)/n$。把原环面上均匀点 $u$ 依照第179章基本区域划分，配到格网点 $g^\pm(u)\in G_n^\pm$；各格网区域等面积，所以 $g^\pm(u)$ 恰均匀分布于对应格网。该章证明整个轨道和之差不超过 $C_2$，故

$$
\|A_n(\pi u)-A_n(\pi g^\pm(u))\|\le C_2/n.
$$

再独立选择格网符号，概率为 $|G_n^\pm|/(|G_n^+|+|G_n^-|)$，于是配对后球面点分布 $\widetilde\eta_n$ 按两个格网索引总数归一化，每个 $F_n$ 中的点重复出现1至4次。若 $\eta_n$ 是 $F_n$ 上不同点均匀概率，则每点概率比 $\widetilde\eta_n(\{p\})/\eta_n(\{p\})$ 落在 $[1/4,4]$。

设 $F\subset\mathbb R^d$ 闭，记 $F^\delta=\{a:\operatorname{dist}(a,F)\le\delta\}$（空集的邻域取空），$G\subset\mathbb R^d$ 开，$G_{-\delta}=\{a:\operatorname{dist}(a,G^c)>\delta\}$（若 $G^c$ 为空，距离取无穷）。利用上述耦合，

$$
\begin{aligned}
\eta_n(A_n\in F)&\le4\,\mu(A_n\in F^{C_2/n}),\\
\eta_n(A_n\in G)&\ge\tfrac14\,\mu(A_n\in G_{-C_2/n}).
\end{aligned}
$$

这两个关系控制的是集合事件，不只是连续测试函数的积分。尤其格网密度或点数的差别不会在指数尺度上留下非零常数。

## 180.3 不同周期点轨道平均的大偏差

第177–178章已经给出 $A_n$ 在 $\mu$ 下速度 $n$ 的完整大偏差原理，其良好速率 $I$ 为 $\Lambda$ 的凸共轭，且有限域恰是紧旋转向量集 $\mathcal R_f$。所有 $A_n$ 都在固定紧球内，因为 $\|A_n(x)\|\le \sup_x\|f(x)\|$。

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

对 $a\in G$ 取上确界，完成开集下界。因此 $\eta_n$ 下的周期轨道平均具有与原测度相同的速度和良好速率 $I$；无须依赖周期点转移迹的谱公式。

## 180.4 固定倾斜后的周期大偏差

对任何固定 $t$，定义加权周期概率

$$
d\eta_{n,t}(p)=W_n(t)^{-1}e^{n t^T A_n(p)}d\eta_n(p).
$$

它的速率函数相对原速率平移为

$$
\boxed{I_t(a)=I(a)-t^Ta+\Lambda(t).}
$$

证明如下。对开集 $G$、任意 $a\in G$ 且 $I(a)<\infty$，选择小开邻域 $V\subset G$ 使 $t^Tb\ge t^Ta-\epsilon$ 在 $V$ 成立。由原周期下界，加权未归一概率的对数下极限至少为 $t^Ta-\epsilon-I(a)$；让 $\epsilon\downarrow0$ 并优化 $a$。对闭集 $F$，在包含全部轨道平均的紧球内，线性函数 $t^Ta$ 的值域有界，故可用有限个长度 $\epsilon$ 的闭区间覆盖。每个闭片 $F\cap\{v_j\le t^Ta\le v_j+\epsilon\}$ 上的指数权至多 $e^{n(v_j+\epsilon)}$。用原大偏差上界及有限和对数极限的最大值界，得到未归一概率的上极限至多 $\sup_F(t^Ta-I(a))+\epsilon$，再令 $\epsilon\downarrow0$。最后 $n^{-1}\log W_n(t)\to\Lambda(t)$，得到所述速率。

非负性由凸共轭定义，零点非空是因为 $\nabla\Lambda(t)$ 实现压力的双对偶，且唯一：若 $I_t(a)=0$，则 $a$ 是可微凸函数 $\Lambda$ 在 $t$ 的次梯度，只能等于 $\nabla\Lambda(t)$。因此固定倾斜下，周期平均以指数概率集中到相应唯一斜率，包括压力 Hessian 有退化方向的情形。这里未宣称周期加权过程的有限维分布一定等于平稳逆像过程。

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

每条准确周期轨道恰有 $n$ 个点，且其轨道平均与起始点无关，所以计准确周期轨道而非点只需再除以 $n$，指数界不变。若开集速率太靠近 $\log D$，上述较短周期扣除估计无法给相同下界，不能仅凭全部不动点的偏差原理声称普遍准确周期计数公式。

## 习题

<div data-mb-exercise="ch180-ex01">

由正本征函数的对数 Lipschitz 界与 Markov 归一化证明全参数有限长度压力误差，并推广至不同周期点指数矩。

</div>

<div data-mb-exercise="ch180-ex02">

构造两套格网混合的轨道平均耦合，证明闭、开集的概率比较，包括因子4的来源。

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
