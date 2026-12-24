# 第九十一章 小偏差窗口中的双向条件分枝链及其缩放极限

上一章给出了单个临界代数的条件种群分布及首次分枝时间偏移。将那些边际同时组织为一条按整数时间索引的过程，可以更完整地描述小偏差事件下的分枝历史。本章构造双向时间的条件 Markov 链，证明有限窗口联合收敛，并在同一概率空间上把该链未来的缩放种群与条件极限变量耦合起来，得到几乎处处的缩放极限。

## 91.1 后代转移与 Schröder 特征向量

沿用 $P,p,\mu,\beta,a_j,F_j,H,\sigma,E_n(v)$ 的记号。对 $i,j\ge1$，令普通种群转移概率

$$
Q_{ij}=[z^j]P(z)^i .
$$

因为后代数至少为1，$Q_{ij}=0$ 当 $j<i$；每行概率和为一。由 Schröder 方程 $K(P(z))=pK(z)$，比较系数给

$$
\sum_{i\ge1}a_i Q_{ij}=p a_j .
$$

对固定 $j$，求和只含 $i\le j$，因此系数比较没有无穷重排问题。另一方面 $i$ 棵独立子树的分枝等式给，对于任何 $u>0$ 和整数 $\ell$，

$$
F_i(\mu^\ell u)=\sum_{j\ge1} Q_{ij} F_j(\mu^{\ell+1}u).
$$

这两个等式分别控制时间两端的概率一致性：前者是正系数 $a_i$ 的左特征向量关系，后者是未来极限阈值的后向传播。

## 91.2 临界窗口的条件转移与联合分布

给定 $E_n(v)$，则在第 $n+\ell$ 代种群为 $i$ 的条件下，下一代为 $j$ 的概率为

$$
Q_{ij}^{(v,\ell)}=
Q_{ij}\frac{F_j(\mu^{\ell+1}v)}{F_i(\mu^\ell v)} .
$$

分母严格正，并由第91.1节第二个等式知每行和为一。推导时可先条件于完整的 $\mathcal F_{n+\ell}$：给定当前种群数量，未来子树独立于过去，阈值事件只依赖未来的总极限；Bayes 公式因此给同一转移，不再依赖更早的历史。这个转移随 $\ell$ 变化，但不依赖 $n$。

对连续整数窗口 $r\le\ell\le s$，取种群路径 $i_r,\ldots,i_s$。普通链的路径概率乘以最后一代之后的阈值条件表达给

$$
\begin{aligned}
&\mathbb P(Z_{n+r}=i_r,\ldots,Z_{n+s}=i_s,E_n(v))\\
&\quad=p^{n+r}a_{n+r,i_r}
\left(\prod_{\ell=r}^{s-1}Q_{i_\ell i_{\ell+1}}\right)
F_{i_s}(\mu^s v).
\end{aligned}
$$

所以给定 $E_n(v)$ 随 $n\to\infty$ 的极限路径概率为

$$
\boxed{
\Pi_{v;r,s}(i_r,\ldots,i_s)=
\frac{p^r a_{i_r}}{H(v)}
\left(\prod_{\ell=r}^{s-1}Q_{i_\ell i_{\ell+1}}\right)
F_{i_s}(\mu^s v).
}
$$

它的总质量为一，可从最右侧依次用 $F_i$ 的后向传播式消去状态，最后剩 $p^r\sum_i a_iF_i(\mu^r v)/H(v)=1$。因此有限窗口中的条件路径分布也按全变差收敛。更直接地，起点边际 $\pi_{v,r}$ 的条件全变差收敛已由第90章证明，后续转移恰好与极限转移完全相同，有限路径的全变差差不超过起点边际的差（条件 Markov 核的总质量为一）。

从右移除末状态的相容性由 $F_i$ 后向传播给出；从左移除首状态，则由 $\sum_i a_i Q_{ij}=p a_j$ 给出：

$$
\sum_{i_r} p^r a_{i_r}Q_{i_r i_{r+1}}=p^{r+1}a_{i_{r+1}}.
$$

所以这些窗口分布确实构成全体整数时间的相容概率族。由 Kolmogorov 扩张定理，存在整数索引过程 $(\mathcal Z^{(v)}_\ell)_{\ell\in\mathbb Z}$，其有限窗口分布为 $\Pi_{v;r,s}$。这就是在小偏差尺度上的双向条件分枝链：边际为 $\pi_{v,\ell}$，前向转移为 $Q^{(v,\ell)}$。

## 91.3 双向链的过去与未来

所有前向转移只允许 $j\ge i$，故几乎处处 $(\mathcal Z^{(v)}_\ell)$ 随整数时间非减。由第90章，

$$
\mathbb P(\mathcal Z_\ell^{(v)}=1)
=\frac{p^\ell F_1(\mu^\ell v)}{H(v)}
\longrightarrow1\quad(\ell\to-\infty).
$$

因为过程为正整数且非减，向过去存在路径上的下极限；上述概率极限保证它几乎处处为1。因此几乎每条路径都在某个有限整数时刻以前始终为一。定义 $\tau_v=\inf\{\ell\in\mathbb Z:\mathcal Z^{(v)}_{\ell+1}>1\}$，则其尾部恰为 $S_v(\ell)$，与第90章的 $D_v$ 同分布。

向未来，对任意固定整数 $K$，有

$$
\mathbb P(\mathcal Z_\ell^{(v)}\le K)
=\frac{p^\ell}{H(v)}\sum_{j=1}^K a_j F_j(\mu^\ell v)
\le \frac{p^\ell}{H(v)}\sum_{j=1}^K a_j\longrightarrow0\quad(\ell\to+\infty).
$$

由路径非减性，未来上极限存在；对每个有限 $K$，极限仍不超过 $K$ 的概率为零。故 $\mathcal Z_\ell^{(v)}\to\infty$ 几乎处处。下面加强这一结论：经 $\mu^{-\ell}$ 缩放之后，它几乎必然收敛到一个有限的随机量，正好是原条件尺度下的极限测度截断。

## 91.4 与条件尺度极限变量的联合耦合

记条件尺度变量 $V_n=\mu^nW$，在事件 $E_n(v)$ 下取值于 $(0,v]$。对任意 $0\le u\le v$，将第91.2节路径概率公式中的最后一个 $v$ 替换为 $u$、分母仍保留条件阈值 $v$，得到

$$
\begin{aligned}
&\mathbb P(Z_{n+r}=i_r,\ldots,Z_{n+s}=i_s,V_n\le u\mid E_n(v))\\
&\longrightarrow
\frac{p^r a_{i_r}}{H(v)}
\left(\prod_{\ell=r}^{s-1}Q_{i_\ell i_{\ell+1}}\right)
F_{i_s}(\mu^s u).
\end{aligned}
$$

右侧是关于 $u$ 非减且连续的累计函数，对应于窗口离散状态与截断尺度变量的联合有限测度。令 $u=v$ 得第91.2节路径分布；从左右移除状态的相容性证明同样成立，因为 $F_i$ 后向传播对每个 $u$ 都成立。只保留尺度变量并求和所有状态（以单代窗口为例），有

$$
\frac{p^r}{H(v)}\sum_j a_jF_j(\mu^r u)=H(u)/H(v).
$$

由 Kolmogorov 扩张定理，可在双向过程的概率空间上同时定义一个变量 $V^{(v)}$，其分布为截断归一化的 $\sigma$：

$$
\mathcal L(V^{(v)})=\sigma|_{[0,v]}/H(v).
$$

而且对任意整数 $\ell$、正整数 $j$，

$$
\mathbb P(\mathcal Z_\ell^{(v)}=j,V^{(v)}\in du)
=\frac{p^\ell a_j}{H(v)}
\left.\mathcal L(\mu^{-\ell}S_j)(du)\right|_{[0,v]},
$$

这里$S_j=W_1+\cdots+W_j$ 是 $j$ 个独立原极限的和。该式的意思是联合有限测度的等式，不是说在 $\mathcal Z_\ell^{(v)}=j$ 条件下仍无截断；给定有限阈值后还需除以相应截断概率。

## 91.5 未来缩放种群几乎处处收敛

**引理（Schröder 系数累计界）。** 存在 $C<\infty$，使任意整数 $M\ge1$ 满足 $\sum_{j\le M}a_j\le C M^\beta$。

**证明。** 由 $\mathbb EW=1$，$L(1/M)\ge1-1/M$。当 $M\ge2$，对任意 $j\le M$ 有 $L(1/M)^j\ge(1-1/M)^M\ge e^{-2}$（用 $\log(1-1/M)\ge-1/(M-1)$）。故

$$
\sum_{j\le M}a_j\le e^2\sum_{j\le M}a_jL(1/M)^j\le e^2K(L(1/M)).
$$

由第88章 Laplace 周期函数，$K(L(t))=t^{-\beta}C_1(\log t)$，$C_1$ 为正、连续有界的周期函数。令 $t=1/M$ 即给界；$M=1$ 时调整常数。证毕。

**定理（双向条件链的未来尺度极限）。** 对第91.4节构造的联合过程，

$$
\boxed{\mu^{-\ell}\mathcal Z_\ell^{(v)}\longrightarrow V^{(v)}
\quad\text{几乎处处，当 }\ell\to+\infty.}
$$

**证明。** 固定 $\epsilon>0$，由联合单代概率，求和得到

$$
\mathbb P\big(|V^{(v)}-\mu^{-\ell}\mathcal Z_\ell^{(v)}|>\epsilon\big)
=\frac{p^\ell}{H(v)}\sum_{j\ge1}a_j
\mathbb P\big(|S_j-j|>\epsilon\mu^\ell,\ S_j\le v\mu^\ell\big).
$$

取 $M_\ell=\lceil4v\mu^\ell\rceil$。先对 $j\le M_\ell$ 去掉阈值限制。因 $\operatorname{Var}(S_j)=j\operatorname{Var}(W)<\infty$，Chebyshev 不等式及上面的累计系数界给

$$
\begin{aligned}
\frac{p^\ell}{H(v)}\sum_{j\le M_\ell}a_j\mathbb P(|S_j-j|>\epsilon\mu^\ell)
&\le\frac{p^\ell\operatorname{Var}(W)M_\ell}{H(v)\epsilon^2\mu^{2\ell}}\, C M_\ell^\beta\\
&=O_{\epsilon,v}(\mu^{-\ell}).
\end{aligned}
$$

最后一步使用 $M_\ell=O_v(\mu^\ell)$ 与 $p^\ell=\mu^{-\beta\ell}$。

再对 $j>M_\ell$，利用 $L(t)=1-t+o(t)$ 当 $t\downarrow0$（由 $\mathbb EW=1$），选择固定 $t_0>0$ 使 $L(t_0)\le e^{-t_0/2}$。已知 $j>4v\mu^\ell$，指数 Markov 界给

$$
\mathbb P(S_j\le v\mu^\ell)\le e^{t_0v\mu^\ell}L(t_0)^j
\le e^{-t_0 j/4}.
$$

所以大种群尾部至多为

$$
\frac{p^\ell}{H(v)}e^{-t_0 M_\ell/8}K(e^{-t_0/8}) .
$$

因为 $M_\ell\asymp_v\mu^\ell$，该量关于 $\ell\to\infty$ 可和。小种群项 $O_{\epsilon,v}(\mu^{-\ell})$ 也是可和级数。因此对每个 $\epsilon>0$，上述偏差事件概率之和有限。由第一 Borel–Cantelli 引理，取 $\epsilon=1/k$ 的可数列同时使用，即得几乎处处收敛。

这个结果从条件过程的联合有限维概率出发，并未假定在新的条件链上 $(\mu^{-\ell}\mathcal Z_\ell^{(v)})$ 仍是鞅（它通常不会保留无条件分枝的鞅结构）。它也解释了为何小偏差窗口中有限的种群数，在继续向未来推进时恢复了尺度 $\mu^\ell$，但其随机极限分布不再是原始 $W$，而是 Schröder 极限测度在阈值 $v$ 内的归一化限制。

## 习题

<div data-mb-exercise="ch91-ex01">

从 $K(P(z))=pK(z)$ 及分枝方程分别推导 $Q$ 的特征向量关系、$F_i$ 的后向传播式，并说明后者给出的条件转移每行概率和为一。

</div>
<div data-mb-exercise="ch91-ex02">

核对有限窗口联合概率由起点边际和条件转移作乘积得到的望远镜抵消。分别验证从左侧和右侧移除状态时的相容性。

</div>
<div data-mb-exercise="ch91-ex03">

证明双向条件链几乎处处在足够早的整数时间恒为1、并在足够晚的整数时间趋于无穷。说明这两个方向的证明为什么都依赖种群路径的单调性。

</div>
<div data-mb-exercise="ch91-ex04">

详细证明 Schröder 系数累计界 $\sum_{j\le M}a_j\le C M^\beta$，指出为何不需要对单个 $a_j$ 引用更精确的渐近公式。

</div>
<div data-mb-exercise="ch91-ex05">

从联合单代概率推导第91.5节的偏差表达式。分别核对小种群与大种群的概率和估计，并用 Borel–Cantelli 证明几乎处处尺度极限。为何这一证明不要求条件链仍具有鞅结构？

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
