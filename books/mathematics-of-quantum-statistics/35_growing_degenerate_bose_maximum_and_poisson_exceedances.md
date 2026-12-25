# 第三十五章　从数量越来越多的等能模式中寻找占据最多的那个，它到底会有多大

上一章证明当模式数与总粒子数同阶增长时，一个固定模式的占据数趋向几何分布，全部模式的经验占据律也趋向确定的几何概率质量。但最大占据数是随全部坐标共同变化的极值统计，不能简单把固定维的独立几何极限套给所有模式。本章利用均匀整数分割的联合超限概率，推出最大占据数的对数尺度、均值的领先阶和整数阈值处的 Poisson 超限极限。这样可以严格否定任何一个模式占据宏观粒子比例的可能性，而不需忽略总粒子数约束。

## 35.1　若若干模式均超过某个阈值，需要怎样计数

沿用 (34.1)–(34.2)，写 $g=g_N$、$N\to\infty$、$g/N\to\gamma\in(0,\infty)$。定义
$$
 q_N=\frac{N}{N+g-1},\qquad
 q_N\to q=\frac1{1+\gamma}\in(0,1),
$$
以及最大占据数 $M_N=\max_{1\le i\le g}K_i$。这里 $q_N$ 与上一章解释独立几何条件律时任选的参数 $N/(N+g)$ 略有差异；现在这个具体比值是为了使联合尾分割之比精确。

固定整数 $d\ge0$ 且 $d\le N$。若要求某一个模式占据至少 $d$，从那个模式减去 $d$ 后，剩余占据就是 $N-d$ 的任意均匀分割；同理，若 $j$ 个指定不同模式都至少占据 $d$，则总共先减去 $jd$。

**命题 35.1（指定模式的联合尾）。** 对 $0\le j\le g$ 及整数 $d\ge0$，
$$
 \Pr(K_1\ge d,\ldots,K_j\ge d)=A_N(jd),\qquad
 A_N(s)=
 \begin{cases}
 \dfrac{(N)_{\underline s}}{(N+g-1)_{\underline s}},&0\le s\le N,\\
 0,&s>N .
 \end{cases}
 \tag{35.1}
$$
$j=0$ 时按空事件取概率一。进一步，
$$
 A_N(s)\le q_N^s,\qquad
 A_N(s+t)\le A_N(s)A_N(t)\quad(s,t\ge0\text{ 为整数}).
 \tag{35.2}
$$

**证明。** 上述减去阈值的映射把联合尾事件的占据向量集合双射到 $N-jd$ 粒子的分割集合；若 $jd>N$ 事件为空。两个分割数的比值即 (35.1)。当 $s\le N$，乘积中第 $\ell$ 个因子为
$$
 r_\ell=\frac{N-\ell}{N+g-1-\ell},\qquad 0\le\ell<s.
$$
每项不超过首项 $r_0=q_N$，且随 $\ell$ 增大不增（$g\ge2$ 时严格减小）。故得到第一个界。若 $s+t\le N$，乘积的后 $t$ 项分别不超过从零起的前 $t$ 项，于是
$A_N(s+t)=A_N(s)\prod_{\ell=s}^{s+t-1}r_\ell\le A_N(s)A_N(t)$。若 $s+t>N$ 则左边为零，仍成立。证毕。

对于尺度 $0\le s=O(\log g)$，还可以计算相对误差。把各个因子除以 $q_N$，得到
$$
 \log\frac{A_N(s)}{q_N^s}
  =\sum_{\ell=0}^{s-1}
       [\log(1-\ell/N)-\log(1-\ell/(N+g-1))]
  =O(s^2/N),
 \tag{35.3}
$$
当 $N$ 够大时所有 $\ell/N$ 都小于 $1/2$，用 $|\log(1-x)|\le2x$ 求和即得。这意味着在固定有限个模式、每个阈值为对数量级时，联合尾概率相对于 $q_N^s$ 有消失的相对误差。它并没有声称在任意大的 $s$ 下也能用相同近似。

## 35.2　最大占据数的最优对数尺度

对整数 $d\ge1$，定义达到阈值的模式数
$$
 X_N(d)=\sum_{i=1}^g{\bf1}_{\{K_i\ge d\}}.
$$
由 (35.1)，$\mathbb E X_N(d)=g A_N(d)$。对任意不同的两个指标，其指示协方差为 $A_N(2d)-A_N(d)^2\le0$（(35.2)）。所以
$$
 \operatorname{Var}(X_N(d))\le \mathbb E X_N(d).
 \tag{35.4}
$$

**定理 35.2（最大占据数的对数尺度）。** 有
$$
 \frac{M_N}{\log g_N}\longrightarrow
       \frac1{\log(1/q)}\quad\text{依概率},\qquad
 \frac{\mathbb EM_N}{\log g_N}\longrightarrow
       \frac1{\log(1/q)} .
 \tag{35.5}
$$
特别地 $M_N/N\to0$ 依概率，且 $\mathbb EM_N/N\to0$。

**证明。** 记 $b_N=\log g/\log(1/q_N)$，因 $q_N\to q\in(0,1)$，有 $b_N\to\infty$ 且 $b_N/\log g\to1/\log(1/q)$。固定 $\epsilon\in(0,1)$，取 $d_+=\lceil(1+\epsilon)b_N\rceil$。由并集界及 (35.2)，
$$
 \Pr(M_N\ge d_+)\le g A_N(d_+)
                 \le g q_N^{d_+}\le g^{-\epsilon}\to0 .
$$
反之令 $d_-=\lfloor(1-\epsilon)b_N\rfloor$，此值最终为正，且 $d_-=O(\log g)$。由 (35.3)，
$\mathbb EX_N(d_-)=g q_N^{d_-}(1+o(1))\ge g^\epsilon(1+o(1))\to\infty$。
因为 $\{M_N<d_-\}=\{X_N(d_-)=0\}$，Chebyshev 不等式结合 (35.4) 给
$$
 \Pr(M_N<d_-)\le
       \frac{\operatorname{Var}(X_N(d_-))}
            {(\mathbb EX_N(d_-))^2}\le
       \frac1{\mathbb EX_N(d_-)}\longrightarrow0 .
$$
故 $M_N/b_N\to1$ 依概率，得到第一式。

为求均值，使用非负整数变量的尾和公式 $\mathbb EM_N=\sum_{d\ge1}\Pr(M_N\ge d)$。令 $d_0=\lceil b_N\rceil$，前 $d_0$ 项至多 $d_0$；其余项由并集界 $\Pr(M_N\ge d)\le gq_N^d$ 得
$$
 \mathbb EM_N\le d_0+\frac{gq_N^{d_0+1}}{1-q_N}
             \le d_0+\frac1{1-q_N}=b_N+O(1).
$$
下界则由 $M_N\ge0$ 及 $\Pr(M_N\ge d_-)\to1$，给 $\mathbb EM_N\ge d_-\,\Pr(M_N\ge d_-)=(1-\epsilon)b_N(1+o(1))$。除以 $b_N$ 并令 $\epsilon\downarrow0$ 得均值极限。由于 $g_N/N\to\gamma$，$\log g_N/N\to0$，最后两条宏观比值结论立即成立。证毕。

例如 $g_N=N$ 时 $q\to1/2$，最大占据数的领先尺度为 $\log_2 N$，而不是固定模式数下典型的 $N$ 量级。总和固定没有破坏这一对数尺度，但也没有被证明可以完全忽略其对更精细统计量的影响。

## 35.3　接近最大尺度的超限模式数具有 Poisson 极限

现在研究比 (35.5) 更细的整数阈值。令 $d_N$ 为正整数，满足
$$
 g_N q_N^{d_N}\longrightarrow\tau,\qquad 0<\tau<\infty .
 \tag{35.6}
$$
该条件已蕴含 $d_N=b_N+O(1)$，因而 $d_N=O(\log g_N)$。在这样的阈值处，预计只有有限个模式超过或者达到它。

**定理 35.3（超限计数的 Poisson 极限）。** 若 (35.6) 成立，则
$$
 X_N(d_N)\ \Longrightarrow\ \operatorname{Poisson}(\tau),\qquad
 \Pr(M_N<d_N)\longrightarrow e^{-\tau}.
 \tag{35.7}
$$

**证明。** 对整数 $j\ge0$，交换对称性和 (35.1) 给二项阶乘矩
$$
 \mathbb E\binom{X_N(d_N)}j
       =\binom gj A_N(jd_N),
 \tag{35.8}
$$
其中 $j>g$ 时定义右侧为零。每个固定的 $j$，因 $jd_N=O(\log g)$，由 (35.3) 与 (35.6)，
$$
 \binom gj A_N(jd_N)
  =\frac{(g)_{\underline j}}{j!}q_N^{jd_N}(1+o(1))
  \longrightarrow \frac{\tau^j}{j!}.
$$
又由 (35.2)，对所有 $j$ 一致有 $\binom gj A_N(jd_N)\le(g q_N^{d_N})^j/j!$。

对任意复数 $z$，因 $z^X=(1+(z-1))^X$，使用有限二项式展开取期望，
$$
 \mathbb Ez^{X_N(d_N)}
    =\sum_{j\ge0}(z-1)^j\binom gj A_N(jd_N).
$$
由 (35.6) 有充分大 $N$ 时 $g q_N^{d_N}\le C$，逐项模长被 $(C|z-1|)^j/j!$ 控制，这个级数在任意固定 $z$ 有限。由支配收敛得生成函数趋 $\exp(\tau(z-1))$。在 $z=e^{it}$ 上即为特征函数收敛，极限是 Poisson 的特征函数，因此由连续性定理得到分布收敛。取 $z=0$（约定 $0^0=1$），同一生成函数的收敛直接给 $\Pr(X_N(d_N)=0)\to e^{-\tau}$，与最大值事件等价。证毕。

Poisson 极限来自指定有限多个超限事件的相对误差趋零以及对全部阶数的统一控制；并不是将有限正则系统的全部模式替换为相互独立的几何变量后直接套结论。

## 35.4　整数格点造成最大值分布的子序列效应

定理35.3 的条件 (35.6) 在一般完整序列上未必能通过一个整数阈值满足。实际最大值位于整数格点，而中心量 $b_N=\log_{1/q_N}g$ 通常不是整数。对固定实数 $y$，令 $d_N=\lfloor b_N+y\rfloor+1$，它对应事件 $M_N\le\lfloor b_N+y\rfloor$。记小数部分 $\{t\}=t-\lfloor t\rfloor$，则
$$
 g q_N^{d_N}
   =q_N^{\,y+1-\{b_N+y\}}.
 \tag{35.9}
$$
沿任一使小数部分 $\{b_N+y\}\to\eta$ 的子序列（$\eta\in[0,1]$，允许极限为一），右端趋正值 $q^{y+1-\eta}$，故 (35.7) 给

**推论 35.4（格点极值的子序列概率）。**
$$
 \Pr(M_N-\!b_N\le y)\ \longrightarrow\
       \exp[-q^{\,y+1-\eta}]
 \quad\text{沿该子序列}.
 \tag{35.10}
$$

**证明。** 由于 $M_N$ 为整数，左侧事件恰为 $M_N<d_N$。将 (35.9) 的正有限极限代入 (35.6)，由定理35.3 即得。证毕。

因此最大值虽有确定的对数首阶，却可能在其常数量级的细波动上依赖中心位置的小数部分。例如 $g_N=N$ 时，$q_N=N/(2N-1)$，$b_N-\log_2 N\to0$。沿 $N=2^k$，$q_N>1/2$ 使 $b_N$ 略大于 $k$，所以 $\{b_N\}\to0$；沿 $N=3\cdot 2^{k-1}$，其小数部分趋 $\log_2(3/2)$，得到 $y=0$ 时 (35.10) 的两种不同值。前者极限为 $e^{-1/2}$，后者为 $e^{-3/4}$。这说明在细尺度上不能无条件宣称存在一个连续的标准 Gumbel 极限。

## 习题

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 对 $N=5,g=3$ 的均匀玻色分割，求 $\Pr(K_1\ge2)$ 以及 $\Pr(K_1\ge2,K_2\ge2)$。核对联合概率不超过单项概率的平方。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 当 $g_N/N\to3$ 时，求 $M_N/\log g_N$ 的概率极限和均值首阶；进一步判断最大模式的占据比例 $M_N/N$ 是否趋零。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 证明 (35.8) 的准确式；当阈值满足 $g_Nq_N^{d_N}\to2$ 时，求极限中没有超限模式和恰有两个超限模式的概率。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 对 $d_N=\lfloor(1-\epsilon)b_N\rfloor$、固定 $\epsilon\in(0,1)$，证明超限模式数的方差不超过其均值，进而给出 $\Pr(M_N<d_N)$ 的趋零界。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 取 $g_N=N$，沿 $N=2^k$ 与 $N=3\cdot2^{k-1}$ 两个序列，求 $b_N-\log_2N$ 的极限并验证 (35.10) 在 $y=0$ 的两种不同概率值。

</div>
