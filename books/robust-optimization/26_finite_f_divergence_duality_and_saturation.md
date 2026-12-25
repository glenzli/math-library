# 第二十六章　改变概率的代价不必是相对熵或平方距离，怎样统一求最坏期望

第十二章的相对熵预算产生指数倾斜，第十五章的平方偏差预算产生带截断的线性倾斜。这两种公式形式不同，但都有共同的凸优化结构：先给每个情景的概率与参考概率之比计一笔凸代价，再在总预算内提高期望读数。本章考察一类一般的严格凸散度，在有限概率空间中证明精确的饱和预算、两个标量乘子给出的对偶形式，以及最坏分布何时出现零概率分量。

## 26.1　从概率向量变成相对权重

设情景索引为 $i=1,\ldots,n$，参考概率 $p_i>0$ 且 $\sum_i p_i=1$。给固定实数读数 $l_i$。分布 $r$ 以 $r_i=p_i z_i$ 表示，其中相对权重 $z_i\ge0$ 且 $\sum_i p_i z_i=1$。取函数 $\varphi:[0,\infty)\to\mathbb R$，满足：

- $\varphi$ 连续有限、严格凸，在 $(0,\infty)$ 可微；
- $\varphi(1)=0,\ \varphi'(1)=0$；
- $\varphi(s)/s\to+\infty$ 当 $s\to\infty$。

这些假设覆盖 $\varphi(s)=s\log s-s+1$（在零点连续延拓）以及 $\varphi(s)=(s-1)^2/2$ 等情形。它们不覆盖在零点发散的所有散度，故本章的饱和结论只用于所述类别。定义
$$
 D_\varphi(r\|p)=\sum_i p_i\varphi(z_i),\qquad
 W(\epsilon)=
 \max_{\substack{z_i\ge0,\ \sum_i p_i z_i=1\\
                       \sum_i p_i\varphi(z_i)\le\epsilon}}
                       \sum_i p_i l_i z_i,\qquad\epsilon\ge0 .
 \tag{26.1}
$$
由 $\varphi$ 的凸性及归一化，$\varphi(s)\ge0$，且严格凸性保证在 $s=1$ 外严格正。可行集非空（$z=1$）、闭且有界（每个 $z_i\le1/p_i$），所以最大值取得；对于 $\epsilon=0$，唯一可行权为 $z_i=1$。以下重点考虑读数并非全相同的情形。

## 26.2　把全部概率挪到最大读数上的最小预算

令 $l_{\max}=\max_i l_i$，$J=\{i:l_i=l_{\max}\}$，$P_J=\sum_{i\in J}p_i\in(0,1)$。

**定理 26.1（饱和预算）。** 恰有
$$
 W(\epsilon)=l_{\max}
 \quad\Longleftrightarrow\quad
 \epsilon\ge\epsilon_{\rm sat}:=
    P_J\varphi(1/P_J)+(1-P_J)\varphi(0).
 \tag{26.2}
$$
在 $\epsilon=\epsilon_{\rm sat}$ 时，唯一达到最大值的权为
$z_i=1/P_J$ 若 $i\in J$，其它为零；更大的预算允许其它在 $J$ 上支撑的分布时，仍不可超过 $l_{\max}$。

**证明。** 任意概率权下的期望不超过 $l_{\max}$，且取得等号等价于所有正权都位于 $J$。在这种情况下，$J$ 外散度贡献固定为 $(1-P_J)\varphi(0)$；在 $J$ 上，归一条件给 $\sum_{i\in J}p_i z_i=1$。以 $p_i/P_J$ 为概率权使用 Jensen 不等式，
$$
 \sum_{i\in J}p_i\varphi(z_i)
       \ge P_J\varphi\left(\frac{\sum_{i\in J}p_i z_i}{P_J}\right)
       =P_J\varphi(1/P_J).
$$
严格凸性给等号当且仅当这些 $z_i$ 相等（单元素集合自动满足）。因此达到最大读数所需的最小预算恰为 (26.2)，且给出的向量达到它。在这个预算下任何期望等号者也必须最小化上述散度，故唯一。$\square$

由于读数不全相同，$P_J<1$，此饱和预算严格正。饱和点的位置只依赖最大读数集合的参考总质量及散度函数，不依赖较小读数之间的具体差值。预算尚未饱和时，所有读数之间的关系则会影响最坏分布。

## 26.3　非饱和时的正乘子和唯一最优权

记截断在非负半轴上的凸共轭为
$$
 \varphi^*(s)=\sup_{z\ge0}\{sz-\varphi(z)\},
$$
由于超线性及连续性，最大值总能在有限 $z$ 处取得。令 $d_0=\lim_{z\downarrow0}\varphi'(z)\in[-\infty,0)$。严格凸性与可微性保证导数连续且严格递增，超线性使它趋于 $+\infty$；因此定义
$$
 \psi(s)=
 \begin{cases}
 0,&s\le d_0,\quad d_0>-\infty,\\
 (\varphi')^{-1}(s),&s>d_0 .
 \end{cases}
 \tag{26.3}
$$
若 $d_0=-\infty$，后一分支覆盖所有有限 $s$。$\psi$ 连续、非减，在正值部分严格递增，且 $\psi(s)\to0$ 当 $s\to-\infty$，$\psi(s)\to\infty$ 当 $s\to+\infty$。它正是 $\varphi^*(s)$ 中的唯一最大权重。

**定理 26.2（非饱和对偶与倾斜）。** 若 $0<\epsilon<\epsilon_{\rm sat}$，(26.1) 有唯一最优权 $z^*$，且存在 $\lambda>0$ 与 $\eta\in\mathbb R$ 使
$$
 z_i^*=\psi((l_i-\eta)/\lambda),\qquad
        \sum_i p_i z_i^*=1,\qquad
        \sum_i p_i\varphi(z_i^*)=\epsilon .
 \tag{26.4}
$$
其最大期望有如下精确最小化表达式：
$$
 W(\epsilon)=\min_{\lambda>0,\ \eta\in\mathbb R}
 \left[\eta+\lambda\epsilon+
                 \lambda\sum_i p_i\varphi^*((l_i-\eta)/\lambda)\right].
 \tag{26.5}
$$
对每个固定 $\lambda>0$，在 (26.4) 中满足归一条件的 $\eta$ 唯一。

**证明。** 首先 $W$ 作为预算的函数非减且凹：将两个预算的最优权凸组合，归一性保持，凸散度不超过预算的相应凸组合，期望线性，故凹性成立。作为在开区间 $(0,\infty)$ 上的有限凹函数，它在每个内部点 $\epsilon$ 有一个支持斜率 $\lambda$，满足
$$
 W(s)\le W(\epsilon)+\lambda(s-\epsilon)\quad(s\ge0).
 \tag{26.6}
$$
这里可由凹函数的左右割线单调性取得支持斜率；非负预算边界 $s=0$ 的不等式也包含在割线比较中。因为 $\epsilon<\epsilon_{\rm sat}$，由定理26.1有 $W(\epsilon)<l_{\max}=W(\epsilon_{\rm sat})$，所以 (26.6) 迫使 $\lambda>0$。

任意概率权 $z$ 可将自己的散度值当作预算，于是
$$
 \sum_i p_i l_i z_i-\lambda\sum_i p_i\varphi(z_i)
                    \le W(\epsilon)-\lambda\epsilon.
$$
在 (26.1) 的最优权上，第一项为 $W(\epsilon)$ 且散度不大于 $\epsilon$，故上界只能在散度恰为 $\epsilon$ 时满足。该最优权因而也最大化左侧，即带归一约束的严格凹可分目标。由于 $\lambda>0$ 且 $\varphi$ 严格凸，该目标严格凹，故最优权唯一。

对固定 $\lambda$，选择 $\eta$ 使 $\sum_i p_i\psi((l_i-\eta)/\lambda)=1$。此左侧连续非增，当 $\eta\to-\infty$ 趋无穷、$\eta\to+\infty$ 趋零，故存在解。只要和为正，至少一个分量位于严格递增的正权分支；若再把 $\eta$ 提高，至少这个分量严格减小（或被截为零），其它不增，因此和严格减小。这给唯一性。此归一权逐项最大化 $(l_i-\eta)z-\lambda\varphi(z)$（$z\ge0$），又满足总和一，故也最大化前面的严格凹有约束目标，恰为唯一 $z^*$，证明 (26.4)。

最后，任意 $\lambda>0,\eta\in\mathbb R$ 对可行权 $z$ 由共轭定义给
$$
 \sum_i p_i l_i z_i
 \le\eta+\lambda\epsilon+
           \lambda\sum_i p_i\varphi^*((l_i-\eta)/\lambda).
$$
用刚刚构造的参数与权，逐项共轭等号和预算等号同时成立，因此达到该上界，也就证明 (26.5)。$\square$

对 $s\le d_0$ 的有限端点情形，$\psi(s)=0$ 来自凹函数 $sz-\varphi(z)$ 在 $z=0$ 的最大值判据；如果 $\varphi'(0+)=-\infty$（如相对熵），有限正 $\lambda$ 下所有最优权必严格正。于是不同散度是否会在非饱和预算中出现零概率，恰由零端斜率决定。定理不要求最优乘子 $\lambda$ 唯一；得到唯一权已足以决定最坏期望。

## 26.4　两个已知模型的恢复

对 $\varphi(z)=z\log z-z+1$，$\varphi'(z)=\log z$，所以 $\psi(s)=e^s$，(26.4) 的归一常数给指数倾斜
$$
 z_i=\frac{e^{l_i/\lambda}}{\sum_j p_j e^{l_j/\lambda}},
 \qquad \epsilon_{\rm sat}=\log(1/P_J).
$$
对 $\varphi(z)=(z-1)^2/2$，则 $d_0=-1$，$\psi(s)=(1+s)_+$，所以
$$
 z_i=(1+(l_i-\eta)/\lambda)_+,\qquad
 \epsilon_{\rm sat}=(1-P_J)/(2P_J).
$$
后一模型在低读数的权重变成零时必须使用截断，不能继续沿全空间的线性解。具体预算很小、全部权仍为正时，两个模型又都能用在参考分布附近的局部展开比较；这将在下一章展开。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　饱和预算的两种散度。** 若最大读数集合的参考质量为 $P_J=1/4$，分别计算相对熵与半平方散度的饱和预算。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　等规模折扣的平方散度。** 取两情景 $p=(1/2,1/2)$、读数 $(0,2)$，使用半平方散度。直接用一个标量 $z_2$ 求 $W(\epsilon)$ 和最优权，包含饱和区间。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　共轭函数的截断。** 求 $\varphi(z)=(z-1)^2/2$、$z\ge0$ 的凸共轭 $\varphi^*(s)$（分段写出），并验证 (26.3) 的权重是相应最大化点。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　归一化乘子不能任意取。** 对半平方散度，$p=(1/3,2/3)$、读数 $(0,3)$、取固定 $\lambda=3$。求满足归一条件的 $\eta$ 与权向量，并验证两项均未被截断。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　为何非饱和最优一定耗尽预算。** 使用 (26.6) 和 $\epsilon<\epsilon_{\rm sat}$，重新证明支持斜率严格正、全部预算必用完，而无须先求出任何乘子数值。

</div>

[查看本章题解](SOLUTIONS.md#第二十六章)
