# 第二十章　反复稀释再补点，怎样从加一个点的影响读出方差

点图的波动有时只来自点数，有时来自某几个位置恰好凑在一起。要判断一个统计量对这种随机性有多敏感，可以试着在原图上添一个点，看读数改变多少。困难在于：这个改变仍带着原图的随机背景，而且不同位置未必同样重要。本章构造一个不会改变泊松分布的更新过程：每次独立删去一些老点，再补进同样强度的新点。刚开始时几乎没有变化，更新很久后则几乎与原图无关；沿着中间的过程计算方差如何流失，就能把添点影响合成一个方差上界。

## 20.1　泊松点图怎样逐步忘掉原图

设 $E$ 是一个 Borel 空间，$\mu(E)=\lambda<\infty$，$\eta$ 是强度为 $\mu$ 的泊松计数测度；如 $\mu$ 有原子，同一位置的多个点按重数分别记账。对有限点图 $\zeta$，写 $\operatorname{Thin}_p(\zeta)$ 为把每个点以概率 $p$ 独立保留。令 $p=e^{-t}$、$\xi_t$ 为独立于稀释的强度 $(1-p)\mu$ 的泊松过程，定义
$$
P_t F(\zeta)=\mathbb E F\bigl(\operatorname{Thin}_{e^{-t}}(\zeta)+\xi_t\bigr),\qquad
D_xF(\zeta)=F(\zeta+\delta_x)-F(\zeta).
\tag{20.1}
$$
$\xi_t$ 只描述一次更新的新增分量，不要求为所有 $t$ 事先指定同一份样本。

**命题 20.1（半群、可逆与添点交换）。** $(P_t)_{t\ge0}$ 保持泊松律，满足 $P_sP_t=P_{s+t}$、$P_0=I$，对泊松律是可逆的，作为 $L^2$ 算子自伴且收缩。对有界 $F$ 有
$$
D_xP_tF(\zeta)=e^{-t}P_tD_xF(\zeta).
\tag{20.2}
$$

**证明。** 核心是[独立稀释和叠加](05_poisson_superposition_marking.md)。若先按 $p$ 再按 $q$ 稀释，老点最终保留率为 $pq$；第一次补的点在第二次留下强度 $q(1-p)\mu$，与新补的 $(1-q)\mu$ 叠加为 $(1-pq)\mu$，故有半群性质。若初始为泊松过程，稀释的强度是 $p\mu$，补上后恢复 $\mu$。更具体地，令 $U,V,W$ 独立，强度依次是 $p\mu,(1-p)\mu,(1-p)\mu$，则初图与更新后点图的联合律为 $(U+V,U+W)$。交换 $V,W$ 不改变联合律，因此对称，即自伴可逆；对条件平均用 Jensen 与平稳性得到 $L^2$ 收缩。

为证 (20.2)，把 $\zeta$ 和 $\zeta+\delta_x$ 共用原有点的保留选择和所有新增点。只有额外那一点被保留时，更新后的输出才多一个 $\delta_x$；这个事件独立于原有的输出图，概率是 $e^{-t}$。两次期望相减就得到公式。

## 20.2　方差是沿更新过程积掉的能量

对于有界 $F$，用短时间内单次添点、删点列出生成元（即 $(P_hF-F)/h$ 在 $h\downarrow0$ 的极限）：
$$
LF(\zeta)=\int D_xF(\zeta)\,\mu(dx)
+\int\bigl[F(\zeta-\delta_x)-F(\zeta)\bigr]\,\zeta(dx).
\tag{20.3}
$$
给定有限图 $\zeta$，每个点在短时间 $h$ 被删的概率为 $1-e^{-h}=h+O(h^2)$，新点数的均值是 $(1-e^{-h})\lambda$；两次或以上变化的概率为 $O(h^2)$，其中常数可依赖 $\lambda+\zeta(E)$。故 (20.3) 逐点成立。差商的绝对值始终可由 $2\|F\|_\infty(\lambda+\zeta(E))$ 控制（用发生至少一次变化的概率的并界），从而对泊松图也有 $L^2$ 收敛。

**引理 20.2（生成元的对称能量式）。** 对有界实函数 $F,G$，
$$
-\mathbb E[G(\eta)LF(\eta)]
=\mathbb E\int D_xG(\eta)D_xF(\eta)\,\mu(dx).
\tag{20.4}
$$

**证明。** 将 (20.3) 的删点项用[第七章 Mecke 公式](07_mecke_identity_and_palm_laws.md)换成对 $\mu$ 积分。积分中，$[F(\eta-\delta_x)-F(\eta)]G(\eta)$ 被换为 $-D_xF(\eta)G(\eta+\delta_x)$。加回添点项 $D_xF(\eta)G(\eta)$，合起来恰等于负的右端积分。有限强度、有界函数保证这里的期望可积。

**定理 20.3（泊松方差与添点能量）。** 对有界实 $F$ 有
$$
\operatorname{Var}F(\eta)
=2\int_0^\infty e^{-2t}\,\mathbb E\int |P_tD_xF(\eta)|^2\,\mu(dx)\,dt
\le \mathbb E\int |D_xF(\eta)|^2\,\mu(dx).
\tag{20.5}
$$
右侧不等式也适用于任意 $F(\eta)\in L^2$，允许右端为无穷。

**证明。** 由短时间展开，$P_t$ 在有界函数上关于 $L^2$ 强连续；有界函数稠密，再用收缩即可扩展到全 $L^2$。用半群性质将 $t$ 时刻的右差商写成 $P_t(P_hF-F)/h$，由 (20.3) 得 $\frac{d}{dt}P_tF=P_t LF=LP_tF$；左差商在 $t>0$ 时同理用 $P_{t-h}$ 和强连续性。由 (20.4) 与 (20.2)，
$$
\frac{d}{dt}\mathbb E[(P_tF(\eta))^2]
=-2\mathbb E\int |D_xP_tF(\eta)|^2\,\mu(dx)
=-2 e^{-2t}\mathbb E\int |P_tD_xF(\eta)|^2\,\mu(dx).
$$
这个导数连续，故可在有限时间上积分。当 $t\to\infty$ 时，给定初图 $\zeta$，原有点有任何残留的概率至多 $e^{-t}\zeta(E)$；可将新增点与独立的完整泊松背景耦合，仅差一个总强度 $e^{-t}\lambda$ 的独立成分。因此对有界 $F$，$P_tF(\eta)\to\mathbb E F(\eta)$ 在 $L^2$ 中成立。这给等式；对内层用平稳性与 $L^2$ 收缩，再用 $2\int_0^\infty e^{-2t}\,dt=1$，得到不等式。

若 $F$ 只在 $L^2$，可选择一个处处有限的版本。更换在泊松律下的零集不影响添点算子，因为 Mecke 给 $\mathbb E\int\mathbf1_{\{\eta+\delta_x\in B\}}\mu(dx)=\mathbb E[\eta(E)\mathbf1_{\{\eta\in B\}}]=0$（对任意泊松零集 $B$）。将 $F$ 截到 $[-m,m]$，此截断为 $1$-Lipschitz，添点能量不超过原来的能量。左端的方差由 $L^2$ 收敛取极限，便得到一般情形。

**例 20.4（何时恰好取等）。** 若 $F(\eta)=\int g\,d\eta$ 且 $g\in L^2(\mu)$，则 $D_xF=g(x)$ 与点图无关。[第三章](03_campbell_integral_variance.md)已给方差 $\int g^2\,d\mu$，所以 (20.5) 的常数一不能再降。反过来，空图指标 $F(\eta)=\mathbf1_{\{\eta(E)=0\}}$ 的方差是 $e^{-\lambda}(1-e^{-\lambda})$，而其添点能量是 $\lambda e^{-\lambda}$（只有空图上添点才有影响），当 $\lambda>0$ 时严格大于方差。下一章将把这一差额拆到不同的正交阶数中。

关于相同稀释更新在一般泊松空间上的 Mehler 表示，参见 [Last、Peccati 与 Schulte](https://arxiv.org/abs/1401.7568)。[下一章](21_poisson_chaos_and_add_one_energy.md)仍保留有限强度，以便直接展开生成函数。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 在命题 20.1 中的平稳更新下，设 $A,B\subset E$ 可测。由共同部分 $U$ 求更新前的点数 $\eta(A)$ 与更新后的点数 $\eta_t(B)$ 的协方差。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 写 $N=\zeta(E)$、$F(\zeta)=u^N$，其中 $0<u<1$。求 $P_tF(\zeta)$ 和 $LF(\zeta)$，并用在 $t=0$ 对公式求导的方式核对生成元。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 设 $F(\eta)=(-1)^{\eta(E)}$，求 (20.5) 的两端，确认 $F$ 不是一阶线性统计量取等的例子。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 对空图指标求 $P_tF(\zeta)$，再从它对点图的显式形式验证 (20.2)。为什么时刻 $t$ 越大，新添一点对更新结果越不显眼？

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 设 $\mu$ 只在一个位置 $a$ 有质量 $\lambda>0$，点图用重数 $N$ 表示。写出 $LF(n)$。用 $F(n)=n$ 与 $F(n)=n(n-1)$ 计算其代数值（也可直接求时刻零的导数），指出删点率为什么不是常数一。

</div>
