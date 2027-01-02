# 第四十八章　Hellinger 距离、相对熵与 Pinsker 不等式

本章研究 Hellinger 距离、亲和度和相对熵，并建立它们与全变差距离之间的比较不等式。平方根密度的内积表示适于处理乘积测度，相对熵则反映似然比的积分。首先证明比较不等式及 Pinsker 不等式的锐性，再分析独立重复的效应，最后说明全变差趋于零并不保证相对熵趋于零。

## 48.1 定义与平方根密度

设 $P,Q$ 是同一可测空间上的概率测度，$\lambda=P+Q$，其密度分别为 $p,q$。定义 Hellinger 距离 $H$ 与亲和度 $\rho$：

$$
H(P,Q)^2=\frac12\int(\sqrt p-\sqrt q)^2\,d\lambda
        =1-\rho(P,Q),\qquad
\rho(P,Q)=\int\sqrt{pq}\,d\lambda .
$$

Cauchy–Schwarz 给出 $0\le\rho\le1$，并且 $H(P,Q)=0$ 等价于平方根密度几乎处处相等，即 $P=Q$。对称性直接来自定义；三角不等式可用 $P+Q+S$ 同时控制三个概率测度（控制测度独立性见下），将 $H$ 表示为归一化的 $L^2$ 距离，再应用三角不等式。[第四十章](40_dyadic_uniform_integrability_and_partition_entropy.md)已讨论有限分割的相对熵。这里沿用自然对数和扩展值：

$$
D(P\|Q)=
\begin{cases}
\displaystyle\int p\log(p/q)\,d\lambda,&P\ll Q,\\
+\infty,&P\not\ll Q .
\end{cases}
$$

在 $p=0$ 处，被积项定义为零。当 $P\ll Q$ 时，可在 $Q$ 几乎处处写 $t=p/q=dP/dQ$，并在 $t=0$ 处令 $t\log t=0$。由 $D(P\|Q)=\int t\log t\,dQ$ 及 $t\log t\ge-1/e$，负部积分不超过 $1/e$，因而避免正负部积分同时无穷的不定形式。两个量均不依赖 $\sigma$ 有限的共同控制测度的选取：换用使 $\lambda\ll\eta$ 的 $\sigma$ 有限测度 $\eta$，设 $r=d\lambda/d\eta$，由 Radon–Nikodym 积分关系，新密度分别为 $rp$、$rq$（在 $\{r=0\}$ 上均取零）。两种被积表达式均提取公因子 $r$，零质量处的被积项定义为零。

## 48.2 Hellinger 距离、全变差及相对熵的不等式

逐点有 $(\sqrt p-\sqrt q)^2\le|p-q|$。将 $|p-q|$ 分解为 $|\sqrt p-\sqrt q|(\sqrt p+\sqrt q)$，再应用 Cauchy–Schwarz 不等式。两因子的平方积分分别为 $2(1-\rho)$ 和 $2(1+\rho)$，从而

$$
H^2\le d_{\rm TV}(P,Q)\le\sqrt{1-\rho^2}
     = H\sqrt{2-H^2}.
$$

相对熵还给出 Hellinger 距离的上界。只需讨论 $D<\infty$。在 $P$ 下令 $Z=\sqrt{q/p}$（只在 $p>0$ 的集合上定义），则 $\mathbb E_P Z=\rho$。由 $D<\infty$ 可知 $p>0$ 时 $q>0$ 在 $P$ 几乎处处成立，且 $\log Z$ 绝对可积。因此 $\rho>0$，对 $\log$ 应用 Jensen 不等式，再用 $-\log r\ge 1-r$（$r>0$），得到

$$
D(P\|Q)=-2\mathbb E_P\log Z\ge-2\log\rho\ge2H^2.
$$

在 $D=\infty$ 时这些不等式仍按扩展值理解，特别地，$\rho=0$ 当且仅当 $pq=0$ 在 $\lambda$ 几乎处处成立，即两测度相互奇异。

## 48.3 Pinsker 不等式及其最优常数

取 $A=\{p\ge q\}$，设 $a=P(A)$、$b=Q(A)$，于是 $a-b=d_{\rm TV}(P,Q)$。若 $D<\infty$ 且 $0<b<1$，在 $A$ 及补集上分别对 $dP/dQ$ 应用归一化 $Q$ 测度下的 $t\log t$ 凸性，得到

$$
D(P\|Q)\ge g_b(a),\qquad
g_b(a)=a\log(a/b)+(1-a)\log((1-a)/(1-b)).
$$

在 $0<a<1$ 上，$g_b(b)=g_b'(b)=0$，且 $g_b''(a)=1/[a(1-a)]\ge4$。从 $b$ 积分两次，再由连续性处理端点，便有 $g_b(a)\ge2(a-b)^2$。若 $b=0$ 或 $b=1$，有限相对熵意味着 $a=b$；若 $D$ 无穷则无需估计。综上得 Pinsker 不等式

$$
D(P\|Q)\ge 2d_{\rm TV}(P,Q)^2.
$$

取两点分布的成功率分别为 $a=1/2+h$ 与 $b=1/2$，其中 $0<|h|<1/2$。此时全变差等于 $|h|$，相对熵恰为 $g_{1/2}(1/2+h)$。该函数在 $h=0$ 的函数值和一阶导数均为零、二阶导数为 4，Taylor 公式给出 $D=2h^2+o(h^2)$，故比值 $D/d_{\rm TV}^2$ 趋于 2，因此 Pinsker 不等式中的常数不能增大。但相对熵未必与全变差的平方具有双向的统一比较界。

## 48.4 乘积测度的亲和度、相对熵与全变差

对 $n$ 次独立重复，用 $\lambda^{\otimes n}$ 作控制测度。乘积密度的平方根分解为各坐标平方根密度的乘积，Tonelli 定理给出 $\rho(P^{\otimes n},Q^{\otimes n})=\rho(P,Q)^n$。有限相对熵时，乘积密度比的对数为各坐标对数密度比之和，且每一项在 $P^{\otimes n}$ 下的积分都是 $D(P\|Q)$；因此乘积相对熵为 $nD(P\|Q)$。进一步设两测度为实线上的 Borel 概率测度，取 $n$ 份独立的最大耦合，两个耦合向量不相等当且仅当至少一个坐标不相等，从而

$$
1-\rho(P,Q)^n\le d_{\rm TV}(P^{\otimes n},Q^{\otimes n})
        \le1-(1-d_{\rm TV}(P,Q))^n.
$$

当 $P\ne Q$ 时，$\rho<1$，故下界趋于 1，从而乘积测度的全变差趋于 1，即使初始的全变差距离很小。

## 48.5 习题

<div data-mb-exercise="ch48-ex01">

**1. Pinsker 不等式常数的锐性。** 取 $P=\mathrm{Bernoulli}(1/2+h)$、$Q=\mathrm{Bernoulli}(1/2)$，在 $h=0$ 附近展开相对熵，并与 $d_{\rm TV}^2$ 比较。

</div>

<div data-mb-exercise="ch48-ex02">

**2. 离散测度的 Hellinger 距离与相对熵。** 对 $P=\delta_0$、$Q=(\delta_0+\delta_1)/2$，求全变差、$H^2$ 和 $D(P\|Q)$，并检查亲和度给出的相对熵下界是否达等。

</div>

<div data-mb-exercise="ch48-ex03">

**3. 乘积测度全变差的上下界。** 令 $P,Q$ 为不同的实线 Borel 概率测度，写出 $n$ 次独立重复的全变差下界与上界。分别证明两界，并指出上界证明中独立性的作用；求其极限。

</div>

<div data-mb-exercise="ch48-ex04">

**4. 有限分割下相对熵的数据处理不等式。** 设相对熵有限，将状态空间分成有限个可测分割单元，比较原来的相对熵与由分割单元编号诱导的离散相对熵，并写出等号成立的充要条件。

</div>

<div data-mb-exercise="ch48-ex05">

**5. 全变差趋于零不蕴含相对熵趋于零。** 对 $n\ge2$，令 $P_n(\{1\})=1/n$、$Q_n(\{1\})=e^{-n}$，其余质量放在零点。证明全变差和 Hellinger 距离都趋零，求 $D(P_n\|Q_n)$ 的极限。

</div>

[本章习题解答](SOLUTIONS.md#第四十八章)
