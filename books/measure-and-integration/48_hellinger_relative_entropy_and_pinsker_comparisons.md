# 第四十八章　Hellinger 距离、相对熵与 Pinsker 不等式

全变差把所有事件能看出的最大概率差压成一个数，但估计它时，求出那个最敏感的事件并不总是容易。平方根密度提供了另一种几何量，两份密度的内积可以拆开计算；相对熵则对“一个分布在那里有质量，而另一个分布几乎没有”的情形十分敏感。本章先比较这三种量，再考察独立重复为什么会使原本接近的分布变得易于区分。两种比较方向并不对称，最后用一个两点空间里的例子找出不能倒过来推的那条箭头。

## 48.1 定义与平方根密度

设 $P,Q$ 是同一可测空间上的概率测度，$\lambda=P+Q$，其密度分别为 $p,q$。定义 Hellinger 距离 $H$ 与亲和度 $\rho$：

$$
H(P,Q)^2=\frac12\int(\sqrt p-\sqrt q)^2\,d\lambda
        =1-\rho(P,Q),\qquad
\rho(P,Q)=\int\sqrt{pq}\,d\lambda .
$$

Cauchy–Schwarz 给出 $0\le\rho\le1$。三角不等式可用 $P+Q+S$ 同时控制三份概率测度，把 $H$ 写成归一化的 $L^2$ 距离再直接应用。[第四十章](40_dyadic_uniform_integrability_and_partition_entropy.md)已从分割出发研究相对熵。这里沿用自然对数和扩展值：

$$
D(P\|Q)=
\begin{cases}
\displaystyle\int p\log(p/q)\,d\lambda,&P\ll Q,\\
+\infty,&P\not\ll Q .
\end{cases}
$$

零密度 $p=0$ 处贡献定为零。可在积分中写 $t=p/q$，用 $t\log t\ge-1/e$ 说明负部积分有限，因而不会出现正负两部同时无穷的歧义。两个定义都与共同控制测度无关：换用使 $\lambda\ll\eta$ 的控制测度 $\eta$，设 $r=d\lambda/d\eta$，则新密度分别为 $rp$、$rq$。两种被积表达式都恰好提取因子 $r$，零质量处按零处理。

## 48.2 和全变差比较

逐点有 $(\sqrt p-\sqrt q)^2\le|p-q|$。另一方面，将 $|p-q|$ 分解为 $|\sqrt p-\sqrt q|(\sqrt p+\sqrt q)$，再用 Cauchy–Schwarz。两因子的平方积分分别为 $2(1-\rho)$ 和 $2(1+\rho)$，从而

$$
H^2\le d_{\rm TV}(P,Q)\le\sqrt{1-\rho^2}
     = H\sqrt{2-H^2}.
$$

还可以从相对熵直接控制 Hellinger 距离。只需讨论 $D<\infty$。在 $P$ 下令 $Z=\sqrt{q/p}$（只在 $p>0$ 的集合上定义），则 $\mathbb E_P Z=\rho$。对 $\log$ 用 Jensen 不等式，再用 $-\log r\ge 1-r$，得到

$$
D(P\|Q)=-2\mathbb E_P\log Z\ge-2\log\rho\ge2H^2.
$$

在 $D=\infty$ 时这些不等式仍按扩展值理解，特别地 $\rho=0$ 时二者互相奇异。

## 48.3 Pinsker 不等式与常数二

取 $A=\{p\ge q\}$，设 $a=P(A)$、$b=Q(A)$，于是 $a-b=d_{\rm TV}(P,Q)$。若 $D<\infty$ 且 $0<b<1$，对 $A$ 和补集内的 $dP/dQ$ 分别在归一化的 $Q$ 测度下用 $t\log t$ 的凸性，得到

$$
D(P\|Q)\ge g_b(a),\qquad
g_b(a)=a\log(a/b)+(1-a)\log((1-a)/(1-b)).
$$

在 $0<a<1$ 上，$g_b(b)=g_b'(b)=0$，且 $g_b''(a)=1/[a(1-a)]\ge4$。从 $b$ 积分两次，并对端点用连续性，便有 $g_b(a)\ge2(a-b)^2$。若 $b=0$ 或 $b=1$，有限相对熵迫使 $a=b$；若 $D$ 无穷则无需估计。合起来就是

$$
D(P\|Q)\ge 2d_{\rm TV}(P,Q)^2.
$$

选取两点分布并在成功率 $1/2$ 附近小幅平移，可以看到常数二不能增大。它是局部二次比较的常数，而不是说相对熵对所有例子都接近全变差平方。

## 48.4 独立重复如何积累差异

对 $n$ 次独立重复，用 $\lambda^{\otimes n}$ 作控制测度。乘积密度的平方根可以逐坐标拆开，Tonelli 定理给出 $\rho(P^{\otimes n},Q^{\otimes n})=\rho(P,Q)^n$。有限相对熵时，对数把乘积变成和，且每一项在 $P^{\otimes n}$ 下的积分都是 $D(P\|Q)$；因此乘积相对熵为 $nD(P\|Q)$。对实线 Borel 概率测度，取 $n$ 份独立的最大耦合，至少一个坐标出错才使整向量不同，从而

$$
1-\rho(P,Q)^n\le d_{\rm TV}(P^{\otimes n},Q^{\otimes n})
        \le1-(1-d_{\rm TV}(P,Q))^n.
$$

当 $P\ne Q$ 时，$\rho<1$，所以下界趋于一。初始全变差即使很小，也不能用同一个初始界去控制任意长的独立样本。

## 48.5 习题

<div data-mb-exercise="ch48-ex01">

**1. 常数为何最优。** 取 $P=\mathrm{Bernoulli}(1/2+h)$、$Q=\mathrm{Bernoulli}(1/2)$，在 $h=0$ 附近展开相对熵，并与 $d_{\rm TV}^2$ 比较。

</div>

<div data-mb-exercise="ch48-ex02">

**2. 一点质量无法匹配。** 对 $P=\delta_0$、$Q=(\delta_0+\delta_1)/2$，求全变差、$H^2$ 和 $D(P\|Q)$，并检查亲和度给出的相对熵下界是否达等。

</div>

<div data-mb-exercise="ch48-ex03">

**3. 独立重复的两端界。** 令 $P,Q$ 为不同的实线 Borel 概率测度，写出 $n$ 次独立重复的全变差下界与上界。说明下界在哪些步骤得到，上界在哪一步用了独立，并求极限。

</div>

<div data-mb-exercise="ch48-ex04">

**4. 有限分组会丢去哪一部分信息。** 设相对熵有限，将状态空间分成有限多个可测格子，比较原来的相对熵与只观察格子编号得到的相对熵，并写出达等条件。

</div>

<div data-mb-exercise="ch48-ex05">

**5. 反过来不能估计相对熵。** 对 $n\ge2$，令 $P_n(\{1\})=1/n$、$Q_n(\{1\})=e^{-n}$，其余质量放在零点。证明全变差和 Hellinger 距离都趋零，求 $D(P_n\|Q_n)$ 的极限。

</div>

[本章习题解答](SOLUTIONS.md#第四十八章)
