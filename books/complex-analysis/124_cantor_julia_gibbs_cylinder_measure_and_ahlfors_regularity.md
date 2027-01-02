# 第一百二十四章 Cantor Julia 集的 Gibbs 测度与 Ahlfors 正则性

第123章通过圆柱长度压力的零点确定了实逃逸二次 Julia 集的 Hausdorff 维数，其证明只使用单侧圆柱质量界。本章对任意非负压力参数构造圆柱质量具有统一双边界的移位不变概率，并建立其遍历性。在零压力情形，该概率具有 Ahlfors 正则性。下一章将据此比较集合维数与 Green 测度维数。

## 124.1 圆柱权重的统一双边估计

固定 $p(z)=z^2-c$、实数 $c\ge3$。沿用第122至123章的记号，$I=[-\beta,\beta]$，$J$ 是两个分离逆分支生成的 Cantor 集。用二元无限词空间 $\Sigma=\{+,-\}^{\mathbb N}$ 编码，左移 $\sigma$ 删除首个符号。编码映射 $\pi_{\rm cod}:\Sigma\to J$ 为同胚，且 $p\circ\pi_{\rm cod}=\pi_{\rm cod}\circ\sigma$。有限词 $w$ 的圆柱记 $[w]$，对应区间 $I_w$，其归一化长度 $l_w=|I_w|/(2\beta)$；空词的符号长度为零，其归一化区间长度为 $l_{\varnothing}=1$。

前两章已建立统一常数 $C\ge1,\ 0<r_-\le q<1$，使

$$
r_-^{|w|}\le l_w\le q^{|w|},\qquad
C^{-1}l_w l_v\le l_{wv}\le C l_wl_v.
$$

对 $s\ge0$，设 $Z_n(s)=\sum_{|w|=n}l_w^s$，$P(s)=\lim_{n\to\infty}n^{-1}\log Z_n(s)$。第123.1节的有限层夹界等价于

$$
C^{-s}e^{nP(s)}\le Z_n(s)\le C^s e^{nP(s)}\qquad(n\ge0).
$$

因此即使压力非零，所有层的长度和除以相应指数因子后仍具有统一的正上下界。

## 124.2 不变 Gibbs 概率的构造

**定理（双边 Gibbs 界）。** 对每个 $s\ge0$，存在 $\sigma$-不变概率 $\nu_s$ 及 $D=C^{5s}\ge1$，满足对所有有限词 $w$（$n=|w|$）

$$
D^{-1} e^{-nP(s)} l_w^s\le \nu_s([w])\le D e^{-nP(s)}l_w^s.
$$

**证明。** 对每个整数 $N\ge1$，在各 $N$ 层圆柱中选取一个无限词代表元，赋予权重 $l_w^s/Z_N(s)$，得到概率测度 $\eta_N$。由 $\Sigma$ 的紧度量性质，概率测度序列存在弱收敛子列。圆柱为开闭集，其指标函数连续；若 $N\ge n=|w|$，

$$
\eta_N([w])=\frac{\sum_{|v|=N-n}l_{wv}^s}{Z_N(s)}.
$$

将准乘法性与 $Z_n$ 的统一界代入，得到

$$
C^{-3s} e^{-nP(s)} l_w^s\le \eta_N([w])\le C^{3s}e^{-nP(s)} l_w^s .
$$

弱极限 $\eta$ 同样满足上述双边界，但不一定已具有移位不变性。对任意 $k\ge0$，

$$
(\sigma^k)_*\eta([w])=\sum_{|v|=k}\eta([vw]).
$$

用 $\eta$ 的双边界及准乘法性，再用 $Z_k$ 界，得到

$$
C^{-5s}e^{-nP(s)}l_w^s
\le(\sigma^k)_*\eta([w])
\le C^{5s}e^{-nP(s)}l_w^s .
$$

因此移位平均 $\eta^{(M)}=M^{-1}\sum_{k=0}^{M-1}(\sigma^k)_*\eta$ 的任何弱极限 $\nu_s$ 仍具有所需圆柱双边界。且对连续函数 $f$，

$$
\left|\int f\circ\sigma\,d\eta^{(M)}-\int f\,d\eta^{(M)}\right|
=\frac1M\left|\int(f\circ\sigma^M-f)d\eta\right|
\le2\|f\|_\infty/M .
$$

取弱极限时，由 $f,f\circ\sigma$ 的连续性可知 $\nu_s$ 不变，证毕。此处 Gibbs 性质指圆柱权重的统一乘法比较，证明不依赖热力学形式中的转移算子谱理论。

## 124.3 圆柱相关概率下界与遍历性

**定理（遍历 Gibbs 概率）。** 上一节得到的任一不变概率 $\nu_s$ 都是遍历的。

**证明。** 首先取长度分别为 $n,m$ 的词 $u,v$，以及任意间隔 $k\ge0$。交事件 $[u]\cap\sigma^{-(n+k)}[v]$ 是所有 $[uav]$ 的不交并，其中 $|a|=k$。两次长度准乘法和 Gibbs 下界给

$$
\nu_s([uav])\ge D^{-1} C^{-2s}e^{-(n+k+m)P(s)}l_u^s l_a^s l_v^s .
$$

对 $a$ 求和并利用 $Z_k$ 的下界，再应用 $\nu_s([u]),\nu_s([v])$ 的 Gibbs 上界，可得

$$
\boxed{\nu_s([u]\cap\sigma^{-(n+k)}[v])
\ge K\nu_s([u])\nu_s([v]),\qquad K=D^{-3}C^{-3s}>0.}
$$

该统一下界亦适用于分别为 $n$ 层和 $m$ 层圆柱不交并的任意两个事件，只需对相应两组词求和。此下界并不保证相关性随间隔增大而衰减，因而不足以证明混合性。

设 $A$ 为不变事件（允许模 $\nu_s$ 零集，即 $\sigma^{-1}A=A$ 几乎处处）。有限圆柱的并构成生成 Borel σ 代数的集合代数，且可在测度意义下逼近任意 Borel 集：由紧度量空间上概率测度的正则性，取紧内逼近及开外逼近，再用有限圆柱覆盖内逼近紧集。故对任意 $\epsilon>0$，可取有限圆柱并 $U,V$，使 $\nu_s(A\triangle U)<\epsilon,\ \nu_s(A^c\triangle V)<\epsilon$。分别加细至固定层，记其层数为 $n,m$。由 $\nu_s$ 的不变性和 $A$ 的模零不变性，

$$
\nu_s(U\cap\sigma^{-n}V)
\le\nu_s(A\cap\sigma^{-n}A^c)+\nu_s(U\triangle A)+\nu_s(\sigma^{-n}(V\triangle A^c))
<2\epsilon.
$$

另一方面，圆柱相关下界（取 $k=0$）给 $\nu_s(U\cap\sigma^{-n}V)\ge K\nu_s(U)\nu_s(V)$。令 $\epsilon\downarrow0$，得 $K\nu_s(A)\nu_s(A^c)=0$。$K>0$，故 $\nu_s(A)$ 必为0或1，即遍历性。

上述遍历性论证只使用不变性和对全部圆柱的一致双边 Gibbs 界，所以也适用于任何满足此类界的其他不变概率，而不依赖第124.2节的有限层代表元选择。

## 124.4 零压力下的球质量双边界及 Ahlfors 正则性

令 $s_*$ 为 $P(s_*)=0$ 的唯一零点，记 $\nu_*=(\pi_{\rm cod})_*\nu_{s_*}$ 为 $J$ 上的概率。由 Gibbs 界，

$$
D^{-1}l_w^{s_*}\le \nu_*(J\cap I_w)\le D l_w^{s_*}.
$$

沿用第123.4节的停止字：给定半径 $0<r<2\beta$，取首次使 $|I_w|\le r$ 的圆柱。它们覆盖 $J$、两两不交，并有 $\kappa r<|I_w|\le r$，其中 $\kappa=C^{-1}r_->0$。任意半径 $r$ 的平面球最多碰到 $4/\kappa$ 个这种区间，由此给上界。若球心 $x\in J$，其自身所处的停止区间长度至多 $r$，整个区间包含于闭球 $\overline B(x,r)$，故该区间的质量给下界。因而

$$
D^{-1}\left(\frac{\kappa r}{2\beta}\right)^{s_*}
\le\nu_*(\overline B(x,r))
\le\frac4\kappa D\left(\frac r{2\beta}\right)^{s_*}
\quad(x\in J,\ 0<r<2\beta).
$$

开球亦具有相同数量级的双边界（下界可使用半径 $r/2$ 的闭球）。这即 $s_*$ 维 Ahlfors 正则性。不同于几乎处处局部维数结论，此质量估计对全部 $x\in J$ 一致成立。

进一步有 $0<\mathcal H^{s_*}(J)<\infty$。下界由球质量上界和质量分布原理得到；上界则用第 $n$ 层圆柱区间覆盖及不等式

$$
\sum_{|w|=n}|I_w|^{s_*}=(2\beta)^{s_*}Z_n(s_*)\le (2\beta)^{s_*}C^{s_*}.
$$

而且 $\nu_*$ 与限制在 $J$ 上的 $\mathcal H^{s_*}$ 在常数因子意义下比较。具体地，对 Borel 集 $A\subset J$，球上界及覆盖定义给 $\nu_*(A)\le c_1\mathcal H^{s_*}(A)$。具体地，考虑直径充分小的任意可数覆盖 $(U_i)$，仅保留与 $A$ 相交者；选 $x_i\in U_i\cap A\subset J$。当 $\operatorname{diam}U_i>0$ 时，有 $A\cap U_i\subset\overline B(x_i,\operatorname{diam}U_i)$，故可用上述在支撑上成立的闭球质量上界控制 $\nu_*^*(A\cap U_i)$。直径为零的集合至多为单点，其质量因球上界及 $s_*>0$ 为零。由外测度的可数次可加性，再对全部覆盖取下确界即得所述不等式。反向，给包含 $A$ 的 $J$ 内相对开集 $O$ 和任意小 $\delta>0$，选每条属于 $O$ 的编码中首个满足 $J\cap I_w\subset O,\ |I_w|\le\delta$ 的词，所有这样的最短词构成互不为前缀的圆柱覆盖。每个点最终有这样的词，因为圆柱直径趋零且在 $J$ 内构成开邻域基。由 Gibbs 下界，

$$
\sum_w |I_w|^{s_*}\le (2\beta)^{s_*}D\sum_w\nu_*(J\cap I_w)\le (2\beta)^{s_*}D\nu_*(O).
$$

令 $\delta\downarrow0$，再由概率测度的外正则性以 $\nu_*(O)$ 逼近 $\nu_*(A)$，得到 $\mathcal H^{s_*}(A)\le c_2\nu_*(A)$。因此零压力 Gibbs 测度与临界维数的 Hausdorff 测度在 Borel 集上具有统一双边比较，所得结论强于单纯的维数下界。

## 习题

<div data-mb-exercise="ch124-ex01">

核对第124.2节中 $\eta([w])$ 的 $C^{3s}$ 比较常数以及任意移位后的 $C^{5s}$ 比较常数，并说明这些常数为何与移位次数无关。

</div>
<div data-mb-exercise="ch124-ex02">

证明当 $s=0$ 时，Gibbs 圆柱概率就是二元公平 Bernoulli 概率。为什么此时不需要再通过平均证明不变性？

</div>
<div data-mb-exercise="ch124-ex03">

利用 Gibbs 双边界和准乘法性，给出与第124.3节相关下界对应的统一上界。说明这两个常数界为什么并不足以直接证明混合性。

</div>
<div data-mb-exercise="ch124-ex04">

详细证明零压力停止区间的双边球质量界，特别是开球的下界为何可用半径 $r/2$ 的停止区间获得。

</div>
<div data-mb-exercise="ch124-ex05">

用 Gibbs 双边界证明 $\nu_s$ 对任意 $s\ge0$ 都具有完整支撑。进一步证明若 $s>0$，则 $\nu_s$ 无原子（需利用不变性或统一分枝比例，而不能仅依赖 $e^{-nP(s)}$ 可能增长的上界）。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十四章)
