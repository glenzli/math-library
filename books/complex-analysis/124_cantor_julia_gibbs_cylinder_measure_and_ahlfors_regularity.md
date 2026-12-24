# 第一百二十四章 Cantor Julia 的 Gibbs 圆柱概率与 Ahlfors 正则性

第123章通过圆柱长度的压力零点计算了实逃逸二次 Julia 集的 Hausdorff 维数，但其中只使用了单侧圆柱质量界。本章加强该构造：允许压力参数任意非负，并通过平均移位得到不变概率，其圆柱质量具有统一双边界。由该界可进一步得到遍历性，以及零压力下的 Ahlfors 正则性；下一章将利用这些结论严格区分集合维数与 Green 测度维数。

## 124.1 统一圆柱权重

固定 $p(z)=z^2-c$、实数 $c\ge3$。沿用第122至123章的记号，$I=[-\beta,\beta]$，$J$ 是两个分离逆分支生成的 Cantor 集。用二元无限词空间 $\Sigma=\{+,-\}^{\mathbb N}$ 编码，左移 $\sigma$ 删除首个符号。编码映射 $\pi_{\rm cod}:\Sigma\to J$ 为同胚，且 $p\circ\pi_{\rm cod}=\pi_{\rm cod}\circ\sigma$。有限词 $w$ 的圆柱记 $[w]$，对应区间 $I_w$，其归一化长度 $l_w=|I_w|/(2\beta)$；空词长度为1。

前两章已建立统一常数 $C\ge1,\ 0<r_-\le q<1$，使

$$
r_-^{|w|}\le l_w\le q^{|w|},\qquad
C^{-1}l_w l_v\le l_{wv}\le C l_wl_v.
$$

对 $s\ge0$，设 $Z_n(s)=\sum_{|w|=n}l_w^s$，$P(s)=\lim_{n\to\infty}n^{-1}\log Z_n(s)$。第123.1节的有限层夹界等价于

$$
C^{-s}e^{nP(s)}\le Z_n(s)\le C^s e^{nP(s)}\qquad(n\ge0).
$$

这意味着即使压力不为零，也可将所有层的长度和在指数因子归一化后控制为统一常数。

## 124.2 构造不变 Gibbs 圆柱概率

**定理（双边 Gibbs 界）。** 对每个 $s\ge0$，存在 $\sigma$-不变概率 $\nu_s$ 及 $D=C^{5s}\ge1$，满足对所有有限词 $w$（$n=|w|$）

$$
D^{-1} e^{-nP(s)} l_w^s\le \nu_s([w])\le D e^{-nP(s)}l_w^s.
$$

**证明。** 对每个整数 $N\ge1$，在每个 $N$ 层圆柱选一个无限词代表，以质量 $l_w^s/Z_N(s)$ 构造概率 $\eta_N$。$\Sigma$ 是紧度量空间，故概率有弱收敛子列。圆柱为开闭集合，其指标连续；若 $N\ge n=|w|$，

$$
\eta_N([w])=\frac{\sum_{|v|=N-n}l_{wv}^s}{Z_N(s)}.
$$

将准乘法性与 $Z_n$ 的统一界代入，得到

$$
C^{-3s} e^{-nP(s)} l_w^s\le \eta_N([w])\le C^{3s}e^{-nP(s)} l_w^s .
$$

弱极限 $\eta$ 同样满足这些界，但不保证已是移位不变。对任意 $k\ge0$，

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

取弱极限时 $f,f\circ\sigma$ 连续，故 $\nu_s$ 不变。证明至此完整。Gibbs 一词在本章只指圆柱权重的统一乘法比较，不预先援引热力学形式的完整谱理论。

## 124.3 准乘法相关下界与遍历性

**定理（遍历 Gibbs 概率）。** 上一节得到的任一不变概率 $\nu_s$ 都是遍历的。

**证明。** 首先取长度分别为 $n,m$ 的词 $u,v$，以及任意间隔 $k\ge0$。交事件 $[u]\cap\sigma^{-(n+k)}[v]$ 是所有 $[uav]$ 的不交并，其中 $|a|=k$。两次长度准乘法和 Gibbs 下界给

$$
\nu_s([uav])\ge D^{-1} C^{-2s}e^{-(n+k+m)P(s)}l_u^s l_a^s l_v^s .
$$

对 $a$ 求和并用 $Z_k$ 的下界，继而用 $\nu_s([u]),\nu_s([v])$ 的 Gibbs 上界，将其化为

$$
\boxed{\nu_s([u]\cap\sigma^{-(n+k)}[v])
\ge K\nu_s([u])\nu_s([v]),\qquad K=D^{-3}C^{-3s}>0.}
$$

这一统一下界也对任意两个分别由 $n$ 层、$m$ 层圆柱不交并成的事件成立，只需对两个词集求和。它不意味着相关性随间隔趋零，因此此处暂不声称混合性。

现在设 $A$ 是不变事件（允许 $\nu_s$ 零测差，即 $\sigma^{-1}A=A$ 几乎处处）。有限圆柱并构成生成 Borel 集的代数，且可在概率测度意义下逼近任意 Borel 集：例如由紧度量空间概率的正则性选闭内逼近和开外逼近，再用有限圆柱覆盖闭集确保误差任意小。故对任意 $\epsilon>0$，可分别取有限圆柱并 $U,V$，满足 $\nu_s(A\triangle U)<\epsilon,\ \nu_s(A^c\triangle V)<\epsilon$。加细到固定层，分别记层数为 $n,m$。因为 $\nu_s$ 不变、$A$ 模零不变，有

$$
\nu_s(U\cap\sigma^{-n}V)
\le\nu_s(A\cap\sigma^{-n}A^c)+\nu_s(U\triangle A)+\nu_s(\sigma^{-n}(V\triangle A^c))
<2\epsilon.
$$

另一方面，圆柱相关下界（取 $k=0$）给 $\nu_s(U\cap\sigma^{-n}V)\ge K\nu_s(U)\nu_s(V)$。令 $\epsilon\downarrow0$，得 $K\nu_s(A)\nu_s(A^c)=0$。$K>0$，故 $\nu_s(A)$ 必为0或1，即遍历性。

## 124.4 零压力下的双边球质量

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

开球也具有相同数量级的界（下界使用半径 $r/2$ 的闭球）。这就是 $s_*$ 维 Ahlfors 正则性。与只证明典型点局部维数的结果不同，此处质量数量级在所有 $x\in J$ 一致。

它还说明 $0<\mathcal H^{s_*}(J)<\infty$。下界由球质量上界与质量分布原理立即推出；上界用 $n$ 层区间覆盖并注意

$$
\sum_{|w|=n}|I_w|^{s_*}=(2\beta)^{s_*}Z_n(s_*)\le (2\beta)^{s_*}C^{s_*}.
$$

而且 $\nu_*$ 与限制在 $J$ 上的 $\mathcal H^{s_*}$ 在常数因子意义下比较。具体地，对 Borel 集 $A\subset J$，球上界及覆盖定义给 $\nu_*(A)\le c_1\mathcal H^{s_*}(A)$（将任意覆盖集合放入不超过其直径的闭球）。反向，给包含 $A$ 的 $J$ 内相对开集 $O$ 和任意小 $\delta>0$，选每条属于 $O$ 的编码中首个满足 $J\cap I_w\subset O,\ |I_w|\le\delta$ 的词，所有这样的最短词构成互不为前缀的圆柱覆盖。每个点最终有这样的词，因为圆柱直径趋零且在 $J$ 内构成开邻域基。由 Gibbs 下界，

$$
\sum_w |I_w|^{s_*}\le (2\beta)^{s_*}D\sum_w\nu_*(J\cap I_w)\le (2\beta)^{s_*}D\nu_*(O).
$$

令 $\delta\downarrow0$ 并用概率外正则性将 $\nu_*(O)$ 逼近 $\nu_*(A)$，得到 $\mathcal H^{s_*}(A)\le c_2\nu_*(A)$。这说明几何维数对应的 Gibbs 概率真实控制临界维数的 Hausdorff 测度，而不只是给出一个维数下界。

## 习题

<div data-mb-exercise="ch124-ex01">

详细核对第124.2节中 $\eta([w])$ 的 $C^{3s}$ 比较常数，以及任意移位后的 $C^{5s}$ 比较常数，说明为何不随移位次数增长。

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
