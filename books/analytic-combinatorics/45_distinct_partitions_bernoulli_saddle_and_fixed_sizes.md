# 第四十五章　互异部件的 Bernoulli 鞍点：删去重复后，常数怎样改变

普通整数分拆允许某一大小的部件出现任意多次，因此每个占位变量是几何分布。若每个大小最多出现一次，正确的模型便换成 Bernoulli。Euler 乘积的比值一下就给出新的指数与前因子，但局部极限还不能只靠这个比值：两个很小的特征函数相除时，分母可能把衰减抵消。我们改从 Bernoulli 因子的绝对值重新做远频率控制，再证明抽走有限几个大小不会改变鞍点上的格点概率。这样既能得到互异分拆数的准确首项，也能判断固定几个大小出现的联合概率。

## 45.1 二选一的独立占位

记 $p_D(n)$ 为部件互异的分拆数。对 $q=\mathrm e^{-t}$，取独立变量 $Y_j\in\{0,1\}$，且 $\Pr(Y_j=1)=q^j/(1+q^j)$。总和 $S_D=\sum_j jY_j$，正规化常数

$$
 Z_D(t)=\prod_{j\ge1}(1+q^j)=Z(t)/Z(2t).
$$

给定 $S_D=n$，每份互异分拆的权相同，所以条件分布均匀，并有 $\Pr_t(S_D=n)=p_D(n)q^n/Z_D(t)$。乘积及[前因子和均值估计](42_euler_partition_product_singular_trapezoid_prefactor.md)给

$$
 Z_D(t)\sim 2^{-1/2}\exp(A/(2t)),\quad
 \mu_D(t)=A/(2t^2)+O(1),\quad v_D(t)\sim A/t^3.
$$

均值和方差可由 $\mu_D(t)=\mu(t)-2\mu(2t)$、$v_D(t)=v(t)-4v(2t)$ 计算。特别地，均值的 $1/t$ 项在两项相减时恰好消去。

## 45.2 远频率不能由比值随意估计

互异模型的特征函数可写成

$$
 \psi_t(u)=\prod_{j\ge1}\frac{1+q^j\mathrm e^{i j u}}{1+q^j}
          =\frac{\phi_t(u)}{\phi_{2t}(2u)}.
$$

第二个等号把每个 $1+z$ 写成 $(1-z^2)/(1-z)$ 即得。对中心区域取上一章用级数定义的连续对数，逐项相减，得到

$$
 \psi_t(u)\mathrm e^{-i\mu_D(t)u}
 =\exp\!\bigl(-\tfrac12v_D(t)u^2+O(|u|^3t^{-4})\bigr).
$$

但若要估计远离中心的绝对值，不宜对上式的比值分别套估计，因为手里的是分母的**上界**，不是下界。应使用原来的 Bernoulli 因子：

$$
 \left|\frac{1+q^j\mathrm e^{iju}}{1+q^j}\right|^2
 =1-\frac{2q^j}{(1+q^j)^2}(1-\cos(ju)).
$$

对 $j$ 在 $[1/t,2/t]$ 的连续整数段中，$2q^j/(1+q^j)^2$ 有一致的正下界。用 $1-z\le\mathrm e^{-z}$，得到 $|\psi_t(u)|\le\exp(-c\sum_j(1-\cos(ju)))$，其中和只取这段整数。于是[前章的三段相位控制](43_partition_local_limit_and_hardy_ramanujan_asymptotic.md)原样适用：$|u|\le c_0t$ 时由 $\exp(-c u^2/t^3)$ 支配，其余 $c_0t\le|u|\le\pi$ 时为 $\exp(-c'/t)$ 型。这里确实用到了连续的整数段；若只允许偶数大小，$u=\pi$ 时所有这些相位会一起重合。

由 Fourier 反演和中央区换元 $u=z t^{3/2}$，若整数 $m$ 使 $(m-\mu_D(t))t^{3/2}\to z_0$，则

$$
 t^{-3/2}\Pr_t(S_D=m)\longrightarrow
          \frac{1}{\sqrt{2\pi A}}\exp(-z_0^2/(2A)).
$$

中央极限的积分核是 $\exp(-Az^2/2-i z_0 z)$；支配与去掉尾部的理由已经由 Bernoulli 因子的界给出。

## 45.3 精确首项与少量固定部件

**定理。** 互异部件分拆数满足

$$
 p_D(n)\sim \frac{1}{4\,3^{1/4}\,n^{3/4}}\,
                    \exp\!\left(\pi\sqrt{n/3}\right).
$$

**证明。** 取 $t=\sqrt{A/(2n)}$，此时 $n-\mu_D(t)=O(1)$，所以局部概率 $\Pr_t(S_D=n)\sim t^{3/2}/\sqrt{2\pi A}$。再乘 $Z_D(t)\mathrm e^{tn}$，得到 $t^{3/2}\exp(A/(2t)+tn)/(2\sqrt{\pi A})$；将 $t$ 和 $A=\pi^2/6$ 代入即得。由[互异与奇部件的乘积恒等式](41_log_partition_asymptotics_by_tilting_and_monotonicity.md)，全由奇数部件的分拆数也有这个首项，两个模型的部件重数分布却不是同一件事。

**推论。** 在均匀的互异 $n$ 分拆中，任意固定有限组大小的出现指标，联合趋于相互独立的公平 Bernoulli 变量。

**证明。** 固定有限大小集 $J$ 与指定的零一图案 $(y_j)$，令 $b=\sum_{j\in J}j y_j$。删去这些大小后的总和 $S'$ 与这些指标独立。对 $S'$ 的中心区特征函数，只是除去有限个在 $u=z t^{3/2}$ 时趋于一的因子；均值与方差也分别只改变有界量。原来用于绝对值界的连续整数段 $[1/t,2/t]$ 对充分小的 $t$ 不遇到 $J$，所以支配及远区界完全不变。故 $S'$ 在 $n-b$ 的局部概率和 $S_D$ 在 $n$ 的局部概率有同一个主项。条件概率可写成

$$
 \Pr_t(Y_j=y_j,\ j\in J\mid S_D=n)
 =\Pr_t(Y_j=y_j,\ j\in J)\,
             \frac{\Pr_t(S'=n-b)}{\Pr_t(S_D=n)}.
$$

比值趋一，各固定 $j$ 的出现概率 $q^j/(1+q^j)$ 又趋于 $1/2$。于是任给图案的概率趋于 $2^{-|J|}$，正是所求联合极限。

## 习题

<div data-mb-exercise="ch45-ex01">

用 $1+z=(1-z^2)/(1-z)$ 写出 $\psi_t(u)=\phi_t(u)/\phi_{2t}(2u)$。从中央展开核对 $\mu_D(t)=\mu(t)-2\mu(2t)$ 与 $v_D(t)=v(t)-4v(2t)$ 中的系数。

</div>

<div data-mb-exercise="ch45-ex02">

由三个因子 $\Pr_t(S_D=n)$、$Z_D(t)$、$\mathrm e^{tn}$ 逐步核算 $n^{-3/4}$ 与 $1/(4\,3^{1/4})$，不能只从对数渐近猜它们。

</div>

<div data-mb-exercise="ch45-ex03">

如果只允许互异的偶数部件，写出奇数总和与偶数总和的计数，并解释为什么 $u=\pi$ 会给额外的未衰减频率。

</div>

<div data-mb-exercise="ch45-ex04">

对均匀的互异 $n$ 分拆，求「一和三出现、二不出现」的极限概率。为什么结论不表示有限 $n$ 时这三个指标严格独立？

</div>

<div data-mb-exercise="ch45-ex05">

对均匀的全奇数部件分拆，求大小一的重数至少为 $\lceil c\sqrt n\rceil$（固定 $c>0$）的概率极限。再与互异模型的同一事件比较。

</div>
