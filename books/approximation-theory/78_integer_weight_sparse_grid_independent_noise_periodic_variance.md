# 第七十八章　整数各向异性稀疏规则的独立噪声方差与周期常数

第77章发现整数权重网格的确定噪声绝对和仍由总维数控制。然而对独立中心化点噪声，权重平方中的指数衰减会放大那些用少量实际层级即可耗尽加权预算的方向：此时最大而非最小权重决定主指数。本章按最大权重坐标的组合作出精确分解，证明方差不仅有一致量级，还可能出现按层级余数变化的渐近常数。

## 78.1 方差系数与分组

设正整数权重 $\boldsymbol w$ 的最大公因子为一，沿用 77.1 的合并权重以及每个公共点仅观测一次、中心化独立同方差噪声的模型。按第76章，

$$
\operatorname{Var}(\widetilde A_L^{\boldsymbol w}f)=\sigma^2 S_{\boldsymbol w,L},
\qquad
S_{\boldsymbol w,L}=\sum_{\boldsymbol w\cdot\boldsymbol j\le L}
\left(\prod_i2^{-2j_i}h_{j_i}\right)c_{\boldsymbol w,L-\boldsymbol w\cdot\boldsymbol j}^2.
$$

令最大权重 $M=\max_iw_i$，其坐标集合 $H=\{i:w_i=M\}$，个数 $m=|H|\ge1$；令 $J$ 为其他坐标集合。用 $\boldsymbol u=(j_i)_{i\in J}$ 表示低权重的层级，定义

$$
a(\boldsymbol u)=\sum_{i\in J}w_i u_i,\qquad D(\boldsymbol u)=\prod_{i\in J}2^{-2u_i}h_{u_i}.
$$

令 $q=\sum_{i\in H}j_i$ 为最大权重坐标的未加权层级总和。这些坐标的 $\prod_i2^{-2j_i}h_{j_i}$ 求和，在固定 $q$ 时正好为 $2^{-q}b_{m,q}$，其中 $b_{m,q}$ 是第75章的等权归一化计数。因此精确地

$$
S_{\boldsymbol w,L}=\sum_{\boldsymbol u:a(\boldsymbol u)\le L}
D(\boldsymbol u)\sum_{q=0}^{\lfloor(L-a(\boldsymbol u))/M\rfloor}
2^{-q}b_{m,q}c_{\boldsymbol w,L-a(\boldsymbol u)-Mq}^2.
$$

当 $J$ 为空时，唯一低权重多指标为空列，$a=0,D=1$，式子回到等权情形（最大公因子归一化后 $M=1$）。

## 78.2 余数限制与可和权重

令 $t=L-a(\boldsymbol u)-Mq\ge0$。如果反向用 $(\boldsymbol u,t)$ 作指标，则应满足

$$
a(\boldsymbol u)+t\le L,\qquad a(\boldsymbol u)+t\equiv L\pmod M,
$$

并且 $q=(L-a(\boldsymbol u)-t)/M$。记

$$
E(\boldsymbol u)=2^{a(\boldsymbol u)/M}D(\boldsymbol u),\qquad
F_t=2^{t/M}c_{\boldsymbol w,t}^2.
$$

由于 $2^{L/M-q}=2^{(a(\boldsymbol u)+t)/M}$，对 $L\ge1$ 有

$$
\frac{2^{L/M}S_{\boldsymbol w,L}}{L^{m-1}}
=\sum_{\substack{\boldsymbol u,t\ge0\\a(\boldsymbol u)+t\le L\\a(\boldsymbol u)+t\equiv L\ (\mathrm{mod}\ M)}}
E(\boldsymbol u)F_t\,\frac{b_{m,q}}{L^{m-1}}.
$$

两份主控权重均可求和。具体而言，对 $i\in J$ 且 $u_i\ge1$，

$$
2^{-2u_i}h_{u_i}\,2^{w_i u_i/M}=\tfrac12\,2^{-(1-w_i/M)u_i}.
$$

由于 $w_i<M$，该指数为严格正，所以对该坐标求和有限，零坐标项为一；有限个低权重坐标的乘积也可和。另一方面 77.1 已证明 $\sum_tF_t<\infty$，故 $\sum_{\boldsymbol u,t}E(\boldsymbol u)F_t<\infty$。这就是为什么需要按最大权重坐标分组：低权重方向的贡献在该尺度下形成可和权重，而不再增长为多项式次数。

## 78.3 余数子序列的精确方差首项

固定余数 $0\le r<M$，令 $L\to\infty$ 且 $L\equiv r\pmod M$。对任意固定的允许指标 $(\boldsymbol u,t)$，最终自动满足 $a(\boldsymbol u)+t\le L$，且

$$
\frac{b_{m,q}}{L^{m-1}}\longrightarrow\frac{2^{-m}}{(m-1)!\,M^{m-1}}
=:K_{m,M}.
$$

因为 $q/L\to1/M$，并用第75章等权计数渐近。由于 $q\le L/M$，该比值由一个只依赖维数及权重的常数控制，把未达到层预算的项置为零即可。应用 78.2 的可和权重及支配收敛，得到

$$
\boxed{\lim_{\substack{L\to\infty\\L\equiv r\pmod M}}
\frac{2^{L/M}S_{\boldsymbol w,L}}{L^{m-1}}
=C_r,\qquad
C_r=K_{m,M}\sum_{\substack{\boldsymbol u,t\ge0\\a(\boldsymbol u)+t\equiv r\pmod M}}
E(\boldsymbol u)F_t .}
$$

各 $C_r$ 有限，实际上也都严格正。由最大公因子归一化，$\gcd(M,\{w_i:i\in J\})=1$，故低权重在模 $M$ 加法群中生成全部余数；任意整数线性组合可将每个系数加上足够大的 $M$ 的倍数而成为非负整数，不改变余数。因此可取某 $\boldsymbol u$ 满足 $a(\boldsymbol u)\equiv r\pmod M$，再取 $t=0$，对应 $E(\boldsymbol u)>0$ 且 $F_0=1$。若 $J$ 为空，则 $M=1$，只有余数零，空 $\boldsymbol u,t=0$ 也给正项。因此全序列至少有一致量级

$$
S_{\boldsymbol w,L}\asymp_{\boldsymbol w,d}
2^{-L/M}(1+L)^{m-1},
$$

且各余数类具有自己的精确渐近常数。不保证不同余数的常数相同，下面的简单二维例子确实不相同。

## 78.4 权重 (1,2) 的两个首项

取 $\boldsymbol w=(1,2)$，则 $M=2,m=1,K_{m,M}=1/2$。低权重坐标层级 $u$ 的函数为 $E(0)=1$、$E(u)=2^{-u/2}/2$ 对 $u\ge1$。故偶数与奇数的总权重分别为

$$
E_{\mathrm{even}}=\frac32,\qquad E_{\mathrm{odd}}=\frac1{\sqrt2}.
$$

而第77章给 $c_{2k}=3\cdot4^{-k}-2^{1-k}$、$c_{2k+1}=c_{2k}/2$（本节略去权重下标），因此

$$
\begin{aligned}
F_{\mathrm{even}}&=\sum_{k\ge0}2^k(3\cdot4^{-k}-2^{1-k})^2\\
&=\sum_{k\ge0}(9\cdot8^{-k}-12\cdot4^{-k}+4\cdot2^{-k})
=\frac{16}{7},\\
F_{\mathrm{odd}}&=\frac{\sqrt2}{4}F_{\mathrm{even}}.
\end{aligned}
$$

余数条件为 $u+t\equiv r\pmod2$，由 78.3，

$$
\begin{aligned}
C_0&=\tfrac12(E_{\mathrm{even}}F_{\mathrm{even}}+E_{\mathrm{odd}}F_{\mathrm{odd}})=2,\\
C_1&=\tfrac12(E_{\mathrm{even}}F_{\mathrm{odd}}+E_{\mathrm{odd}}F_{\mathrm{even}})=\sqrt2.
\end{aligned}
$$

故 $S_{(1,2),L}\sim 2\cdot2^{-L/2}$ 沿偶数 $L$，而 $S_{(1,2),L}\sim\sqrt2\cdot2^{-L/2}$ 沿奇数 $L$。两个余数的系数区别来自离散的加权层数，并非模型参数或观测方差的改变。在实际使用中，若噪声独立同方差，其标准差为 $\sigma\sqrt{S_{\boldsymbol w,L}}$，不能直接使用 77.3 的确定性总变差来替代。

## 78.5 习题

<div data-mb-exercise="ch78-ex01">

由各个合并节点的平方权重推导方差表达，并按最大权重坐标的总未加权层数 $q$ 进行分组。

</div>

<div data-mb-exercise="ch78-ex02">

令 $t$ 为剩余加权预算，推导余数限制下的方差归一化表达，并分别证明 $E(\boldsymbol u)$ 和 $F_t$ 可和。

</div>

<div data-mb-exercise="ch78-ex03">

严格推导各余数子序列的首项常数公式，证明它们有限且严格正，说明最大公因子归一化的作用。

</div>

<div data-mb-exercise="ch78-ex04">

对权重 $(1,2)$ 计算低权重偶奇总和、系数平方偶奇总和，并求两种方差首项。

</div>

<div data-mb-exercise="ch78-ex05">

核对权重全为一时公式退化为第76章结果，写出一般权重的独立噪声标准差量级，并与第77章的确定性最坏噪声增长区分。

</div>

[本章习题解答](SOLUTIONS.md#第七十八章)
