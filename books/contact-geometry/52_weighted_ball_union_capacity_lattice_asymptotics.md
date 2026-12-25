# 第五十二章　球面积参数不等时，容量首项怎样恢复总体积，次项又为何取决于整数共振

上一章把球不交并的 ECH 容量化成三角数预算下的线性目标最大化。对于等参数球，平衡原则已给出全部精确序列；当参数不等时，整数最优高度不再均匀。本章先把三角约束配方成 Euclidean 球约束，得到连续松弛及容量首项，然后用有限的格点修正控制第二项，证明所有参数共度与至少一对比值无理时出现不同的极限行为。

## 52.1 三角预算化为 Euclidean 球内的格点问题

设 $a=(a_1,\ldots,a_r)$，$a_i>0$，记 $A=\|a\|_2=(\sum_i a_i^2)^{1/2}$、$S=\sum_i a_i$。由上一章 (51.3)，

$$
 c_k=\max_{\substack{j_i\in\mathbb Z_{\ge0}\\
                      \sum j_i(j_i+1)/2\le k}}\ a\cdot j .
$$

令 $u_i=j_i+1/2$、$R_k=(2k+r/4)^{1/2}$，则

$$
 \boxed{\|u\|^2\le R_k^2,\qquad u\in(\mathbb Z_{\ge0}+1/2)^r,\qquad
                  a\cdot j=a\cdot u-S/2.}
 \tag{52.1}
$$

在连续松弛中，Cauchy 不等式给上界 $a\cdot u\le A R_k$，取 $x_k=(R_k/A)a$ 达到。对充分大 $k$，所有 $x_{k,i}\ge1/2$，满足非负原变量的松弛约束。记

$$
 U_k=A R_k-S/2 .
$$

因此容量 $c_k\le U_k$。若取 $j_{k,i}^0=\lfloor x_{k,i}-1/2\rfloor$，则格点 $u^0=j^0+\frac12\mathbf1$ 各坐标非负且逐坐标不超过 $x_k$，故可行；目标亏损至多 $S$：

$$
 \boxed{U_k-S\le c_k\le U_k\qquad(k\text{ 充分大}).}
 \tag{52.2}
$$

因此 $c_k=A\sqrt{2k}+O(1)$，且

$$
 \lim_{k\to\infty}\frac{c_k^2}{k}
               =2A^2=4\operatorname{Vol}\left(\coprod_i B(a_i)\right).
 \tag{52.3}
$$

最后等式来自各球体积 $a_i^2/2$。该证明只使用明确的球不交并容量公式和格点取整，不需要一般辛域的 ECH 体积定理。

## 52.2 为什么靠近切平面的格点还必须在球内

考虑将上述基础取整点 $u^0_k$ 加一个整数向量 $z$，新点 $u=u^0_k+z$。令偏差 $v=x_k-u$，则目标亏损为

$$
 \Delta=U_k-(a\cdot u-S/2)=a\cdot v.
$$

由 $x_k=(R_k/A)a$，直接展开平方距离得精确等价关系

$$
 \boxed{\|u\|^2\le R_k^2
       \quad\Longleftrightarrow\quad
        2(R_k/A)\Delta\ge\|v\|^2.}
 \tag{52.4}
$$

因此若某个修正使 $\Delta$ 大于一个固定正数且 $v$ 的长度有统一上界，那么对充分大 $k$，它必为球内点；同时 $x_{k,i}\to+\infty$ 保证格点各坐标至少为 $1/2$。若只找到 $\Delta=0$ 的格点，则除非 $u=x_k$，否则右侧条件并不满足。这个正余量要求正是次项不能简单由“目标值接近连续支持平面”推出的原因。

## 52.3 不共度参数的次项极限

若至少存在两个参数比值 $a_i/a_j$ 无理，则加法群 $\mathcal L=\{\sum_i a_i z_i:z\in\mathbb Z^r\}$ 在实线上稠密。更具体地，对任意 $\varepsilon>0$，可找到整数向量 $w$ 使 $0<a\cdot w<\varepsilon$：对 $a_i/a_j$ 的有限个整数倍的小数部分用抽屉原理，得到一个任意小的非零整数线性组合，取号使其正。这个固定的小步已足以处理有界区间上的一致逼近。

**定理 52.1。** 若至少一个参数比值无理，则

$$
 \boxed{c_k=A\sqrt{2k}-\frac S2+o(1).}
 \tag{52.5}
$$

**证明。** 固定 $\varepsilon>0$。基础取整点 $u_k^0$ 满足 $\Delta_k^0=a\cdot(x_k-u_k^0)\in[0,S]$。选择固定整数向量 $w$ 使 $0<\delta_0=a\cdot w<\varepsilon$。对于每个 $k$，存在整数 $l_k$ 使

$$
 \Delta_k^0-l_k\delta_0\in[\varepsilon,2\varepsilon].
$$

这是因为长度为 $\varepsilon$ 的闭区间不小于该步长 $\delta_0$；具体可用 $\lfloor(\Delta_k^0-\varepsilon)/\delta_0\rfloor$。同时 $|l_k|$ 有只依赖 $(S,\varepsilon,\delta_0)$ 的上界。令 $u=u_k^0+l_k w$，则 $v=x_k-u$ 的长度一致有界，新的目标亏损在区间 $[\varepsilon,2\varepsilon]$。由 (52.4)，当 $k$ 足够大，该格点落在球内并满足坐标非负地板。故 $0\le U_k-c_k\le2\varepsilon$。先固定任意误差、再令 $k\to\infty$，得到 $U_k-c_k\to0$。

因 $A R_k=A\sqrt{2k}+O(k^{-1/2})$，结论 (52.5) 即成立。证毕。

这个论证用的仅是任意小的固定整数线性组合，不依赖对无理比的定量连分数逼近率；因此不提供 $o(1)$ 的统一显式速率。

## 52.4 共度参数的容量余量

若所有比值均有理，则存在唯一 $\delta>0$ 及正整数组 $(p_i)$，使 $a_i=\delta p_i$ 且 $\gcd(p_1,\ldots,p_r)=1$。容量目标取值为 $\delta$ 的整数倍。定义连续预算的小数剩余

$$
 \omega_k=U_k-\delta\left\lfloor U_k/\delta\right\rfloor\in[0,\delta).
$$

因为容量不超过连续预算且只取 $\delta$ 的整数倍，有 $D_k:=U_k-c_k\ge\omega_k$。由 Bézout 恒等式，存在固定整数向量 $w$ 使 $\sum_i p_i w_i=1$，即 $a\cdot w=\delta$。

**定理 52.2（共度的余量区间）。** 在上述共度条件下，

$$
 \boxed{\liminf_{k\to\infty} D_k=0,\qquad
        \limsup_{k\to\infty} D_k=\delta.}
 \tag{52.6}
$$

因而

$$
 \boxed{\begin{aligned}
 \liminf (c_k-A\sqrt{2k})&=-S/2-\delta,\\
 \limsup (c_k-A\sqrt{2k})&=-S/2 .
 \end{aligned}}
 \tag{52.7}
$$

**证明。** 先证明条件性的精确取整。固定任意 $0<\varepsilon<\delta$。如果 $\omega_k\ge\varepsilon$，希望达到格点目标 $\delta\lfloor U_k/\delta\rfloor=U_k-\omega_k$。基础取整点的目标 $a\cdot j_k^0=U_k-\Delta_k^0$ 已在 $\delta\mathbb Z$，故差 $\Delta_k^0-\omega_k$ 是 $\delta$ 的整数倍，且由 $\Delta_k^0\in[0,S]$、$\omega_k\in[0,\delta)$ 知整数倍数一致有界。以此整数倍的 $w$ 修正即可恰达到目标，同时 $v$ 有界、$\Delta=\omega_k\ge\varepsilon>0$。由 (52.4)，充分大 $k$ 时可行。因此在这些 $k$ 上确有 $c_k=U_k-\omega_k$。

如果 $\omega_k<\varepsilon$，同理选择低一个格阶的目标 $\delta(\lfloor U_k/\delta\rfloor-1)$，其亏损 $\omega_k+\delta\in[\delta,\delta+\varepsilon)$，整数修正仍有统一界且正余量固定。所以充分大 $k$ 时该目标可行，得到 $D_k\le\delta+\varepsilon$。两种情况合并并令 $\varepsilon\downarrow0$，有 $\limsup D_k\le\delta$。

接下来利用序列 $U_k$ 严格递增趋无穷，且差 $U_{k+1}-U_k\to0$。对任意固定 $\theta\in(0,\delta)$，为每个充分大的整数 $N$ 取最小的 $k$ 使 $U_k\ge N\delta+\theta$，则超过目标的量不超过 $U_k-U_{k-1}$，趋零，故这一子列上 $\omega_k\to\theta$。当 $\theta$ 固定正值，取 $\varepsilon<\theta/2$，前面精确取整结论给该子列最终 $D_k=\omega_k\to\theta$。令 $\theta$ 可以任意靠近零或 $\delta$，并使用 $D_k\ge0,\limsup D_k\le\delta$，得到 (52.6)。最后 $U_k-A\sqrt{2k}\to-S/2$，即得 (52.7)。证毕。

单球必属共度情形；此时 $A=S=\delta=a$，两种极限恰为 $-3a/2,-a/2$，核对第四十六章球的三角块振荡。对于两个不同参数比无理的球则有唯一的次领先极限，例如 $(1,\sqrt2)$ 给 $A=\sqrt3,S=1+\sqrt2$，由 (52.5) 得 $c_k=\sqrt{6k}-(1+\sqrt2)/2+o(1)$。两种算术结构均共享同一个体积首项，但对次项有实质区别。

## 习题

<div data-mb-exercise="ch52-ex01">

**练习 52.1。** 对三个球的参数 $(1,2,2)$ 求 $A,S,\delta$，给出容量首项及次领先误差的两个极限。

</div>

<div data-mb-exercise="ch52-ex02">

**练习 52.2。** 对两个球的参数 $(2,\sqrt3)$，求容量的两项渐近式及源总体积，核对 (52.3)。

</div>

<div data-mb-exercise="ch52-ex03">

**练习 52.3。** 对两个单位参数球，取 $k=2T_q$，由 (51.5) 直接求容量，并计算 $c_k-2\sqrt{k}$ 沿该序列的极限。

</div>

<div data-mb-exercise="ch52-ex04">

**练习 52.4。** 若一个格点修正后的偏差长度至多十，目标亏损至少 $\varepsilon>0$，用 (52.4) 给保证 Euclidean 球约束的充分 $R_k$ 下界，并说明还需要检验哪些坐标条件。

</div>

<div data-mb-exercise="ch52-ex05">

**练习 52.5。** 对共度参数组 $(6,10,14)$，求 $\delta$ 和 $A,S$。在连续预算的小数剩余 $\omega_k$ 沿某子列趋一时，求该子列的实际亏损 $D_k$ 极限；解释为何正余量使精确取整最终可实现。

</div>

[查看本章题解](SOLUTIONS.md#第五十二章)
