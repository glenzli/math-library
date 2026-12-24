# 第九十七章 经验分位过程的 Bootstrap 复合表示与条件桥极限

第95章使用指数间隔证明了正密度紧支撑总体的经验分位过程极限，而第96章据此推导运输距离的统计波动。现在要用经验样本本身估计这些极限分布。由于经验分位函数是阶梯函数，不能直接对它求导并套用原总体的光滑性；本章采用独立均匀分位函数与经验分位函数的精确复合表示，证明复合中额外的随机误差在适当的重抽样规模下消失，从而得到完整的条件桥过程极限。

## 97.1 重抽样的精确分位复合

设 $\mu$ 满足第95章假设：支撑于有限区间 $[a,b]$，在该区间内有连续密度 $f$ 且 $f\ge c>0$。记总体分位函数 $Q=F^{-1}$，原样本经验分位函数 $Q_n$，并约定闭区间端点的版本 $Q_n(0)=a$（积分结果不依赖此单点值）。

给定经验样本，取独立于原样本的均匀随机变量 $V_1,\ldots,V_m$，并令 $X_i^*=Q_n(V_i)$。因为对任意原样本排序值，$Q_n$ 在对应长度 $1/n$ 的百分位区间上取该值，这等价于对经验分布独立有放回抽样。记 $S_m$ 为这 $m$ 个均匀变量的经验分位函数，取 $S_m(0)=0$。由于 $Q_n$ 非减，排序在复合下保持（允许重合），故重抽样分位函数满足精确恒等式

$$
Q_{n,m}^*(u)=Q_n(S_m(u)),\qquad 0\le u\le1.
$$

在端点零处选取与之匹配的版本。这一复合关系实际上可用于任意原样本，包括含有重合值的经验分布。

以

$$
H_n(u)=\sqrt n(Q_n(u)-Q(u)),\qquad
V_m(u)=\sqrt m(Q(S_m(u))-Q(u))
$$

分别记原分位误差与独立总体分位误差。由直接代数展开，

$$
\boxed{
\sqrt m(Q_{n,m}^*-Q_n)
=V_m+\sqrt{\frac mn}\,(H_n\circ S_m-H_n).}
$$

第一项与原样本独立，且具有第95章的桥极限；第二项是原经验阶梯函数被随机百分位平移后的残余。要证明 Bootstrap 正确，只需严格控制这个残余。

## 97.2 阶梯过程的渐近统一连续性

第95章的指数间隔证明不仅给出 $L^p$ 过程收敛，还提供了连续近似。这里明确使用这一较强结论。

记 $Q_n^U$ 为原均匀样本的分位函数，在指数间隔表示的概率空间上，可取连续过程 $\widetilde H_n$，使

$$
\|H_n-\widetilde H_n\|_\infty\longrightarrow0\quad\text{依概率},
$$

且 $\widetilde H_n$ 在 $C[0,1]$ 中依分布趋向

$$
Z(u)=Q'(u)B(u)=B(u)/f(Q(u)).
$$

事实上先由第95.2节的归一化指数折线得到连续桥过程，再乘连续函数 $Q'$，使用第95.3节的均匀 Taylor 余项与阶梯折线之间的最大间隔误差。原数据上并不必须实际构造这些指数变量；因为 $\|H_n\|_\infty$ 与下面的模估计只依赖 $H_n$ 的分布，所以可在具有相同分布的表示空间证明。

定义任意有界路径的连续模

$$
\omega(h,\delta)=\sup_{\substack{u,v\in[0,1]\\ |u-v|\le\delta}}|h(u)-h(v)|.
$$

由三角不等式，

$$
\omega(H_n,\delta)\le
2\|H_n-\widetilde H_n\|_\infty+\omega(\widetilde H_n,\delta).
$$

由于连续过程分布在 $C[0,1]$ 紧，Arzelà–Ascoli 说明高概率紧子集上的连续模随 $\delta\downarrow0$ 一致趋零。于是对每个 $\eta>0$，

$$
\lim_{\delta\downarrow0}\limsup_{n\to\infty}
\mathbb P(\omega(H_n,\delta)>\eta)=0.
$$

这叫渐近统一连续性，不意味着每个有限样本的阶梯分位函数本身连续。

又第95章对均匀总体给 $\|S_m-\mathrm{id}\|_\infty\to0$ 依概率。固定 $\delta>0$，

$$
\mathbb P(\|H_n\circ S_m-H_n\|_\infty>\eta)
\le\mathbb P(\|S_m-\mathrm{id}\|_\infty>\delta)+
\mathbb P(\omega(H_n,\delta)>\eta).
$$

在 $n,m\to\infty$ 时先令样本规模趋于无穷，再令 $\delta\downarrow0$，得到复合残余的一致范数趋零依概率。如果额外 $m/n$ 有界，那么乘 $\sqrt{m/n}$ 后仍趋零。故由第97.1节

$$
\left\|\sqrt m(Q_{n,m}^*-Q_n)-V_m\right\|_\infty\to0
\quad\text{依概率}.
$$

所有这些路径范数可用样本的有限阶梯结构及连续函数的可数稠密评估确定，因而对应随机变量均可测；无需将阶梯路径直接视作非可分 $L^\infty$ 中的弱收敛对象。

## 97.3 条件分布的一致性

固定 $1\le p<\infty$，取可分空间 $L^p(0,1)$，记有界 Lipschitz 距离

$$
d_{\rm BL}(\mathcal L(X),\mathcal L(Y))=
\sup_{\|g\|_\infty\le1,\ \operatorname{Lip}(g)\le1}
|\mathbb E g(X)-\mathbb E g(Y)|.
$$

它度量该可分 Banach 空间的弱收敛。记 $\mathcal L_*$ 和 $\mathbb E_*$ 为给定原样本的重抽样分布和期望。令 $U_{n,m}^*=\sqrt m(Q_{n,m}^*-Q_n)$。由于 $V_m$ 仅依赖独立重抽样均匀变量，其条件律就是无条件律。对于每个测试函数 $g$，

$$
|\mathbb E_*g(U_{n,m}^*)-\mathbb Eg(V_m)|
\le\mathbb E_*\min(2,\|U_{n,m}^*-V_m\|_p).
$$

右侧不依赖 $g$，可以取上确界。由上一节残余趋零依概率，截断后无条件期望趋零；条件期望故也趋零依概率（Markov）。另一方面，由第95章 $V_m\Rightarrow Z$ 于 $L^p$，所以确定性距离 $d_{\rm BL}(\mathcal L(V_m),\mathcal L(Z))\to0$。三角不等式给出所需结论。

**定理（Bootstrap 分位桥）。** 若 $n,m\to\infty$ 且 $m/n$ 有界，则

$$
\boxed{
d_{\rm BL}\big(\mathcal L_*(\sqrt m(Q_{n,m}^*-Q_n)),
\mathcal L(B/f(Q))\big)\to0
\quad\text{依概率}.}
$$

该定理同时允许普通重抽样 $m=n$ 和小样本重抽样 $m/n\to0$。它直接处理经验分位的离散性，而不是不当地假设经验分布具有一个光滑密度。

## 97.4 联合过程与相互独立的桥

由原样本与重抽样均匀变量独立，$(H_n,V_m)$ 在 $L^p\times L^p$ 中联合趋于 $(Z,Z')$，其中 $Z'$ 为独立同分布副本。这可由独立性、边际紧性和乘积测试函数的期望分解证明。第97.2节给 $U_{n,m}^*-V_m\to0$ 依概率，因此

$$
(H_n,U_{n,m}^*)\Rightarrow (Z,Z').
$$

特别当 $m/n\to\rho\in[0,\infty)$ 时，精确分解

$$
\sqrt m(Q_{n,m}^*-Q)=\sqrt{m/n}\,H_n+U_{n,m}^*
$$

推出该过程无条件趋于 $\sqrt\rho Z+Z'$。其分布恰为 $\sqrt{1+\rho}\,Z$，因为两个桥独立、中心高斯，协方差相加；但联合分布中的两个误差项保持独立副本结构。对于中心化统计量，需要这份联合信息，而不仅是单一边际。

## 97.5 有限阶矩的条件控制

第95.4节已给出 $H_n,V_m$ 一致范数的全部有限正阶矩统一上界。又

$$
\sqrt{m/n}\|H_n\circ S_m-H_n\|_\infty
\le2\sqrt{m/n}\|H_n\|_\infty.
$$

故若 $m/n$ 有界，$U_{n,m}^*$ 的一致范数也具有任意有限正阶矩统一上界。这可用于条件矩收敛。具体对任意 $r>0$，取 $s>r$。由条件律收敛，$\mathbb E_*(\|U_{n,m}^*\|_p^r\wedge K)$ 趋于 $\mathbb E(\|Z\|_p^r\wedge K)$ 依概率（该截断范数函数是有界连续；亦可在紧区间上 Lipschitz 逼近）。尾项的无条件期望用更高阶矩界控制：

$$
\mathbb E\mathbb E_*\big[\|U_{n,m}^*\|_p^r
\mathbf1_{\{\|U_{n,m}^*\|_p^r>K\}}\big]\le C_sK^{-(s-r)/r}.
$$

由 Markov，再令 $K\to\infty$，可知尾项依概率任意小。极限变量尾项同样可积，故

$$
\mathbb E_*\|U_{n,m}^*\|_p^r\to\mathbb E\|Z\|_p^r
\quad\text{依概率}.
$$

这说明在平滑紧支撑假设下，不仅条件分布正确，其范数的条件矩也可以一致估计。

## 习题

<div data-mb-exercise="ch97-ex01">

证明 $Q_{n,m}^*=Q_n\circ S_m$ 的精确表示，并从中推导中心化误差的两项分解。关系在存在重合样本点时仍成立吗？

</div>
<div data-mb-exercise="ch97-ex02">

证明渐近统一连续性估计，并由此导出随机百分位复合残余的一致范数趋零。明确哪一步要求 $m/n$ 有界。

</div>
<div data-mb-exercise="ch97-ex03">

用有界 Lipschitz 距离和条件期望证明 Bootstrap 分位桥极限，解释为何仅有残余的无条件依概率收敛就足够。

</div>
<div data-mb-exercise="ch97-ex04">

当 $m/n\to\rho$，证明联合过程极限及未中心化重抽样误差趋于 $\sqrt\rho Z+Z'$，并计算其协方差。

</div>
<div data-mb-exercise="ch97-ex05">

若总体为 $[0,1]$ 均匀分布，求条件矩 $\mathbb E_*[mW_2(\mu_{n,m}^*,\mu_n)^2]$ 的极限，并严格说明更高阶矩控制如何保证条件一致可积。

</div>

[本章习题解答](SOLUTIONS.md#第九十七章)
