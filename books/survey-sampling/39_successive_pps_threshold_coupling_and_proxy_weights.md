# 第三十九章　不放回样本的最后响钟，何时接近一条确定的纳入阈值

逐次按权重抽固定数量的人，最后一项被选中的时刻是随机的，这正是不同单位入样相互牵连的根源。若总体很大而权重没有特别极端的项，可以用一条确定时刻近似这条随机门槛。本章证明这种近似对固定数量的纳入指标怎样成立，又说明为何不能把整套抽样设计当成独立 Bernoulli。

## 39.1 理论时刻使期望纳入量正好等于样本量

沿第 38 章，令 $T_i\sim \operatorname{Exp}(w_i)$ 独立。在一列总体中假定 $0<a\le w_i\le b<\infty$，且 $k/N$ 留在远离零和一的一段固定闭区间中。记

$$
 C_N(t)=\#\{i:T_i\le t\},\qquad M_N(t)=\sum_i(1-e^{-w_it}).
$$

$M_N(t)$ 连续严格递增，从零增到 $N$，故唯一存在 $\tau_N>0$ 使 $M_N(\tau_N)=k$。这个确定阈值满足

$$
 \frac{-\log(1-k/N)}{b}\le\tau_N\le
 \frac{-\log(1-k/N)}{a}.
 \tag{39.1}
$$

令实际门槛为 $T_{(k)}$，取 $I_i=\mathbf1_{\{T_i\le T_{(k)}\}}$；再用同一时钟定义 $J_i=\mathbf1_{\{T_i\le\tau_N\}}$。后者才是一组独立 Bernoulli，成功率 $\widetilde\pi_i=1-e^{-w_i\tau_N}$。

**定理 39.1（门槛集中与局部纳入近似）。** 存在常数 $\delta_0,\kappa>0$，只依赖权重上下界和样本比例区间，使对所有 $0<\delta\le\delta_0$，

$$
 P(|T_{(k)}-\tau_N|>\delta)\le2e^{-2N\kappa^2\delta^2}.
 \tag{39.2}
$$

对任意预先选定的 $r$ 个单位，其实际纳入向量与独立近似向量的总变差不超过 $2rb\delta+2e^{-2N\kappa^2\delta^2}$。

**证明。** （39.1）把 $\tau_N$ 放进统一的正有界区间；选同一上下扩张半径 $\delta_0$ 使左端仍为正。该邻域中
$M_N'(t)=\sum_iw_i e^{-w_it}\ge N\kappa$，
因为每一项都不小于 $a e^{-b t_{\max}}$。若第 $k$ 个时钟比 $\tau_N+\delta$ 还晚，则该确定时刻的计数小于 $k$，至少低于期望 $N\kappa\delta$；下端的异常同样要求计数偏高。对独立 Bernoulli 的和使用 Hoeffding 界，给（39.2）。在门槛误差不超过 $\delta$ 时，任一 $I_i\ne J_i$ 都要求 $T_i$ 落在以 $\tau_N$ 为中心、长度 $2\delta$ 的区间，指数密度上界 $b$ 给概率不超过 $2b\delta$。对 $r$ 项取并集并加上门槛误差事件，再用耦合界即得局部结论。

例如取 $\delta=L\sqrt{\log N/N}$、选固定且足够大的 $L$，便得固定维的纳入概率一致逼近。这个结论只逐个处理固定有限多个位置；并非整个纳入向量同时与独立模型相同。

## 39.2 同时看全体，样本量本来就不一样

实际 $I$ 的总数恰为 $k$，而独立近似 $J$ 的总数随机。即使等权，$\sum_iJ_i\sim\operatorname{Binomial}(N,k/N)$，其取恰好 $k$ 的概率是 $O(N^{-1/2})$（由 Stirling 公式，且样本比例远离两个端点）。因此整个向量分布的总变差反而至少为 $1-O(N^{-1/2})$：事件“样本量恰为 $k$”就能把两个设计几乎分开。局部相关看着很小，也不能直接用独立方差公式给固定样本量设计做误差条。

同一时钟耦合却给了有用的和式控制。两套纳入集合是嵌套的，一旦知道哪个门槛较大，就知道多纳入的都是哪边。因此差异单位的总数恰为

$$
 \sum_i|I_i-J_i|=|C_N(\tau_N)-k|.
 \tag{39.3}
$$

右侧的均方不超过 $N/4$，因为独立近似的期望数恰为 $k$，方差是 Bernoulli 方差的和。它说明平均型估计可以稳定，而无需声称整套设计接近独立。

## 39.3 近似纳入权重可以估均值，不自动给设计无偏

设总体值 $|y_i|\le A$，总体均值 $\mu_N=N^{-1}\sum_i y_i$。考虑用真实样本和近似纳入权重计算

$$
 \widetilde\mu_I=\frac1N\sum_i\frac{I_i y_i}{\widetilde\pi_i},
 \qquad
 \widetilde\mu_J=\frac1N\sum_i\frac{J_i y_i}{\widetilde\pi_i}.
$$

由（39.1）及权重下界，所有 $\widetilde\pi_i$ 有固定正下界 $\eta$。$\widetilde\mu_J$ 是独立设计的无偏均值估计且方差至多 $A^2/(N\eta)$。另一方面，（39.3）给
$|\widetilde\mu_I-\widetilde\mu_J|\le A|C_N(\tau_N)-k|/(N\eta)$，
其 $L^2$ 范数至多 $A/(2\eta\sqrt N)$。故 $\widetilde\mu_I$ 对 $\mu_N$ 的均方根误差为 $O(N^{-1/2})$。这是一条在给定有界条件下的设计误差上界；若要求精确无偏，仍应以真实 $\pi_i$ 作分母。近似门槛不提供成对纳入概率的精确误差或方差估计。

## 习题

[查看本章题解](SOLUTIONS.md#第三十九章)

<div data-mb-exercise="ch39-ex01">

**练习 39.1（用两端权重夹住阈值）。** 只用 $a\le w_i\le b$，推导（39.1）。假如 $k/N\in[f_-,f_+]$ 且 $0<f_-<f_+<1$，给出一个统一的 $\delta_0$ 与 $\kappa$ 选择。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2（把局部误差变成级数）。** 若只关心某两项同时入样，选择一次合理的 $\delta_N$，用定理 39.1 界住 $|\pi_{ij}-\widetilde\pi_i\widetilde\pi_j|$。为什么这一项的近似不足以估计总量的整个设计方差？

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3（只看样本量就几乎能分辨）。** 等权且 $N$ 偶数、$k=N/2$。用 Stirling 公式求独立近似选到恰好 $k$ 项的概率量级，再写出两个完整指标向量的总变差下界。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4（切到同一时刻的剩余误差）。** 证明同一组时钟耦合下 $E(\sum_i|I_i-J_i|)^2=\sum_i\widetilde\pi_i(1-\widetilde\pi_i)$，据此复算 $\widetilde\mu_I-\widetilde\mu_J$ 的均方根上界。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5（两种权重，不是简单乘权重）。** 假定一半单位权重为一，另一半为二，$k/N=5/8$。求 $\tau_N$ 与两组的近似纳入概率。比较把抽样比例直接按权重均值归一化后的结果。

</div>
