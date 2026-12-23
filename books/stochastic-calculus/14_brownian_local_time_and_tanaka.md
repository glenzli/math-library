# 第十四章　布朗路径在一个点不逗留，局部时又在数什么

画一条布朗轨迹，它可能反复穿过某条高度线。恰好在线上的时刻总长度却是零，所以不能直接拿停留时间衡量访问频度。改看这条线两侧一条很窄的带子，用带内时间除以带宽，就会得到有量纲的局部密度。本章从平滑绝对值入手，把这份密度构造成时间上连续的过程，并说明为什么伊藤公式到了折角，多出的项不是普通时间积分。

## 14.1 把折角放宽，再恢复成一点

令 $B_t=x+W_t$，其中 $W$ 是从零起步的标准布朗运动。取偶的非负光滑密度 $\rho$，支撑在 $[-1,1]$，记
$$
\rho_\epsilon(y)=\epsilon^{-1}\rho(y/\epsilon),\qquad
\varphi_\epsilon(y)=\int |y-z|\rho_\epsilon(z)\,dz.
$$
这里 $\varphi_\epsilon''=2\rho_\epsilon$，$\varphi_\epsilon'$ 的绝对值不超过一，在 $|y|>\epsilon$ 时等于 $\operatorname{sgn}(y)$，而 $\bigl|\varphi_\epsilon(y)-|y|\bigr|\le\epsilon$。约定 $\operatorname{sgn}(0)=0$。对 $\varphi_\epsilon(B_t-a)$ 使用[第七章的伊藤公式](07_ito_formula_for_continuous_ito_processes.md)，得到
$$
\int_0^t \rho_\epsilon(B_s-a)\,ds
=\varphi_\epsilon(B_t-a)-\varphi_\epsilon(x-a)
-\int_0^t\varphi_\epsilon'(B_s-a)\,dW_s.
$$

**定理 14.1（布朗局部时与 Tanaka 公式）。** 固定 $a$，左边在任一有限时段上一致于时间地依概率收敛到连续过程 $L_t^a$，且
$$
|B_t-a|=|x-a|+\int_0^t\operatorname{sgn}(B_s-a)\,dW_s+L_t^a.
$$
$L_0^a=0$，$L^a$ 不减，只在 $B_t=a$ 的时刻增加。这里采用对称局部时的归一化。

**证明。** 绝对值两项的一致误差至多 $2\epsilon$。两种伊藤被积函数的差不超过 $2$，并且只可能在 $|B_s-a|\le\epsilon$ 非零。对任意 $T>0$，利用 $B_s$ 在 $s>0$ 的正态密度上界，
$$
\int_0^T P(|B_s-a|\le\epsilon)\,ds
\le \int_0^T\frac{2\epsilon}{\sqrt{2\pi s}}\,ds.
$$
伊藤等距加 Doob 平方最大不等式，给出积分过程的最大平方误差至多为右边的 $16$ 倍。故事实上有有限时段上一致的平方均值收敛，误差界对水平 $a$ 一致。用右式定义连续极限；取适当子列，在每个固定时间窗上一致几乎处处收敛。不减性从左式传给极限。若某段闭区间上轨迹与 $a$ 的距离有正下界，则对小 $\epsilon$，左式在此区间保持常数；故极限的增量测度集中在 $\{t:B_t=a\}$。$\square$

固定高度 $a$ 的实际占据时间 $\int_0^t\mathbf1_{\{B_s=a\}}ds$ 却是零：对 $s>0$，单点概率为零，Tonelli 定理给出期望为零的非负变量。局部时是带内时间的密度极限，不是用秒表直量的单点停留时长。

## 14.2 用局部时还原整段占据时间

取同一列 $\epsilon_m=2^{-m}$，误差平方和在任一固定时间窗有限，故对每个固定 $a$，平滑过程沿此列几乎处处一致收敛。可把 $(a,t)$ 的局部时版本取成该逐路径一致极限；未收敛处定义为零。这是联合可测的，因为每个平滑近似联合可测，一致收敛可用有理时刻和整数时间窗检查。它不声称现在已经证明了同时对所有水平的连续性。

**定理 14.2（占据密度）。** 对任意固定的连续紧支撑函数 $f$，几乎处处对所有 $t\ge0$ 有
$$
\int_{\mathbb R} f(a)L_t^a\,da=\int_0^t f(B_s)\,ds.
$$

**证明。** 先用平滑近似换掉 $L_t^a$，对 $a,s$ 换序，得到右边中把 $f$ 改为卷积 $f*\rho_\epsilon$ 的积分。该卷积一致趋于 $f$，因此时间积分在有限窗内一致收敛。另一方面，在 $f$ 的紧支撑上沿水平积分，再用定理 14.1 对水平一致的平方均值界，得到左边的平滑近似一致于时间地在一阶均值下收敛到所列左式。比较两个极限，得有限窗上路径恒等。最后取整数时间窗的可数交集。$\square$

期望也能直接读出：设 $p_s(y)=(2\pi s)^{-1/2}\exp(-y^2/(2s))$，在上节的平滑积分里取期望，密度上界对时间可积，便有 $\mathbb E L_t^a=\int_0^t p_s(a-x)\,ds$。例如从零起步时 $\mathbb E L_t^0=\sqrt{2t/\pi}$。局部时一般理论见 [Le Gall 的随机微积分教材](https://link.springer.com/book/10.1007/978-3-319-31089-3) 的 Local Times 章。

## 习题

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 从零起步，分别求 $L_t^0$ 的期望和布朗实际位于零的总时间的期望。解释这两个答案为什么没有矛盾。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 从零起步，求 $\mathbb E L_1^1$，用标准正态密度 $\phi$ 与分布函数 $\Phi$ 表示。可从 Tanaka 公式中的绝对值出发。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 推出 $(B_t-a)^+$ 的 Tanaka 公式。为什么随机积分可写成 $\int_0^t\mathbf1_{\{B_s>a\}}\,dW_s$，而不需要在 $B_s=a$ 处另加一项？

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 令 $X_t=\sigma W_t$，其中 $\sigma>0$。用 $\int_0^t\rho_\epsilon(X_s-\sigma a)\,d\langle X\rangle_s$ 来定义 $X$ 在 $\sigma a$ 处的局部时。证明它等于 $\sigma L_t^a(W)$。若用 $ds$ 而非 $d\langle X\rangle_s$ 呢？

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 固定 $a<b$，用连续紧支撑的测试函数推出 $\int_a^b L_t^y\,dy=\int_0^t\mathbf1_{\{a<B_s<b\}}\,ds$。进一步证明在上述版本下 $\int_{\mathbb R}L_t^y\,dy=t$。

</div>

[查看本章题解](SOLUTIONS.md#第十四章)
