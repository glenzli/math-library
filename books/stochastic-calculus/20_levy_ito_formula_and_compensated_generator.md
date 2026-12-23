# 第二十章　跳跃多到无法逐个列出，怎样给伊藤公式结账

在有限次跳跃的模型里，沿连续路径使用伊藤公式，再把每次跳前跳后的函数差加回去就够了。若每个有限时间段内有无穷多个小跳，直接对这些差求和可能根本没有绝对收敛；只补上几次看得见的大跳也会漏掉累积效应。本章的做法是先删去足够小的跳，保留有限公式，再分别控制漂移和随机积分的极限。关键不在于要求跳幅本身可以求和，而在于把一阶变化放进补偿项，使剩余漂移只按跳幅的平方收费。大跳则另走一笔账：即使它们的幅度没有均值，对有界函数而言每次造成的改变量依然有界。

## 指定同一套小跳补偿约定

沿用 [第十八章的构造](18_infinite_activity_levy_ito_construction.md)。设 $\nu$ 是 $\mathbb R\setminus\{0\}$ 上的 Lévy 测度，$\int(1\wedge z^2)\nu(dz)<\infty$。以 $N(ds,dz)$ 记强度 $ds\,\nu(dz)$ 的 Poisson 随机测度，$\widetilde N=N-ds\,\nu$ 表示补偿积分；$B$ 为独立的标准布朗运动。令
$$
X_t=x+bt+\sigma B_t+\int_0^t\int_{0<|z|\le1}z\,\widetilde N(ds,dz)
+\int_0^t\int_{|z|>1}z\,N(ds,dz) .
$$
小跳项在有限时域内按平方可积极限定义，最后一项是有限次大跳的原和，不假设 $\int_{|z|>1}|z|\,\nu(dz)<\infty$。记 $\mathcal C=\{f:f,f',f''\text{ 均有界且一致连续}\}$（经典二阶连续可微）。于是
$$
Lf(x)=bf'(x)+\frac{\sigma^2}{2}f''(x)+
\int_{\mathbb R\setminus\{0\}}
 \bigl[f(x+z)-f(x)-z f'(x)\mathbf1_{\{|z|\le1\}}\bigr]\,\nu(dz).
\tag{20.1}
$$
小跳被积函数的绝对值至多 $\|f''\|_\infty z^2/2$，其余至多 $2\|f\|_\infty$，所以这个算子对 $\mathcal C$ 确实有定义且值为有界一致连续函数。后一性质可先删去很小的跳，在其余有限测度上用一致连续性，再用同一个平方界使删掉的部分在全空间一致趋零。

**定理 20.1（无限活动跳跃下的伊藤公式）。** 对 $f\in\mathcal C$，
$$
\begin{aligned}
f(X_t)-f(X_0)
={}&\int_0^t Lf(X_{s-})\,ds
+\sigma\int_0^t f'(X_{s-})\,dB_s\\
&+\int_0^t\int_{\mathbb R\setminus\{0\}}
 \bigl[f(X_{s-}+z)-f(X_{s-})\bigr]\,\widetilde N(ds,dz).
\end{aligned}
\tag{20.2}
$$
后两项在任何有限时域内是真正的平方可积鞅，不需要假设 $X$ 自身平方可积。

**证明。** 令 $X^{(\epsilon)}$ 使用同一套噪声只保留 $|z|>\epsilon$ 的跳，$0<\epsilon<1$。对该有限活动过程使用 [第十七章的跳跃公式](17_finite_jump_ito_formula_and_generators.md)；大跳中把有界的函数差改写为补偿积分与漂移，不能把未必可积的原跳幅 $z$ 改写成大跳补偿。得到的是 (20.2) 的截断式。由补偿积分等距与 Doob 上界，
$$
\mathbb E\sup_{t\le T}|X_t-X_t^{(\epsilon)}|^2
\le 4T\int_{|z|\le\epsilon} z^2\,\nu(dz)\longrightarrow0.
$$
同一路径上的大跳与布朗项相消，所以这个差值有平方预算，不需要原过程有二阶矩。定义 $L_\epsilon$ 为 (20.1) 截断的算子；$\|L_\epsilon f-Lf\|_\infty$ 由删掉的小跳平方界趋零，且 $Lf$ 一致连续，所以时间积分在有限时域一致依概率收敛。布朗积分用 $|f'(u)-f'(v)|\le\|f''\|_\infty|u-v|$ 和等距收敛。若 $\Delta_z f(u)=f(u+z)-f(u)$，小跳满足
$$
|\Delta_z f(u)-\Delta_z f(v)|\le\|f''\|_\infty |z|\,|u-v|;
$$
大跳改用 $2\|f'\|_\infty|u-v|$。这使已经保留部分的补偿积分用同一差值预算收敛；被删部分用 $|\Delta_z f|\le\|f'\|_\infty |z|$ 控制。两类随机积分都是平方可积，Doob 界把终时的均方收敛推广到有限时间内一致依概率收敛。逐项通过极限即得 (20.2)，并可取标准的右连续有左极限版本使它对全部时刻同时成立。

## 生成元法则与漂移的计账单位

**推论 20.2（转移半群的强生成元）。** 令 $P_t f(x)=\mathbb E_x f(X_t)$。在有界一致连续函数空间的上确界范数下，$P_t$ 是强连续半群，$\mathcal C$ 包含于其生成元的定义域，且对 $f\in\mathcal C$，
$$
P_t f-f=\int_0^tP_sLf\,ds,\qquad
\lim_{t\downarrow0}\left\|\frac{P_tf-f}{t}-Lf\right\|_\infty=0.
\tag{20.3}
$$

**证明。** 独立平稳增量给半群性质，随机连续性给 $X_t-X_0$ 在 $t\downarrow0$ 时依概率趋零。给定一致连续 $f$，所以 $\sup_x|\mathbb E[f(x+X_t-X_0)-f(x)]|\to0$，例如按增量是否小于一个固定阈值劈开期望。对 (20.2) 取期望，鞅项为零，左极限与通常值在时间积分中无差别，得第一式；$Lf$ 有界一致连续，故 $P_sLf\to Lf$ 的一致收敛又给第二式。这不是对完整定义域的刻画。

截断点一可以换成 $a>0$。若在积分中改减 $z f'(x)\mathbf1_{\{|z|\le a\}}$，同时必须把漂移参数改成
$$
b_a=b+\int z\,(\mathbf1_{\{|z|\le a\}}-\mathbf1_{\{|z|\le1\}})\,\nu(dz).
\tag{20.4}
$$
积分只在远离零的有界环带上，因此有限；把两处改动都代入，算子不变。若只改一个地方，连对三角函数这类有界读数的瞬时期望都会改变。下一章用同一个算子处理 [稳定跳跃的分数热流](21_stable_generator_and_fractional_heat.md)，看幂律到底怎样出现在空间生成元上。

## 习题

<div data-mb-exercise="ch20-ex01">

设小跳密度为 $c|z|^{-1-\alpha}$（$0<|z|\le1,\ 0<\alpha<2$）。计算截去 $|z|\le\epsilon$ 后的路径均方上界和漂移误差上界中的 $\epsilon$ 次幂，分别说明两者的常数从何来。

</div>

<div data-mb-exercise="ch20-ex02">

若 $\nu$ 的大跳部分只有强度 $\lambda$ 的跳幅 $2$，小跳可任意但满足 Lévy 条件。将补偿阈值从 $1$ 改成 $2$，求新的 $b_2$；用 (20.1) 验证改写前后对任意 $f\in\mathcal C$ 相同。

</div>

<div data-mb-exercise="ch20-ex03">

取仅有正小跳的 $\nu(dz)=c z^{-1-\alpha}\mathbf1_{(0,1]}(z)\,dz$，$1<\alpha<2$，测试函数 $f(x)=\sin(ux)$，$u>0$。在 $x=0$ 比较未减一阶项与正确的小跳生成元积分的收敛性。

</div>

<div data-mb-exercise="ch20-ex04">

设大跳部分为 $\lambda\sum_{m=2}^\infty m^{-2}\delta_m$。说明大跳原幅度没有有限均值，但把 $f(x)=\cos x$ 代入 (20.2) 后，补偿的大跳积分仍为平方可积鞅，并给其时段 $[0,T]$ 上二阶矩的明确粗界。

</div>

<div data-mb-exercise="ch20-ex05">

仅由 (20.1)–(20.3) 对 $f(x)=e^{iux}$ 的实虚两部分作计算，得到 $X_t-X_0$ 的特征函数和 Lévy 指数。指出哪一项表示大跳不作线性补偿。

</div>

## 延伸阅读

[David Applebaum, *Lévy Processes and Stochastic Calculus*](https://doi.org/10.1017/CBO9780511809781) 给出 Lévy–Itô 分解、Poisson 积分与一般跳跃伊藤公式的系统处理。
