# 第十六章　固定费米子总数后，少数能级还能当成独立的吗

能级各自最多占一个费米子。在巨正则系综中，有限组单粒子能级的占据是独立的；固定粒子总数后，它们显然不能再全部独立。但如果只看几个能级，其余能级可以承担总数约束，局部独立近似就会回来。定量判断这一步需要的是一个整数格点的概率，不只是总数的中心极限定理。

## 16.1 用任意逸度改权，再固定总数

对 $m$ 个单粒子能级，记 $w_j=e^{-\beta E_j}>0$。局部占据 $n_j\in\{0,1\}$；正则系综固定 $\sum_j n_j=N$，配置权重为 $\prod_j w_j^{n_j}$。对任意 $\zeta>0$，令独立变量 $Y_j$ 为成功率
$$
p_j=\frac{\zeta w_j}{1+\zeta w_j}
$$
的 Bernoulli 变量，记 $S=\sum_{j=1}^mY_j$。其配置概率为 $\zeta^S\prod_j w_j^{Y_j}/\prod_j(1+\zeta w_j)$；因此给定 $S=N$，共同因子抵消，留下的正是正则系综。若 $0<N<m$，可选唯一 $\zeta$ 使 $\sum_j p_j=N$，因为这组和是从零严格增到 $m$ 的连续函数。下面都用这一逸度。写 $V=\sum_jp_j(1-p_j)$，它在不同尺寸时可变，也不要求每个 $p_j$ 都离零、一有固定距离。

## 16.2 为什么需要格点上的正态近似

记 $\varphi(u)=(2\pi)^{-1/2}e^{-u^2/2}$。

**引理 16.1（独立 Bernoulli 和的局部极限定理）。** 对一列独立 Bernoulli 数组，设 $S$ 为每组之和、$\mu=\mathbb ES$、$V=\operatorname{Var}S$。若 $V\to\infty$，则
$$
\sup_{k\in\mathbb Z}
\left|\sqrt V\,\Pr(S=k)-\varphi\!\left(\frac{k-\mu}{\sqrt V}\right)\right|\longrightarrow0 .
\tag{16.1}
$$

**证明。** 设单项中心化变量 $X_j=Y_j-p_j$，方差 $v_j$。由于 $|X_j|\le1$，有 $\mathbb E|X_j|^3\le v_j$。对充分小的实 $\theta$，Taylor 展开指数、再取在一附近的对数，得到
$$
\log\mathbb E e^{i\theta X_j}=-v_j\theta^2/2+O(v_j|\theta|^3),
$$
其中常数不依赖于 $p_j$；取对数新增的平方误差不超过 $O(v_j^2\theta^4)$，可吸收到所写余项。取 $\theta=t/\sqrt V$ 并对各项相加，固定 $t$ 时归一化和的特征函数趋于 $e^{-t^2/2}$。另一方面，单项模长的平方等于 $1-4v_j\sin^2(\theta/2)$，故整体模长在 $|\theta|\le\pi$ 时至多为
$$
\exp[-2V\sin^2(\theta/2)]\le\exp[-2V\theta^2/\pi^2].
$$
整数反演公式用 $\theta\in[-\pi,\pi]$；令 $t=\theta\sqrt V$，在积分区间外将归一化特征函数延拓为零。它与 $e^{-t^2/2}$ 的差由可积函数支配，因而在 $L^1$ 中趋零。对比 Fourier 正态反演，积分里的相位 $e^{-it(k-\mu)/\sqrt V}$ 的绝对值始终为一，故误差界对所有整数 $k$ 一致。

## 16.3 一个固定小块的条件分布

取一组能级 $A$，写 $S_A=\sum_{j\in A}Y_j$、$S_B=\sum_{j\notin A}Y_j$。对块内的任一配置 $y$，其占据数记为 $s_y$，独立性给出
$$
\Pr(Y_A=y\mid S=N)=
\Pr(Y_A=y)\frac{\Pr(S_B=N-s_y)}{\Pr(S=N)} .
\tag{16.2}
$$
若 $|A|=o(\sqrt V)$ 且 $V\to\infty$，则 $V_B=\operatorname{Var}S_B$ 满足 $V_B/V\to1$，因为每项方差至多 $1/4$。$N-s_y-\mathbb ES_B=\mathbb ES_A-s_y$ 的绝对值至多 $|A|$。故引理（16.1）使上式里的比值对 $y$ 一致趋一，条件块分布与独立块分布的总变差距离趋零。这里可从 $m$ 中不断更换所看的能级，不必固定它们的编号。单凭整组总数的弱中心极限定理，不能得到这样的逐格概率比。

还有一个配分函数计算。设 $Z_{m,N}$ 是 $\prod_j(1+w_j z)$ 中 $z^N$ 的系数，则
$$
Z_{m,N}=\zeta^{-N}\prod_j(1+\zeta w_j)\Pr(S=N)
\ \sim\ \frac{\zeta^{-N}\prod_j(1+\zeta w_j)}{\sqrt{2\pi V}} .
\tag{16.3}
$$
最后一步同样需要点概率；逸度的选择使这个点恰落在总数均值上。

## 习题

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 三个能级的权为 $w_1,w_2,w_3$，正则系综固定 $N=1$。求各能级被占的概率和前两个占据的协方差，检查结果确实不依赖用于改权的逸度。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 若全部 $w_j=w$，且 $N/m\to\rho\in(0,1)$，写出所选逸度、$V$ 和（16.3）的预因子，并用 Stirling 公式核对 $Z_{m,N}=\binom mN w^N$ 的渐近式。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 若全部 $p_j=N/m$、$N=\lfloor m^{2/3}\rfloor$，证明没有一个占据概率离零有固定距离，但固定小块的条件独立近似仍成立。改成 $N=1$ 后，说明格点正态近似的哪一部分不再成立。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 在所有能级同权时，计算固定总数之后两个不同占据变量的精确协方差。它如何与固定小块总变差趋零的结论相容？

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 用引理（16.1）证明当 $|A|=o(\sqrt V)$ 时，（16.2）中的比值对所有块内配置一致趋于一。再从比值推导具体的总变差上界。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
