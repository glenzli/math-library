# 第二十五章　很小的跳也会累积，为什么要先扣掉它们的平均

上一章的 Pareto 指数小于一，极值表底部虽然密，却可以把每个小突发的量直接加进总量。若指数到了一以上，同样做法会把无穷多小点的常规累积也灌进标准化总量。继续沿用这张极值表时，必须先把这些小点的平均量扣除，再留下它们真正的波动。峰值本身不用作这个调整；因此合适的中心化要同时解释累计量与峰值各自用了什么刻度。

## 25.1 小点的平均发散，中心化后方差反而可控

仍记 $X_i$ 为独立同分布 Pareto，$a_n=n^{1/\alpha}$，$S_n=\sum_{i=1}^nX_i$，$M_n=\max_{i\le n}X_i$；本章设 $1\le\alpha<2$。高度强度仍为 $\nu(dx)=\alpha x^{-\alpha-1}dx$。记 $J_i$ 为上一章同一构造的泊松高度，$M=\max_iJ_i$。大于一的那些跳可以直接相加，因为相应的点只有有限多个；真正的困难发生在靠近零的点。对 $\varepsilon\in(0,1)$，
$$
\mathbb E\sum_{\varepsilon<J_i\le1}J_i=\int_\varepsilon^1x\,\nu(dx)
\ \longrightarrow\infty ,
\qquad
\operatorname{Var}\!\left(\sum_{\varepsilon<J_i\le1}J_i\right)
=\int_\varepsilon^1 x^2\nu(dx)\le\frac{\alpha}{2-\alpha}.
$$
这些矩由有限强度下的 Poisson 条件和得到。平均发散而方差有界，给出该非负和趋于无穷的概率收敛；它沿下降的截断单调增加，因此几乎处处也必发散。

对小点扣掉确定的平均，令
$$
L=\lim_{\varepsilon\downarrow0}\left\{\sum_{\varepsilon<J_i\le1}J_i-
                         \int_\varepsilon^1x\,\nu(dx)\right\}+\sum_{J_i>1}J_i ,
$$
其中括号里取 $L^2$ 极限。确切地说，两个下端不同的括号之差是中间点带的中心化和，方差为该带上的二次积分，所以是 $L^2$ Cauchy。后面有限个大点的和几乎处处有限；没有声称整个 $L$ 有二阶矩。这个做法称为对小跳补偿。

## 25.2 样本中心要与极限中的补偿约定匹配

记 $Y_{n,i}=X_i/a_n$，$\ell_n=a_n^{-1}$，取
$$
b_n=n\,\mathbb E[Y_{n,1}{\bf1}_{Y_{n,1}\le1}]
   =\int_{\ell_n}^1 x\,\nu(dx),\qquad W_n=S_n/a_n-b_n.
$$
它不是任意的平移：$b_n$ 正是样本在归一化阈值一以下所贡献的平均。若 $\alpha=1$，则 $b_n=\log n$。若 $1<\alpha<2$，则 $b_n=\alpha(n^{1-1/\alpha}-1)/(\alpha-1)$，比 $n\,\mathbb EX_1/a_n$ 少常数 $\alpha/(\alpha-1)$。因此要说明所谓“稳定总和”居何处，须先说采用的是截断中心、全均值中心，还是另一个等价平移。

**定理 25.1（补偿和与最大值的联合极限）。** $(W_n,M_n/a_n)\Rightarrow(L,M)$，且对 $t\in\mathbb R$、$m>0$，
$$
\mathbb E[e^{itL};M\le m]=
\exp\left[-m^{-\alpha}+
\int_0^\infty\left\{{\bf1}_{x\le m}(e^{itx}-1)-itx{\bf1}_{x\le1}\right\}\nu(dx)\right].
$$

**证明。** 先算极限点表：禁止 $(m,\infty)$ 有点给出 $\exp(-m^{-\alpha})$。给定该事件，剩余的小点保持其泊松规律；补偿减去的积分仍以一为上限，而不能改到 $m$。在 $\varepsilon$ 以上按有限强度的 Poisson 点数计算条件特征函数，再让 $\varepsilon\downarrow0$。靠近零时，括号中两项同时存在，合在一起是 $O(x^2)$，故绝对可积；区间远离零处也没有问题。这给所写变换。

再看有限样本。对固定 $m$ 和足够大 $n$，令
$$
q_n=-m^{-\alpha}+\int_{\ell_n}^m(e^{itx}-1)\nu(dx).
$$
由精确 Pareto 密度，有限样本联合变换是 $e^{-itb_n}(1+q_n/n)^n$。由 $|e^{itx}-1|\le |t|x$ 在小 $x$ 处控制，$q_n$ 至多为 $O(1+b_n)$。因 $\alpha<2$，上面的两种 $b_n$ 都满足 $b_n=o(\sqrt n)$，因而 $n\log(1+q_n/n)=q_n+o(1)$，这里用在一附近解析的对数。用 $-it b_n$ 抵消小点的一次项后，余式趋于所写指数。取 $t=0$ 知不超越概率收敛到正的 $\exp(-m^{-\alpha})$。把联合变换分别除以不超越概率，由特征函数连续性定理得到各个 $m$ 下的条件收敛，再利用 $M$ 无原子，像上一章一样得到联合弱收敛。 $\square$

例如 $m<1$ 时，一段本应补偿的区间 $(m,1]$ 在条件 $M\le m$ 下完全没有点，但确定补偿不能省略。这段使条件中心向负方向移，正是联合特征式里保留 $-itx{\bf1}_{x\le1}$ 的理由。

## 25.3 如何从有界峰值条件读出累计量的均值

**推论 25.2（给定不超越的矩）。** 对任意 $m>0$，采用有向积分约定，有
$$
\mathbb E[L\mid M\le m]=\int_1^m x\,\nu(dx),\qquad
\operatorname{Var}(L\mid M\le m)=\int_0^m x^2\nu(dx)=\frac{\alpha}{2-\alpha}m^{2-\alpha}.
$$

**证明。** 对 $0<\varepsilon<\min(1,m)$，只加高度在 $(\varepsilon,m]$ 的点，其条件均值是 $\int_\varepsilon^m x\,\nu(dx)$，条件方差是 $\int_\varepsilon^m x^2\nu(dx)$。减去的仍是 $\int_\varepsilon^1x\,\nu(dx)$，所以均值为所写的有向积分，方差不变。靠近零的中心化带仍按同一二次积分收敛，使各矩在条件下有极限。 $\square$

因此 $m<1$ 时虽然每个随机跳量都为正，条件均值却为负：讨论的是扣掉基准以后的波动，而不是说水量出现了负值。改变 $m$ 会改变这些条件矩；只知稳定边际与 Fréchet 边际，不能把两者拼成独立分布。

## 25.4 临界指数的一次平移无法省略

令 $m\to\infty$，定理给出 $L$ 的边际特征指数 $\psi(t)=\int_0^\infty(e^{itx}-1-itx{\bf1}_{x\le1})\nu(dx)$。对 $1<\alpha<2$，用全均值中心后得到 $L-\alpha/(\alpha-1)$。它的特征指数是将一次补偿扩展到整个正轴所得的 $\int_0^\infty(e^{itx}-1-itx)\nu(dx)$，因为远端的一次项此时可积。换元 $x\mapsto ax$ 使这个指数对 $a>0$ 按 $a^\alpha$ 缩放，从而验证严格稳定性。对 $\alpha=1$，远端的一次补偿不可积，不可用这一步；更改尺度会多出一个有对数的平移，见练习 25.4。这就解释为什么临界样本既不能用全均值中心，也不能直接照抄正稳定无中心的缩放。一般正则变差下的部分和与极端点处理，可读 [Resnick 的点过程原文](https://doi.org/10.2307/1427239)；本章的证明特意只用精确 Pareto 密度。

## 习题

[查看本章题解](SOLUTIONS.md#第二十五章)

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 设 $\alpha=3/2$。逐步计算 $b_n$ 与全均值中心，写出通常均值中心下的联合极限，并明确平移方向。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** 取 $\alpha=1$，计算 $\Pr(M\le1/2)$ 以及给定该事件时 $L$ 的均值和方差。若误把补偿积分的上限也改成 $1/2$，均值会被算成多少？

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 当 $\alpha=3/2$ 时，只用大于 $\varepsilon<1$ 的泊松点构造截断近似 $L_\varepsilon$，保留相应的确定补偿。求 $L-L_\varepsilon$ 的均值和方差。要使误差大于 $0.1$ 的概率至多 $0.05$，给出 Chebyshev 不等式保证的一个步长上限。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 对 $\alpha=1$ 的特征指数 $\psi$，推出 $\psi(at)$ 与 $a\psi(t)$ 的关系。若 $L_1,\ldots,L_k$ 独立同分布为 $L$，把它们的和写成一个缩放并平移后的 $L$ 的分布。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 取 $\alpha=3/2$，比较给定 $M\le1$ 和 $M\le4$ 时，全均值中心极限的条件均值与方差。仅凭这组数能否排除它与 $M$ 独立？

</div>
