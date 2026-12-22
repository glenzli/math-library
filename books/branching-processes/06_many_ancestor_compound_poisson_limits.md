# 第六章　许多棵临界家系加起来，为什么只剩几棵大树

第三章的单棵家系到第 $n$ 代还没灭绝的概率约为 $1/(an)$，其中 $a=\sigma^2/2$。现在从大约 $xn$ 个相互独立的根出发。每棵仍然很难存活，但有这么多次机会，最终存活的棵数不必趋于零；而每棵存活家系在远代的规模又与 $n$ 同阶。本章把这两件事分开计数，再拼回整体规模，并计算不同时刻的规模如何接起来。

## 6.1 先数还有后人的根，再数其后人

继续采用第三章的临界 Galton–Watson 模型：子代数均值为 $1$，方差 $0<\sigma^2<\infty$，设 $a=\sigma^2/2$，单根第 $j$ 代为 $Z_j$，$u_j=\mathbb P(Z_j>0)$。已知 $ju_j\to1/a$，且条件于 $Z_j>0$，$Z_j/j$ 弱收敛到均值为 $a$ 的指数分布。对每个尺度整数 $n$，令初始根数 $k_n$，设 $k_n/n\to x\ge0$。第 $j$ 代总人数记为 $Z_j^{[k_n]}$，它是 $k_n$ 棵独立同分布的树的第 $j$ 代人数之和。取代数序列 $m_n$，满足 $m_n/n\to t>0$（可取 $m_n=\lfloor nt\rfloor$），把其中在第 $m_n$ 代仍有后人的棵数记为 $J_n$。

**定理 6.1（存活棵数与总规模的联合极限）。** 令 $\rho=x/(at)$。$J_n$ 弱收敛到参数为 $\rho$ 的 Poisson 变量 $J$；联合地，
$$
(J_n,Z_{m_n}^{[k_n]}/n)\ \Longrightarrow\
\left(J,\sum_{r=1}^J Y_r\right),
\tag{6.1}
$$
其中 $Y_r$ 独立同分布为均值 $at$ 的指数变量，且与 $J$ 独立。空和为零，$x=0$ 时整个极限退化为 $(0,0)$。

**证明。** 存活指示独立，故 $J_n$ 服从 $\operatorname{Bin}(k_n,u_{m_n})$。因为 $u_{m_n}\to0$、$k_n u_{m_n}\to\rho$，若 $\rho>0$，则对每个固定 $r\ge0$，二项概率 $\binom{k_n}{r}u_{m_n}^r(1-u_{m_n})^{k_n-r}$ 趋于 $e^{-\rho}\rho^r/r!$；这用 $k_n\to\infty$ 及 $\log(1-u)/u\to-1$。若 $\rho=0$，用 $\mathbb P(J_n>0)\le\mathbb E J_n\to0$ 即得。两种情形都由 $\mathbb E J_n=k_nu_{m_n}$ 一致有界，故大棵数的概率可统一截小。

给定恰有 $r$ 棵存活，先进一步指定是哪些根。独立性保证这些树的非零代人数仍独立，并各按单根条件分布取样。条件于只有 $r$ 棵而不知道编号，也得到同样的 $r$ 项和，因为编号对应的每个条件分布都相同。单树的条件代人数除以 $n$，是第三章所用的 $Z_{m_n}/m_n$ 再乘 $m_n/n$，所以趋向均值 $at$ 的指数分布。对每个固定 $r$，相应和也弱收敛：其 Laplace 变换是单棵的变换的 $r$ 次幂；第三章用 $e^{-Y}$ 上的多项式逼近确定 Laplace 极限的方法同样适用。对 $(J_n,Z_{m_n}^{[k_n]}/n)$ 的有界连续检验函数，可先只求和到一个固定棵数、逐项取极限，然后用上面的尾部界放开棵数，得到（6.1）。

**推论 6.2（极限分布的两个读数）。** 将式（6.1）的总规模极限记为 $W_t(x)$。对 $\lambda\ge0$，置 $v_t(\lambda)=\lambda/(1+at\lambda)$，则
$$
\mathbb E e^{-\lambda W_t(x)}=e^{-xv_t(\lambda)},\qquad
\mathbb P(W_t(x)=0)=e^{-x/(at)} .
\tag{6.2}
$$
后一个概率也是 $\mathbb P(Z_{m_n}^{[k_n]}=0)$ 的极限。

**证明。** 若 $J=r$，Laplace 变换是 $(1+at\lambda)^{-r}$。以 Poisson 概率加权后用指数级数求和，得到 $\exp(\rho((1+at\lambda)^{-1}-1))=e^{-xv_t(\lambda)}$。每个指数变量严格正几乎必然，故 $W_t(x)=0$ 恰在 $J=0$ 时发生；有限 $n$ 的零事件也恰为 $J_n=0$，这一点直接用二项概率证明，不是从弱收敛推断某个原子的质量。

**例题 6.3（零值与正规模都有显著概率）。** 若子代数以概率各半取 $0$ 和 $2$，则 $\sigma^2=1$，$a=1/2$。取 $k_n=n$、$m_n=n$，极限存活棵数是参数 $2$ 的 Poisson 变量。总人数除以 $n$ 后，有 $e^{-2}$ 的概率在零点；在恰有一棵存活的条件下，极限是均值为 $1/2$ 的指数变量。不能仅把极限当成一个指数分布，也不能只用其均值 $1$ 代替整份分布。

## 6.2 一个时刻的极限能不能接到下一个时刻

对 $t>0$ 记 $P_t(x,\cdot)$ 为 $W_t(x)$ 的分布；令 $P_0(x,\cdot)=\delta_x$，$v_0(\lambda)=\lambda$。这里 $x$ 是连续化的起始规模，不是代数。对 Borel 集 $A$，$P_t(x,A)$ 关于 $x$ 可测，因为它是按 Poisson 权重求和的分布混合，各项可测。对 $t>0$，$P_t(0,\cdot)=\delta_0$。

**命题 6.4（转移半群）。** 对 $s,t\ge0$、$x\ge0$，先按 $P_s(x,\cdot)$ 取中间规模 $y$，再按 $P_t(y,\cdot)$ 取结果，等同于直接按 $P_{s+t}(x,\cdot)$ 取结果。也就是说，对所有 Borel 集 $A$，
$$
\int_0^\infty P_t(y,A)\,P_s(x,dy)=P_{s+t}(x,A).
\tag{6.3}
$$

**证明。** 后一段在给定 $y$ 时的 Laplace 变换为 $e^{-yv_t(\lambda)}$。用第一段再求一次期望，得到 $e^{-xv_s(v_t(\lambda))}$。直接代入分式得 $v_s(v_t(\lambda))=\lambda/(1+a(s+t)\lambda)$，与右边的变换一致。两个非负变量的 Laplace 变换一致时，$e^{-Y}$ 在 $[0,1]$ 上的所有整次矩一致，Weierstrass 逼近使其对所有连续函数的积分一致，因而分布一致；变回原变量即得（6.3）。零时刻也是同一计算。

事实上原离散模型也能在两个正时刻核对这一拼接。记 $f_r$ 为单根第 $r$ 代的生成函数，若 $r_n/n\to t>0$，则对固定 $\lambda\ge0$，
$$
-n\log f_{r_n}(e^{-\lambda/n})\longrightarrow v_t(\lambda).
\tag{6.4}
$$
这是因为 $1-f_{r_n}(e^{-\lambda/n})$ 等于 $u_{r_n}$ 乘以 $1-\mathbb E(e^{-\lambda Z_{r_n}/n}\mid Z_{r_n}>0)$；前者乘以 $n$ 趋于 $1/(at)$，条件期望趋于 $(1+at\lambda)^{-1}$。最后使用 $-\log(1-z)/z\to1$。由于左边对 $\lambda$ 单调递增、右边连续，式（6.4）对任意 $\lambda_n\ge0$ 且 $\lambda_n\to\lambda$ 也成立：以 $\lambda+\epsilon$ 和 $\max(0,\lambda-\epsilon)$ 夹住后再令 $\epsilon\downarrow0$。下一章会改变观察方式：不再从很多独立的根出发，而是只选一棵在很远的世代还存活的树，并退回去看它的根附近。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　求 $W_t(x)$ 的均值与方差，再用单根的 $\mathbb E Z_j$ 和 $\operatorname{Var}(Z_j)$ 直接计算有限 $n$ 的归一化总人数的均值与方差，比较二者极限。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　固定 $0<t<s$，对 $\lambda,\mu\ge0$，求 $Z_{\lfloor nt\rfloor}^{[k_n]}/n$ 和 $Z_{\lfloor ns\rfloor}^{[k_n]}/n$ 的联合 Laplace 变换的极限。提示：先在第 $\lfloor nt\rfloor$ 代条件化，再用允许 $\lambda_n$ 变化的式（6.4）。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　令 $\phi_\lambda(x)=e^{-\lambda x}$，计算 $\left.\frac{d}{dt}\int\phi_\lambda(y)P_t(x,dy)\right|_{t=0+}$。证明所得表达恰等于 $ax\,\phi_\lambda''(x)$，并说明这一步是否已证明了一条关于样本路径连续性的定理。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　若分别从起始尺度 $x,y>0$ 独立抽取 $W_t(x)$、$W_t(y)$，证明它们的和与 $W_t(x+y)$ 同分布。已知和为正，求两项都为正的条件概率。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　设 $\rho=x/(at)>0$。求 $\lim_{\epsilon\downarrow0}\epsilon^{-1}\mathbb P(0<W_t(x)\le\epsilon)$。提示：先考虑恰有一棵存活，再控制至少两棵存活的情形。

</div>
