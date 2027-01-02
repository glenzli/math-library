# 第二十八章　Young 测度的次临界增长与集中缺陷测度

Young 测度可刻画有界连续函数作用于序列后的极限，但无法直接恢复临界指数下由无界取值引起的集中现象。本章首先通过紧化构造无界值域上的概率核，再给出次临界增长函数的弱收敛定理，并引入用于描述临界能量集中的缺陷测度。

## 28.1 无界值域的紧化与次临界增长

设 $\Omega\subset\mathbb R^d$ 有界可测，$1\le p<\infty$，且 $u_j:\Omega\to\mathbb R^m$ 可测，满足 $\sup_j \int_\Omega |u_j|^p\le M$。用
$$
                         J(z)=\frac{z}{1+|z|}
$$
将 $\mathbb R^m$ 同胚映至开单位球，逆映射为 $J^{-1}(w)=w/(1-|w|)$。在闭单位球上，边界表示取值超过任何固定的界。

**定理 28.1（次临界增长函数的弱收敛）。** 存在子列（下文仍记 $u_j$）和一份 $\mathbb R^m$ 上的可测概率核 $\nu_x$，满足
$$
     \int_\Omega\langle\nu_x,|z|^p\rangle\,dx\le M .
 \tag{28.1}
$$
若 $\Phi$ 连续且 $|\Phi(z)|\le C(1+|z|^q)$，$0\le q<p$，则
$$
         \Phi(u_j)\rightharpoonup \langle\nu_x,\Phi\rangle
                    \qquad\text{于 }L^1(\Omega).
 \tag{28.2}
$$
如果另有 $|u_j|^p$ 一致可积，(28.2) 也适用于 $q=p$。

**证明。** 应用第27章定理于 $J(u_j)$，选择子列并得到闭球上的概率核 $\widehat\nu_x$。取连续截断 $\chi_R(z)$，在 $|z|\le R$ 为零，在 $|z|\ge2R$ 为一，$0\le\chi_R\le1$。将 $\chi_R\circ J^{-1}$ 在边界定义成一，得到闭球上的连续函数，而其沿序列积分至多为 $MR^{-p}$（Markov 不等式）。传到极限，得到 $\int_\Omega\widehat\nu_x(\partial B_1)\,dx\le MR^{-p}$；令 $R\to\infty$，说明几乎处处边界上无质量。在边界无质量的可测满测集上，用 $J^{-1}$ 将开球内的核送回 $\mathbb R^m$；在其余点取 $\delta_0$。因为 $J$ 是同胚，对每个 Borel 集 $B\subseteq\mathbb R^m$，$J(B)$ 为 Borel 集，故 $\nu_x(B)$ 可测。对 $\min(|z|^p,R^p)$ 同样可在闭球边缘作常值延拓，取极限后，再令 $R$ 增大并用单调收敛，即得 (28.1)。

对 (28.2)，先对 $\Phi$ 作连续截断，保留 $R$ 内的函数值，并在 $2R$ 外令其为零，组合 $J^{-1}$ 后在球边界以零延拓仍连续。因此对任意 $\psi\in L^\infty(\Omega)$，截断读数的积分可传到极限。其余部分在序列一侧的积分绝对值有统一上界
$$
     C\|\psi\|_\infty\int_{\{|u_j|>R\}}(1+|u_j|^q)
                    \le C\|\psi\|_\infty M(R^{-p}+R^{q-p}).
$$
同样的估计由 (28.1) 用到核一侧。$q<p$ 时让 $R\to\infty$，即得弱 $L^1$ 收敛。若 $q=p$，在序列一侧只须证明 $\sup_j\int_{\{|u_j|>R\}}|u_j|^p\to0$ 便可；由 $L^p$ 有界和 Markov，这些超水平集的测度统一趋零，所以一致可积给该结论。核一侧由 (28.1) 和支配收敛仍可去掉尾截断。$\square$

上述紧化下的边界概率质量为零，但这并不保证临界增长函数 $|z|^p$ 的能量积分不会出现集中。

## 28.2 临界能量缺陷测度及一致可积性

沿定理选取的子列，如有必要进一步取子列，使
$$
          |u_j|^p\,dx \overset{*}{\rightharpoonup}\mu
                       \qquad\text{于 }\mathcal M(\overline\Omega).
 \tag{28.3}
$$
这里 $\mathcal M(\overline\Omega)$ 以 $C(\overline\Omega)$ 为测试空间，原能量测度在 $\Omega$ 外为零；存在性由总质量有界以及 $C(\overline\Omega)$ 可分给出。令 $m_p(x)=\langle\nu_x,|z|^p\rangle$，在 $\Omega$ 外零延拓。

**定理 28.2（能量缺陷与一致可积）。** 对 (28.3) 的子列，$\kappa=\mu-m_p\,dx$ 是非负有限测度。并且 $\kappa=0$ 当且仅当该子列的 $|u_j|^p$ 一致可积。特别地，若还满足 $\nu_x=\delta_{u(x)}$ 几乎处处，则
$$
       \kappa=0\quad\Longleftrightarrow\quad
                         u_j\longrightarrow u\text{ 于 }L^p(\Omega).
 \tag{28.4}
$$

**证明。** 对任意非负 $\psi\in C(\overline\Omega)$，用 $|u_j|^p\ge \min(|u_j|^p,R^p)$ 比较。右侧可连续延拓至目标闭球，故定理 28.1 的紧化证明给出其积分极限。令 $R\to\infty$ 并用单调收敛，得 $\int\psi\,d\mu\ge\int \psi m_p\,dx$，故 $\kappa\ge0$。若一致可积，定理 28.1 对临界函数 $|z|^p$ 也给弱 $L^1$ 极限，故 $\mu=m_p\,dx$。

反过来，若 $\kappa=0$，用常数一测试 (28.3)，得总能量趋于 $\int_\Omega m_p$。减去相应的截断能量极限，有
$$
 \lim_{j\to\infty}\int_\Omega(|u_j|^p-R^p)_+\,dx
        =\int_\Omega\langle\nu_x,(|z|^p-R^p)_+\rangle\,dx
        \xrightarrow[R\to\infty]{}0.
$$
当 $|z|>2R$ 时，$|z|^p\le (1-2^{-p})^{-1}(|z|^p-R^p)_+$。因此给定任意正的误差上界，可选取 $R$ 使充分后面的子列项的 $p$ 次尾都小。前面有限多项则通过增大 $R$ 也使尾变小，得到统一的 $p$ 次尾控制。再按量值是否超过 $2R$ 分拆，对任意可测集 $A$ 有 $\int_A |u_j|^p\le(2R)^p|A|+\sup_i\int_{\{|u_i|>2R\}}|u_i|^p$；先选大 $R$ 再选小 $|A|$，与统一积分有界性一起由命题 12.7 给出一致可积性。

若 $\nu_x=\delta_{u(x)}$ 几乎处处，则闭球概率核的可测重心几乎处处等于其点质量的位置；在重心落入开球的可测满测集上应用逆映射，在例外零集上置零，得到可测的 $u$。由 (28.1) 有 $u\in L^p(\Omega)$。应用命题 27.2 于 $J(u_j)$，得它依测度趋于 $J(u(x))$。由每一子列均可再取几乎处处收敛子列，且 $J^{-1}$ 在开球中连续，可知 $u_j$ 本身依测度趋于 $u$。此时若 $\kappa=0$，$|u_j-u|^p\le2^{p-1}(|u_j|^p+|u|^p)$ 给一致可积，由 Vitali 收敛定理可知差的幂积分趋于零。反向，强 $L^p$ 本身就推出 $p$ 次幂的一致可积（用同一个不等式分开固定 $u$ 与范数小的差，再处理有限前缀），故 $\kappa=0$。$\square$

## 28.3 概率核为 Dirac 测度而能量集中的例子

在 $\Omega=(0,1)$，取 $u_j=j^{1/p}\mathbf1_{(1/2,\,1/2+1/j)}$，$j\ge2$。$u_j\to0$ 依测度，故生成的核为 $\delta_0$；其所有局部 $p$ 阶矩都为零。但对连续测试 $\psi$，
$$
 \int_0^1\psi(x)|u_j(x)|^p\,dx
       =j\int_{1/2}^{1/2+1/j}\psi(x)\,dx\longrightarrow\psi(1/2).
$$
于是 $\kappa=\delta_{1/2}$，并且 $\|u_j\|_p=1$ 始终不变。该缺陷测度用于刻画指定的标量能量 $|u_j|^p$，不记录所有同阶非线性读数逃向无穷远的方向。更全面的广义 Young 测度还要额外区分这些方向。

关于无界取值与一致可积的关系，可参看 [Hungerbühler 对 Ball 定理的精化](https://www.math.ch/norbert.hungerbuehler/publications/A_Refinement_of_Ball%27s_Theorem_on_Young_Measures.pdf)。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1** 对正文中的内部集中序列，精确计算 $0<q<p$ 时 $\int |u_j|^q$，并验证其 $p$ 次幂不一致可积。解释为什么这与零 Young 矩不冲突。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2** 在 $(0,1)$ 上的每个长度 $1/j$ 的均分区间内取左端长度 $1/j^2$ 的子区间，令 $u_j$ 在这些子区间上等于 $j^{1/p}$，其余为零。求 Young 测度与能量缺陷。说明缺陷测度未必关于 Lebesgue 测度奇异。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3** 将 27.3 节的周期振荡序列 $v_j$ 叠加到正文的内部尖峰，即 $u_j=v_j+j^{1/p}\mathbf1_{(1/2,1/2+1/j)}$。证明它仍产生原来的两点 Young 测度，并算出其 $p$ 能量缺陷。可对尖峰区域上的交叉误差使用平均值定理。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4** 在 $(0,1)$ 上令 $u_j=j^{1/p}\mathbf1_{(0,1/j)}$。若只用 $C_c((0,1))$ 作为测试函数，所得能量测度极限是什么？若改用 $C([0,1])$，又会读到什么？说明 (28.3) 选择在闭包上测试的作用。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5** 给定同时产生 Young 核且满足 (28.3) 的子列，证明其能量缺陷的总质量恰是能量总量的极限减去局部 $p$ 矩的总积分。举一例证明无能量集中不蕴含强收敛，即 (28.4) 中的 Dirac 假设不可省略。

</div>

[本章习题解答](SOLUTIONS.md#第二十八章)
