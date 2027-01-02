# 第二十四章　de la Vallée Poussin 判据与严格凸积分下的强收敛

一致可积性保证有限测度空间上的相对弱紧性，却不足以推出弱收敛列的强收敛。本章首先使用超线性凸增长函数刻画一致可积性，再利用严格凸积分泛函证明：若弱收敛列的泛函值同时收敛于弱极限的泛函值，则该列在 $L^1$ 范数下收敛。

## 24.1 超线性凸增长与 de la Vallée Poussin 判据

保持有限测度 $\mu$。一个函数 $\Phi:[0,\infty)\to[0,\infty)$ 称为超线性，若 $\Phi(t)/t\to+\infty$。以下假设该函数取有限值、凸且单调不减，并取 $\Phi(0)=0$。

**定理 24.1（de la Vallée Poussin 判据）。** 函数族 $\mathcal U\subseteq L^1(\mu)$ 一致可积，当且仅当存在这样的 $\Phi$，使
$$
\sup_{f\in\mathcal U}\int_X\Phi(|f|)\,\mathrm d\mu <\infty .
$$

**证明。** 若有该积分上界 $C$，给定 $L>0$，取 $R$ 使 $t>R$ 时 $\Phi(t)\ge Lt$。于是
$$
\sup_{f\in\mathcal U}\int_{\{|f|>R\}}|f|\,\mathrm d\mu
\le C/L.
$$
使 $L$ 任意增大并选取相应的统一截尾高度，故一致可积。

反过来，由一致可积性选取严格递增的 $R_j\ge j$，使
$$
\sup_{f\in\mathcal U}
\int_{\{|f|>R_j\}}|f|\,\mathrm d\mu\le2^{-j}.
$$
定义 $\Phi(t)=t+\sum_{j\ge1}(t-R_j)_+$，其中 $(a)_+=\max(a,0)$。在任意有界 $t$ 区间只有有限项非零，因此它有限、连续、凸且递增。固定 $m$，当 $t\ge R_m$ 时，
$$
\Phi(t)\ge (m+1)t-\sum_{j=1}^m R_j,
$$
故 $\liminf_{t\to\infty}\Phi(t)/t\ge m+1$，再任取 $m$ 即得超线性。另一方面，正项和由单调收敛可逐项积分；$ (|f|-R_j)_+\le |f|\mathbf1_{\{|f|>R_j\}}$，所以
$$
\int\Phi(|f|)\,\mathrm d\mu
\le \|f\|_1+\sum_{j\ge1}2^{-j}.
$$
一致可积已经使右边第一项统一有界。$\square$

该刻画无须假设函数族在某个固定的 $L^p$ 范数下有界。关于这一判据的另一种折线构造，可参看 [Samuel Drapeau 的 Uniform Integrability 讲义](https://www.samuel-drapeau.info/SP_Lecture/lecture/03-Integration/036-uniform-integrability/)。

**例 24.2（给定随机变量的条件期望族）。** 在概率空间上固定 $Z\in L^1$。对任意子 $\sigma$ 代数 $\mathcal G$，令 $m_\mathcal G=\mathbb E[Z\mid\mathcal G]$。为 $Z$ 的单元素族取上述折线 $\Phi$。由推论 10.10 得条件期望，利用其正性得 $|m_\mathcal G|\le\mathbb E[|Z|\mid\mathcal G]$；若原随机变量取复值，则按实部、虚部分别定义条件期望，对可数稠密的单位复数方向取实部的上确界，同一不等式仍成立。随后对每个 $R_j$，
$$
\bigl(\mathbb E[|Z|\mid\mathcal G]-R_j\bigr)_+
\le\mathbb E[(|Z|-R_j)_+\mid\mathcal G].
$$
这是因为右边非负，且不小于 $\mathbb E[|Z|-R_j\mid\mathcal G]$。逐项相加再积分，得到
$\int\Phi(|m_\mathcal G|)\,\mathrm d\mu\le\int\Phi(|Z|)\,\mathrm d\mu$，所以这些条件期望全部组成一个一致可积族。此处 $\mathcal G$ 不必排成嵌套序列。

## 24.2 严格凸积分泛函与强收敛

现在另取一个有限、非负、连续且严格凸的函数 $G:\mathbb R\to[0,\infty)$，不要求它与上节的 $\Phi$ 相同，也不要求超线性。记
$$
\mathcal E(f)=\int_X G(f)\,\mathrm d\mu\in[0,\infty].
$$

**引理 24.3（凸积分在弱拓扑中下半连续）。** $\mathcal E$ 是 $L^1$ 上的弱下半连续泛函。

**证明。** 对范数收敛 $f_n\to f$，先选取使 $\mathcal E(f_n)$ 趋于下极限的子列，再从中选取几乎处处收敛的子列。后一抽取可使 $\sum_j\|f_{n_j}-f\|_1<\infty$，由正项积分可知差在几乎处处趋零。由 $G$ 连续、非负及 Fatou 引理，$\mathcal E(f)\le\liminf_n\mathcal E(f_n)$。因此每个有限下水平集在范数下闭，又由 $G$ 凸而为凸集；Hahn–Banach 分离说明它也弱闭。按下水平集定义即得弱下半连续。$\square$

**定理 24.4（弱收敛及严格凸积分值收敛蕴含强收敛）。** 若 $f_n\rightharpoonup f$ 于 $L^1$、$\mathcal E(f)<\infty$，且
$$
\limsup_n\mathcal E(f_n)\le\mathcal E(f),
$$
则 $\|f_n-f\|_1\to0$。

**证明。** 弱下半连续先说明 $\mathcal E(f_n)\to\mathcal E(f)$，且除至多有限项外各积分均有限。中点 $h_n=(f_n+f)/2$ 也弱收敛到 $f$。Jensen 的点态差
$$
D_n=\frac{G(f_n)+G(f)}2-G(h_n)\ge0
$$
满足 $\int D_n\,\mathrm d\mu\to0$：两个端点的平均能量趋于 $\mathcal E(f)$，而中点能量的下极限至少为 $\mathcal E(f)$。

给定 $\varepsilon>0$，取 $R>\varepsilon$。在紧集 $|u|,|v|\le R,\ |u-v|\ge\varepsilon$ 上，
$$
\frac{G(u)+G(v)}2-G((u+v)/2)
$$
连续且严格为正，故存在统一的正下界 $\delta(R,\varepsilon)>0$。因此
$$
\mu(|f_n-f|\ge\varepsilon)
\le\mu(|f_n|>R)+\mu(|f|>R)+\frac{\int D_n\,\mathrm d\mu}{\delta(R,\varepsilon)} .
$$
弱收敛使 $f_n$ 的 $L^1$ 范数有共同上界，由 Markov 不等式，前两项之和至多为 $C/R$，其中 $C$ 不依赖 $n,R$。先固定 $R$ 令 $n\to\infty$，再令 $R\to\infty$，得到依测度收敛。由第二十三章，弱收敛列是一致可积的：它与极限组成弱紧集（任何开覆盖中，含极限的开集覆盖所有足够晚的项）。最后应用第十二章的 Vitali 收敛定理得强收敛。$\square$

超线性凸增长判据刻画一致可积性；严格凸性则用于从积分泛函值的收敛推导依测度收敛。仅有一致可积性或将严格凸性减弱为普通凸性，均不足以保证强收敛，反例见习题。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 构造一个一致可积的函数族（允许只有一个函数），使其元素不属于任何 $L^p$、$p>1$。提示：考虑函数 $1/[t(\log(1/t))^2]$ 在靠近零处的截取。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 若非负函数族满足 $\sup_f\int f\log(1+f)\,\mathrm d\mu\le C$，给出显式的截尾上界，并据此说明其相对弱紧性。验证高度 $n$、底宽 $1/n$ 的单位积分函数列不具有这样的统一上界。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 假设 $f_n\rightharpoonup f$ 于 $L^1$ 且 $\int f_n^2\to\int f^2<\infty$。证明该列在 $L^1$ 中强收敛，且去掉至多有限个平方积分可能无穷的初始项后，在 $L^2$ 中强收敛。提示：用截断的 $f$ 作为弱收敛测试，再控制截断误差。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 用练习 23.2 的 $r_n$ 构造一列非负函数，要求它弱收敛、其绝对值积分与弱极限恰好相同，但不强收敛。指出该例不满足定理 24.4 的哪项假设。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 对 $G(t)=e^t$，证明当 $|u|,|v|\le R$ 时，中点差至少为 $e^{-R}(u-v)^2/8$。用它写出定理 24.4 证明中的依测度估计，确定显式的估计系数。

</div>
