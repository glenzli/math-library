# 第一章　没有有限总变差，为什么仍能积有界函数

把三个样本块分别送到平面上的 $(1,0)$、$(-1,0)$ 与 $(0,2)$。将它们的长度相加是 $4$；对每个样本块乘一个绝对值不超过 $1$ 的实数再求和，结果的最长长度却只有 $2\sqrt2$。后者才是积分有界实函数时真正需要的上界。到了无限维，两种上界可以一个无穷、一个有限。要看出差别，需要把“先取范数再分块”和“先选一个方向再分块”分别写清楚。

## 两种取上界的次序

设 $(\Omega,\Sigma)$ 为可测空间，$X$ 为实 Banach 空间，$X^*$ 是其连续实线性泛函的空间。向量测度 $\mu:\Sigma\to X$ 满足 $\mu(\varnothing)=0$，且对两两不交的 $(A_j)_{j\ge1}$，
$$
\mu\Big(\bigcup_{j\ge1} A_j\Big)=\lim_{n\to\infty}\sum_{j=1}^{n}\mu(A_j)
$$
在 $X$ 的范数中成立。于是对每个 $x^*\in X^*$，$\lambda_{x^*}=x^*\mu$ 是有限实有符号测度，其标量总变差记为 $|\lambda_{x^*}|$。对 $E\in\Sigma$，定义
$$
v(E)=\sup_{\mathcal P}\sum_{A\in\mathcal P}\|\mu(A)\|,\qquad
s(E)=\sup_{\|x^*\|\le1}|\lambda_{x^*}|(E),
$$
其中 $\mathcal P$ 是 $E$ 的有限可测分拆。$v$ 称为总变差，$s$ 称为半变差，空集处两者为零。另记 $M(E)=\sup_{A\in\Sigma,\ A\subset E}\|\mu(A)\|$。从限制到较小集合的分拆或标量测度定义可见，$s$ 和 $M$ 都单调。

**命题 1.1（半变差的有界性）。** 对每个 $E\in\Sigma$，
$$
M(E)\le s(E)\le 2M(E)<\infty,\qquad s(E)\le v(E).
$$

**证明。** 在 $X^*$ 上考虑求值泛函 $T_A(x^*)=x^*(\mu(A))$，$A$ 遍历 $\Sigma$。对固定 $x^*$，$\sup_A|T_A(x^*)|\le|\lambda_{x^*}|(\Omega)<\infty$。这里用到标量有限有符号测度的 Jordan 分解，[《测度与积分》定理 10.11](https://github.com/glenzli/math-library/blob/e06d7b8d7e287899952de262fd7ab05d106c28db/books/measure-and-integration/10_radon_nikodym_and_lebesgue_decomposition.md)给出所需版本。[一致有界原理（《泛函分析》定理 7.5）](https://github.com/glenzli/math-library/blob/e06d7b8d7e287899952de262fd7ab05d106c28db/books/functional-analysis/07_baire_category_and_uniform_boundedness.md)适用于 Banach 空间 $X^*$，给出 $\sup_A\|T_A\|<\infty$。Hahn–Banach 的范数公式 $\|T_A\|=\|\mu(A)\|$ 遂给出 $M(\Omega)<\infty$。

对 $A\subset E$，$|x^*(\mu(A))|\le|\lambda_{x^*}|(E)$；再取单位球上确界和 $A$ 上确界得到下界。对固定方向与分拆，将 $\lambda_{x^*}(A)\ge0$ 的块并成 $A_+$，其余并成 $A_-$。绝对值之和等于 $x^*(\mu(A_+)-\mu(A_-))$，至多为 $2M(E)$。最后，$|x^*(\mu(A))|\le\|\mu(A)\|$ 逐块成立，因而 $s(E)\le v(E)$。$\square$

回到开头的三点模型。单位方向 $(u,w)$ 对应的标量总变差是 $2|u|+2|w|$；在 $u^2+w^2\le1$ 上的最大值是 $2\sqrt2$。取三个系数 $1,-1,1$ 得 $(2,2)$，正好做到这个上界。总变差等于 $4$，是因为分拆成三个原子取到上界，而更粗分拆只会由三角不等式降低和。若分别看前两个原子与第三个原子，半变差都是 $2$，合起来却不是 $4$：两个子集的最佳方向不同。

## 从分块和到积分

对有界实简单函数 $h=\sum_i c_i1_{A_i}$，分拆可将各 $A_i$ 取得不交，令 $I_E h=\sum_i c_i\mu(E\cap A_i)$。两个表示经共同细分给出同一个和，因而这个定义不依赖表示。在对偶单位球上逐方向估计得
$$
\|I_Eh\|\le s(E)\sup_\Omega |h|.
$$
若 $h$ 为有界实可测函数，将它的取值区间作网格分割便得到一致逼近的简单函数 $h_k$。上式保证 $I_Eh_k$ 是 Cauchy 列，Banach 完备性给出 $I_Eh=\lim_k I_Eh_k$；两列简单逼近的差一致趋零，极限唯一。对任何 $x^*\in X^*$，
$$
x^*(I_Eh)=\int_E h\,d\lambda_{x^*};
$$
这先由简单函数定义得到，再由有限标量变差控制一致逼近的误差。

**命题 1.2（有界积分的精确范数）。** 把 $\mathcal B(\Sigma)$ 记作有界实可测函数空间，赋予实际的上确界范数 $\|h\|_\infty=\sup_\Omega|h|$（不模去零集；若 $\Omega=\varnothing$，唯一函数的范数约定为零）。则 $I_E:\mathcal B(\Sigma)\to X$ 是有界线性算子，$\|I_E\|=s(E)$。

**证明。** 线性从共同简单逼近传到极限，上界已证。对任一 $\|x^*\|\le1$ 及 $E$ 的任一有限分拆，令 $h$ 在每块上等于 $\lambda_{x^*}(A_i)$ 的符号，$E$ 外取零。此时 $x^*(I_Eh)=\sum_i|\lambda_{x^*}(A_i)|$，且 $\|h\|_\infty\le1$。先对分拆、再对方向取上确界便给出反向不等式，即使两次上确界都未取到。$\square$

精确范数解释了为什么半变差取的是所有方向中的最坏情形。还需要一个更强的事实：即便方向随集合改变，落在一列衰减集合上的结果也不能一直很大。否则点态收敛的有界函数列不会受一致逼近论证所管辖。

## 集合缩小时，所有方向一起变小

**定理 1.3（半变差对空集的连续性）。** 若 $E_n\in\Sigma$ 递减至 $\varnothing$，则 $s(E_n)\to0$。

**证明。** 首先对任意固定 $A$，集合 $A\cap E_m$ 递减至空集。这些集合可写成不交差集 $(A\cap E_k)\setminus E_{k+1}$ 的尾并，由向量测度的可数可加性，$\|\mu(A\cap E_m)\|\to0$。若 $M(E_n)$ 不趋零，可取 $\varepsilon>0$ 使每个 $M(E_n)>2\varepsilon$。依次选 $A_j\subset E_{n_j}$ 使 $\|\mu(A_j)\|>2\varepsilon$，再取 $n_{j+1}>n_j$ 使 $\|\mu(A_j\cap E_{n_{j+1}})\|<\varepsilon$。差集 $B_j=A_j\setminus E_{n_{j+1}}$ 落在互不相交的层 $E_{n_j}\setminus E_{n_{j+1}}$ 上，且 $\|\mu(B_j)\|>\varepsilon$。然而不交族的向量级数由可数可加性收敛，每项范数必趋零，矛盾。由 $s\le2M$ 得证。$\square$

**推论 1.4（有界收敛，并且对积分集合一致）。** 若有界实可测函数列 $h_n$ 逐点收敛到 $h$，且 $\sup_n\|h_n\|_\infty\le C<\infty$，则
$$
\sup_{E\in\Sigma}\|I_E h_n-I_E h\|\longrightarrow0.
$$
对固定 $h\in\mathcal B(\Sigma)$，映射 $E\mapsto I_Eh$ 又是一个向量测度。

**证明。** 极限 $h$ 可测且 $|h|\le C$。对 $\delta>0$，集合 $F_N=\bigcup_{n\ge N}\{|h_n-h|>\delta\}$ 递减至空集。对任一 $E$ 和 $n\ge N$，把 $I_E(h_n-h)$ 按 $F_N$ 及其补集分开。利用命题 1.2，
$$
\|I_E(h_n-h)\|\le 2C s(F_N)+\delta s(\Omega).
$$
先令 $N$ 趋于无穷，再令 $\delta$ 降至零。固定 $h$ 时有限可加性从简单函数传到极限；对不交序列 $A_j$，尾并 $U_N=\bigcup_{j>N}A_j$ 递减至空，$\|I_{U_N} h\|\le s(U_N)\|h\|_\infty\to0$，故有范数可数可加性。$\square$

上述估计使用的是所有方向共享的界，而不是逐方向估计后直接交换极限与上确界。无界函数没有同一个常数 $C$；下一章在可数原子上比较截断极限实际落在哪个空间。

## 习题

<div data-mb-exercise="semivariation-sharp-two">

**1.1** 在两点集合上令实测度的原子质量为 $1,-1$。计算 $M(\Omega),s(\Omega),v(\Omega)$ 及 $\|I_\Omega\|$，说明命题 1.1 中的常数 $2$ 是否可改小。

</div>

<div data-mb-exercise="semivariation-axis-sums">

**1.2** 在两点集合上令向量测度的原子值为 $(1,0),(0,2)$，取 Euclidean 范数。计算两个单点及全空间的半变差，并求一个取得全空间积分范数的简单函数。

</div>

<div data-mb-exercise="semivariation-linear-image">

**1.3** 设 $L:X\to Y$ 为实 Banach 空间之间的有界线性算子，定义 $(L\mu)(E)=L(\mu(E))$。证明 $L\mu$ 是向量测度、$s_{L\mu}(E)\le\|L\|s_{\mu}(E)$，并证明 $\int_E h\,d(L\mu)=L(I_Eh)$ 对所有有界实可测 $h$ 成立。若 $L$ 是线性等距嵌入，半变差是否保持？

</div>

<div data-mb-exercise="semivariation-weighted-density">

**1.4** 记 $\ell$ 为 $[0,1]$ 上的 Lebesgue 测度，令 $\mu(E)=(\ell(E),\int_E t\,d\ell(t))$。计算 $I_{[0,1]}(t^n)$（$n$ 为非负整数）并证明 $I_E(t^n)\to0$ 对可测 $E$ 一致。为何 $t^n$ 在 $[0,1]$ 上的逐点极限不妨碍这个结论？

</div>

<div data-mb-exercise="semivariation-control-measure">

**1.5** 设 $\rho$ 是有限正测度，且 $\rho(A)=0$ 蕴含 $\mu(A)=0$。证明若 $\rho(E_n)\to0$，则 $s(E_n)\to0$。提示：利用子列组成可求和的尾并，再去掉尾并共同包含的零测集。

</div>
