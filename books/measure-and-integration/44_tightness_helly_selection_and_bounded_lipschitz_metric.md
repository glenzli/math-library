# 第四十四章　一致紧性、Helly 选择与有界 Lipschitz 度量

分布函数都取值于零和一之间，因此可以沿子列让无穷多个取值同时收敛。但这并不自动产生概率分布：若所有质量都跑向无穷远，留下的函数可能处处为零。要保存总质量，需要对尾部有统一预算。本章用这个预算补上分布函数的两端，再把逐个测试函数的收敛改写成一个可比较的距离。

## 44.1 一份分布的尾巴有限，不等于一整个族都有共同的尾界

实线上的概率测度族 $\mathcal F$ 称为**一致紧**，若任给 $\varepsilon>0$，存在有限 $R$ 使
$$
         \sup_{\mu\in\mathcal F}\mu(\mathbb R\setminus[-R,R])<\varepsilon.
 \tag{44.1}
$$
这也称为紧性条件。每个单独的概率测度都有这样的尾界，因为 $[-R,R]$ 逐渐覆盖整条实线；困难在于对整个族同时取 $R$。

若 $\mu_n\Rightarrow\mu$，这个序列一定一致紧。先挑开区间 $(-R,R)$ 使 $\mu$ 在其中的质量大于 $1-\varepsilon/2$；用 [上一章](43_weak_convergence_portmanteau_and_distribution_functions.md) 的开集下界，足够大 $n$ 的外部质量不超过 $\varepsilon$。剩下的有限多项，各自可以再增大一次 $R$ 来处理。逆方向不会说原列一定收敛，所保证的是可以取弱收敛子列。

## 44.2 实线上的紧性与 Helly 选择

**定理 44.1（实线的弱列紧性）。** 概率测度族一致紧，当且仅当从其中取出的任意序列都有弱收敛到某个概率测度的子列。

**证明充分性。** 对一致紧的序列，记分布函数为 $F_n$。枚举全部有理数，在第一个有理点上取数值收敛子列，在第二个点上从该子列再取子列，如此继续，最后取对角子列。于是可将这条子列重新记为 $F_n$，并在每个有理数 $q$ 上定义 $L(q)=\lim_n F_n(q)$。$L$ 非减，取值在 $[0,1]$。定义
$$
                    F(x)=\inf_{\substack{q\in\mathbb Q\\q>x}}L(q).
 \tag{44.2}
$$
它非减且右连续：给定 $x$，选一个在 $x$ 右侧并使 $L(q)$ 逼近下确界的有理数 $q$，当 $x<y<q$ 时有 $F(x)\le F(y)\le L(q)$。另一方面，
$$
                    F(x-)=\sup_{\substack{q\in\mathbb Q\\q<x}}L(q).
$$
对于任一 $q<x$，取 $y$ 夹在 $q,x$ 之间，有 $L(q)\le F(y)$；反方向，对于任一 $y<x$，取 $q$ 夹在 $y,x$ 之间，有 $F(y)\le L(q)$。取上确界即证。

一致紧性确保两端正确。给任意 $\varepsilon>0$，取式（44.1）中的 $R$。若 $x<-R$，可挑 $q$ 在 $x,-R$ 之间，使 $F(x)\le L(q)\le\varepsilon$。若 $x>R$，则所有 $q>x$ 都有 $L(q)\ge1-\varepsilon$，故 $F(x)\ge1-\varepsilon$。于是 $F(-\infty)=0$、$F(+\infty)=1$；按 [第十七章](17_stieltjes_measures_and_bounded_variation.md)，它确定一个概率测度。对 $q_-<x<q_+$ 的任意有理点，$F_n(q_-)\le F_n(x)\le F_n(q_+)$。取上下极限、再分别令左右包围逼近，得到
$$
                  F(x-)\le\liminf_n F_n(x)
                         \le\limsup_n F_n(x)\le F(x).
$$
在 $F$ 的连续点左右相等，上一章的分布函数判据故给弱收敛。

**证明必要性。** 若不一致紧，存在 $\varepsilon>0$，可对每个整数 $n$ 选出族中的 $\mu_n$，使它在 $[-n,n]$ 外的质量至少为 $\varepsilon$。任何子列仍然不能一致紧：对固定 $R$，尾部取 $n>R$ 就保留这份至少 $\varepsilon$ 的质量。由于弱收敛序列必须一致紧，没有子列能弱收敛到概率测度。

## 44.3 统一测试所有有界 Lipschitz 函数

定义
$$
 d_{\rm BL}(\mu,\nu)=
 \sup_{\substack{\|f\|_\infty\le1\\\operatorname{Lip}(f)\le1}}
              \left|\int f\,d\mu-\int f\,d\nu\right|.
 \tag{44.3}
$$
这个距离不需要一阶矩存在，因为测试函数全都有界。

**命题 44.2（有界 Lipschitz 度量）。** 式（44.3）是概率测度上的度量，并且 $d_{\rm BL}(\mu_n,\mu)\to0$ 等价于 $\mu_n\Rightarrow\mu$。

**证明。** 对称性和三角不等式直接由式（44.3）得出。若距离趋零，对固定闭集 $F$、固定整数 $k\ge1$，其截断距离函数 $f_k=\max(1-k\,\operatorname{dist}(\cdot,F),0)$ 除以 $k$ 后属于测试族。因而 $\int f_k\,d\mu_n\to\int f_k\,d\mu$。再让 $k$ 趋无穷，沿用上一章的闭集不等式证明，即得弱收敛。若两测度距离为零，用闭半直线的这些测试可知两者有同一分布函数，故距离能区分测度。

反向设 $\mu_n\Rightarrow\mu$。给定 $\varepsilon>0$，选 $R$ 使两边在 $[-R,R]$ 外的质量统一小于 $\varepsilon$。在 $[-R,R]$ 选网格距至多 $\varepsilon$ 的有限网格。对每个测试函数，将其网格值按宽 $\varepsilon$ 的格子分组。因为所有读数都在 $[-1,1]$，只出现有限多种读数代码。每种实际出现的代码选一个原测试函数为代表。任意测试函数在网格点与同码代表相差至多 $\varepsilon$；在相邻网格点之间再用两者的 Lipschitz 性，差至多 $3\varepsilon$。于是整个测试族的两测度读数差，被有限代表的最大读数差加上 $6\varepsilon$ 的区间内近似误差及 $4\varepsilon$ 的尾部误差控制。有限代表都是有界连续函数，它们的最大读数差趋零。最后让 $\varepsilon\to0$，得到 $d_{\rm BL}\to0$。

## 习题

<div data-mb-exercise="ch44-ex01">

**44.1** 令 $\mu_n=\delta_n$。求其分布函数在每个固定实点的极限，说明这个极限为何不是概率分布函数。用一致紧性说明不存在弱收敛到概率测度的子列。

</div>

<div data-mb-exercise="ch44-ex02">

**44.2** 令 $\mu_n=\tfrac12\delta_{(-1)^n}+\tfrac12\delta_{1/n}$。证明一致紧，但原列没有弱极限；分别给出偶、奇子列的弱极限。

</div>

<div data-mb-exercise="ch44-ex03">

**44.3** 若 $p>0$ 且 $\sup_n\int |x|^p d\mu_n\le M<\infty$，证明序列一致紧。若 $\mu_{n_j}\Rightarrow\mu$，证明 $\int|x|^p d\mu\le M$，不能直接把无界函数 $|x|^p$ 当作弱收敛的测试。

</div>

<div data-mb-exercise="ch44-ex04">

**44.4** 求 $d_{\rm BL}(\delta_a,\delta_b)$ 的精确值。除从两个测试约束得上界外，还要给出一个达到上界的显式函数。

</div>

<div data-mb-exercise="ch44-ex05">

**44.5** 令 $\nu_n=(1-1/n)\delta_0+(1/n)\delta_n$。求 $d_{\rm BL}(\nu_n,\delta_0)$ 的精确值，解释它为何趋零但一阶矩却保持为一。

</div>

[本章习题解答](SOLUTIONS.md#第四十四章)
