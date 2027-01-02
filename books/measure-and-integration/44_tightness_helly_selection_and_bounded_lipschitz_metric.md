# 第四十四章　一致紧性、Helly 选择与有界 Lipschitz 度量

分布函数的取值在单位区间内，可以通过对角选择取得所有有理点处均收敛的子列。为使所得极限仍确定概率测度，须保证无穷远处不发生总质量损失。本章证明一致紧性与弱相对列紧性等价，并建立刻画概率测度弱收敛的有界 Lipschitz 度量。

## 44.1 概率测度族的一致紧性

实线上的概率测度族 $\mathcal F$ 称为**一致紧**，若任给 $\varepsilon>0$，存在有限 $R$ 使
$$
         \sup_{\mu\in\mathcal F}\mu(\mathbb R\setminus[-R,R])<\varepsilon.
 \tag{44.1}
$$
这也称为紧性条件。每个单独的概率测度都有这样的尾界，因为 $[-R,R]$ 单调递增至整条实线；一致紧性要求对整个测度族统一选取 $R$。

若 $\mu_n\Rightarrow\mu$，则该序列一致紧。先取开区间 $(-R,R)$ 使 $\mu$ 在其中的质量大于 $1-\varepsilon/2$；由 [上一章](43_weak_convergence_portmanteau_and_distribution_functions.md) 的开集下界，充分大的 $n$ 对应的区间外测度严格小于 $\varepsilon$。对其余有限项分别使用紧性，再统一增大 $R$ 即可。反向结论是弱相对列紧性，而非原序列的弱收敛。

## 44.2 实线上的紧性与 Helly 选择

**定理 44.1（实线的弱相对列紧性）。** 概率测度族一致紧，当且仅当从其中取出的任意序列都有弱收敛到某个概率测度的子列。

**证明充分性。** 对一致紧的序列，记分布函数为 $F_n$。枚举全部有理数，在第一个有理点上取函数值收敛的子列，在第二个点上从该子列再取子列，依次进行，再取对角子列。将所得子列重新记为 $F_n$，并在每个有理数 $q$ 上定义 $L(q)=\lim_n F_n(q)$。$L$ 非减，取值在 $[0,1]$。定义
$$
                    F(x)=\inf_{\substack{q\in\mathbb Q\\q>x}}L(q).
 \tag{44.2}
$$
函数非减且右连续：给定 $x$，选取位于 $x$ 右侧、使 $L(q)$ 任意逼近下确界的有理数 $q$，当 $x<y<q$ 时有 $F(x)\le F(y)\le L(q)$。另一方面，
$$
                    F(x-)=\sup_{\substack{q\in\mathbb Q\\q<x}}L(q).
$$
对于任一 $q<x$，取 $y$ 位于 $q,x$ 之间，有 $L(q)\le F(y)$；反之，对于任一 $y<x$，取 $q$ 位于 $y,x$ 之间，有 $F(y)\le L(q)$。取上确界即证。

一致紧性保证极限函数在无穷远处具有正确的边界值。任给 $\varepsilon>0$，取式（44.1）中的 $R$。若 $x<-R$，可取 $q$ 在 $x,-R$ 之间，使 $F(x)\le L(q)\le\varepsilon$。若 $x>R$，则所有 $q>x$ 都有 $L(q)\ge1-\varepsilon$，故 $F(x)\ge1-\varepsilon$。于是 $F(-\infty)=0$、$F(+\infty)=1$；按 [第十七章](17_stieltjes_measures_and_bounded_variation.md)，它确定一个概率测度。对 $q_-<x<q_+$ 的任意有理点，$F_n(q_-)\le F_n(x)\le F_n(q_+)$。取上下极限，再分别对左、右有理点取上确界和下确界，得到
$$
                  F(x-)\le\liminf_n F_n(x)
                         \le\limsup_n F_n(x)\le F(x).
$$
在 $F$ 的连续点左右相等，由上一章的分布函数判据即得弱收敛。

**证明必要性。** 若测度族不一致紧，由式（44.1）的否定，存在 $\varepsilon_0>0$ 使任一有限区间外尾测度的上确界不小于 $\varepsilon_0$。取 $\varepsilon=\varepsilon_0/2$，对每个正整数 $n$ 可选出族中的 $\mu_n$，使它在 $[-n,n]$ 外的质量至少为 $\varepsilon$。任何子列仍然不能一致紧：对固定 $R$，取子列中原下标 $n>R$ 的项，其区间外测度至少为 $\varepsilon$。由于弱收敛序列必须一致紧，没有子列能弱收敛到概率测度。

## 44.3 有界 Lipschitz 度量与弱收敛

定义
$$
 d_{\rm BL}(\mu,\nu)=
 \sup_{\substack{\|f\|_\infty\le1\\\operatorname{Lip}(f)\le1}}
              \left|\int f\,d\mu-\int f\,d\nu\right|.
 \tag{44.3}
$$
由于测试函数有界，该度量不要求概率测度具有有限一阶矩；上确界取遍满足式中两个约束的实值 Lipschitz 函数。

**命题 44.2（有界 Lipschitz 度量）。** 式（44.3）是概率测度上的度量，并且 $d_{\rm BL}(\mu_n,\mu)\to0$ 等价于 $\mu_n\Rightarrow\mu$。

**证明。** 对称性和三角不等式直接由式（44.3）得出。若距离趋零，对任意非空闭集 $F$、固定整数 $k\ge1$，其截断的距离函数 $f_k=\max(1-k\,\operatorname{dist}(\cdot,F),0)$ 除以 $k$ 后属于测试族。因而 $\int f_k\,d\mu_n\to\int f_k\,d\mu$。再让 $k$ 趋无穷，由上一章的闭集不等式判据即得弱收敛。若两测度的该距离为零，用闭半直线的这些测试可知两者有同一分布函数，由分布函数的唯一性，两测度相等。

反向设 $\mu_n\Rightarrow\mu$。给定 $\varepsilon>0$，选 $R$ 使序列各项与极限测度在 $[-R,R]$ 外的测度一致小于 $\varepsilon$。在 $[-R,R]$ 取网格距不超过 $\varepsilon$ 的有限网格。对每个测试函数，将各网格点的函数值按长度 $\varepsilon$ 的区间归类。因为所有函数值都在 $[-1,1]$，只出现有限多种函数值的区间编号向量。每种实际出现的编号向量选一个测试函数作为代表元。任意测试函数在网格点与具有相同编号向量的代表相差至多 $\varepsilon$；在相邻网格点之间再用两者的 Lipschitz 性，差至多 $3\varepsilon$。于是整个测试族的两测度之间的积分差可由有限代表的最大积分差加上 $6\varepsilon$ 的区间内近似误差及 $4\varepsilon$ 的尾部误差控制。各代表均为有界连续函数，有限个代表的最大积分差趋于零。令 $\varepsilon\to0$，得到 $d_{\rm BL}\to0$。

## 习题

<div data-mb-exercise="ch44-ex01">

**44.1** 令 $\mu_n=\delta_n$。求其分布函数在每个固定实点的极限，证明该极限不是概率分布函数。用一致紧性说明不存在弱收敛到概率测度的子列。

</div>

<div data-mb-exercise="ch44-ex02">

**44.2** 令 $\mu_n=\tfrac12\delta_{(-1)^n}+\tfrac12\delta_{1/n}$。证明一致紧，但原列没有弱极限；分别给出偶数下标和奇数下标子列的弱极限。

</div>

<div data-mb-exercise="ch44-ex03">

**44.3** 若 $p>0$ 且 $\sup_n\int |x|^p d\mu_n\le M<\infty$，证明序列一致紧。若 $\mu_{n_j}\Rightarrow\mu$，证明 $\int|x|^p d\mu\le M$，注意，函数 $|x|^p$ 无界，不可直接应用弱收敛的定义。

</div>

<div data-mb-exercise="ch44-ex04">

**44.4** 求 $d_{\rm BL}(\delta_a,\delta_b)$ 的精确值。除从两个测试约束得上界外，还要给出一个达到上界的显式函数。

</div>

<div data-mb-exercise="ch44-ex05">

**44.5** 令 $\nu_n=(1-1/n)\delta_0+(1/n)\delta_n$。求 $d_{\rm BL}(\nu_n,\delta_0)$ 的精确值，说明有界 Lipschitz 距离趋于零并不保证一阶矩收敛。

</div>

[本章习题解答](SOLUTIONS.md#第四十四章)
