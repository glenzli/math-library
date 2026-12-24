# 第十九章　可数条形码的地景，哪一阶总高度才能控制积分误差

单根短杆的帐篷很低，面积也小。但把这样的短杆复制很多次，地景会出现更多层。瓶颈距离只看到最高的误差，积分范数还看到所有这些新层。本章先算出每根杆对积分范数到底贡献什么，然后找出控制短杆堆积所需的阶数；这个临界阶与上一章的匹配代价还有一层差别。

## 19.1 排序不改变总积分，短杆贡献多一个高度因子

沿用[第十七章](17_bottleneck_completion_and_countable_diagrams.md)的图空间 $\mathscr D_{\mathrm{van}}$：图是至多可数多重集，并且高于任意正阈值的副本只有有限个。对一个副本 $z=(b,d)$，写半杆高 $h(z)=(d-b)/2$，并记帐篷
$$
f_z(t)=\max\{0,\min(t-b,d-t)\}.
$$
对于每个 $t$，将这些非负值按降序排列；第 $k$ 大值记为 $\lambda_k(t)$，不足就用零补齐。因 $f_z(t)\le h(z)$，任意正阈值上的候选只有有限个，所以正的次序统计量可取到。每张帐篷是 $1$-Lipschitz 的；从 $t$ 移到 $t'$，至少 $k$ 张高于某阈值的帐篷都至多下降 $|t'-t|$，故每层 $\lambda_k$ 同样 $1$-Lipschitz。这给了可数地景的连续代表，即使某些高度的总和无穷。

**命题 19.1（积分范数的精确高度公式）。** 对 $1\le p<\infty$，允许两侧都为无穷，有
$$
\|\Lambda(D)\|_p^p
:=\sum_{k\ge1}\int_{\mathbb R}\lambda_k(t)^p\,dt
=\frac{2}{p+1}\operatorname{Pers}_{p+1}(D).
\tag{19.1}
$$

**证明。** 固定 $t$，排列不会改变非负项的总和，故 $\sum_k\lambda_k(t)^p=\sum_{z\in D}f_z(t)^p$。在积分中用 Tonelli 交换非负和与积分；每根帐篷从零增长到 $h$ 再降回零，两边斜率绝对值为一，所以积分是 $2\int_0^h x^p\,dx=2h^{p+1}/(p+1)$。因此决定地景是否在 $L^p$ 中的是高度的 $(p+1)$ 次和，不是 $p$ 次和。新增的一次方来自帐篷本身的横向宽度随高度缩小。

## 19.2 从一份图匹配到各地景层的积分控制

给定一份部分匹配，对每个未匹配副本补上另一侧的零帐篷。对排序前后的非负序列，有
$$
\sum_k|\lambda_k^D(t)-\lambda_k^E(t)|^p
\le\sum_{\text{配成的帐篷对 }(f,g)}|f(t)-g(t)|^p.
\tag{19.2}
$$
在有限序列上，这是[第九章](09_persistence_landscapes_and_mean_stability.md)的排序不等式：若 $x_1\ge x_2$、$y_1\ge y_2$，按同序配对不会比交叉配对更贵，因为 $x\mapsto |x-y_2|^p-|x-y_1|^p$ 递增。对可数对列表，先排序其中前 $n$ 对，分别保留两列而不是随意截断原图。两边排序后的第 $k$ 值随 $n$ 增大而不减，且趋于完整第 $k$ 值（任意正的第 $k$ 值已由有限个候选读出）。在左侧对 $k$ 用 Fatou 不等式，右侧非负代价单调增长，得到（19.2）。随后还可对 $t$ 积分。

若一份匹配的最坏代价至多 $\delta$，每对帐篷满足 $\|f-g\|_\infty\le\delta$。对真实点对，这是端点移动的最大值界；对零帐篷则由删除代价就是高度得到。若两份高度为 $h,h'$（零帐篷高为零），写 $s=h+h'$，差的支撑长度至多 $2s$，点值差也不超过 $s$。于是
$$
\int |f-g|^p\le 2s\min(\delta,s)^p.
\tag{19.3}
$$
这个界不要求两杆在同一区间或同一个有界位置窗口。

**定理 19.2（瓶颈到积分地景的插值）。** 若 $1\le q<p+1$ 且 $\operatorname{Pers}_q(D)+\operatorname{Pers}_q(E)<\infty$，则
$$
\|\Lambda(D)-\Lambda(E)\|_p^p
\le 2^q\big(\operatorname{Pers}_q(D)+\operatorname{Pers}_q(E)\big)\,
d_{\mathrm B}(D,E)^{p+1-q}.
\tag{19.4}
$$

**证明。** 对 $s\le\delta$，有 $s^{p+1}\le\delta^{p+1-q}s^q$；对 $s\ge\delta$，有 $\delta^p s\le\delta^{p+1-q}s^q$，后一步用 $q\ge1$。因此（19.3）每对至多为 $2\delta^{p+1-q}s^q$。再用 $s^q\le2^{q-1}(h^q+(h')^q)$，结合（19.2）对所有对相加，每个高度的 $q$ 次幂最多进账一次。先令 $\delta>d_{\mathrm B}$ 并选最坏代价不超过该上界的匹配，再从上方取极限，得（19.4）。

这给的是由瓶颈差与低阶高度矩共同控制的 Hölder 指数 $(p+1-q)/p$。更靠近临界阶时，允许的小杆数更多，指数随之下降。

## 19.3 临界阶的反例与指数的尺度

令 $D_\epsilon$ 只有同位置、同高 $\epsilon$ 的 $N_\epsilon=\lfloor\epsilon^{-q}\rfloor$ 根杆，另图为空，$0<\epsilon<1$。此时 $d_{\mathrm B}=\epsilon$，$\operatorname{Pers}_q(D_\epsilon)=N_\epsilon\epsilon^q\to1$，但由（19.1）
$$
\|\Lambda(D_\epsilon)\|_p^p
\sim\frac{2}{p+1}\epsilon^{p+1-q}.
$$
所以在同样的统一 $q$ 次矩约束下，不能普遍提高（19.4）的指数。取临界值 $q=p+1$，还得到一列到空图的瓶颈距离趋零、$(p+1)$ 次高度和有界的有限图，而地景的积分范数不趋零。光知道积分范数有界不够：这一列的能量全被推向更矮、数目更多的层。若另有短杆尾部的一致可积性，才可以把这部分重新压小。

## 习题

<div data-mb-exercise="ch19-ex01">

**1.** 给两根高度分别为 $2,1$ 的杆。计算 $L^1$ 与 $L^2$ 地景范数；若把二者的支撑从完全分离改为部分重叠，此两个范数是否改变？

</div>

<div data-mb-exercise="ch19-ex02">

**2.** 设第 $j$ 根杆的高度为 $j^{-a}$，$a>0$，中心为 $j^2$。证明图属于 $\mathscr D_{\mathrm{van}}$，并找出它在 $L^p$ 中的充要条件。中心逃向无穷是否额外改变该条件？

</div>

<div data-mb-exercise="ch19-ex03">

**3.** 如果两图中的每根杆都不高于 $H$，用每对帐篷的支撑长度证明
$$
\|\Lambda(D)-\Lambda(E)\|_p\le (4H)^{1/p}W_p(D,E).
$$
这里将瓶颈代价换成逐对的哪一个量？

</div>

<div data-mb-exercise="ch19-ex04">

**4.** 写出一列瓶颈趋于空图、$L^2$ 地景范数恒定非零的有限图，且使它们的 $\operatorname{Pers}_3$ 恒为一。再比较其 $\operatorname{Pers}_2$ 是否有界。

</div>

<div data-mb-exercise="ch19-ex05">

**5.** 设 $d_{\mathrm B}(D_n,D)\to0$、两侧的 $\operatorname{Pers}_{p+1}$ 统一有界，并假定
$$
\sup_n\sum_{z\in D_n:\,h(z)\le\eta}h(z)^{p+1}\longrightarrow0\quad(\eta\downarrow0).
$$
证明 $\Lambda(D_n)\to\Lambda(D)$ 在 $L^p$ 中成立。提示：对瓶颈匹配，用高度和 $s$ 先分出一组小帐篷对，再用矩界数较大的对。

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
