# 第五章　让一个点反复向加权中心移动，为什么会收敛

在平面上放三个标记，位置分别是 $(0,0)$、$(3/4,0)$ 和 $(0,4/3)$。从原点出发，有个看似自然的走法：用目前到各标记的距离的倒数作权重，然后移到三个标记的加权平均位置。这样，近处的标记比远处的标记更能影响下一步。可是第一个标记就在脚下，零的倒数无从计算。即使修好了这一步，还有一个问题：位置一变，权重就得全部重算。反复移动，点会安定下来，还是会在几个位置之间来回？

第 4 章定义 4.1 把中心定为总欧氏距离最小的位置；命题 4.9 说明，逐坐标取中位数最小化的是另一种距离的总和。现在要找的是一种在整个平面上移动的办法。要证明这种走法能找到中心，先得弄清楚：权重虽然步步在变，有没有一个始终不变的目标，能被每一步压低？

## 5.1 先把零距离处的尖点磨平

把原距离 $r$ 看成直角三角形的一条直角边，再加一条固定长度为 $\varepsilon$ 的直角边。斜边长 $\sqrt{r^2+\varepsilon^2}$ 可以代替 $r$。即使两点重合，这个量也不为零。我们不只用它来计算权重，还把它放进要最小化的和式。

**定义 5.1（总距离与平滑总距离）。** 设 $n,d$ 为正整数，$a_1,\ldots,a_n\in\mathbb R^d$ 为样本点，允许重复。用 $\|\cdot\|$ 表示欧氏范数。对 $x\in\mathbb R^d$ 和 $\varepsilon>0$，定义
$$
F(x)=\sum_{i=1}^n\|x-a_i\|,
\qquad
F_\varepsilon(x)=\sum_{i=1}^n\sqrt{\|x-a_i\|^2+\varepsilon^2}.
$$
$F$ 在 $\mathbb R^d$ 上的任一全局最小点称为这组样本的几何中位数。

平滑不仅使观测点处的梯度有了定义，还带来一项便利：即使样本全落在一条直线上，平滑后的中心也只有一个。

**命题 5.2（平滑目标的唯一最小点）。** 设 $n,d\ge 1$ 为整数，$a_1,\ldots,a_n\in\mathbb R^d$，且 $\varepsilon>0$。定义 5.1 中的 $F$ 取得最小值，$F_\varepsilon$ 在 $\mathbb R^d$ 上可微、严格凸，并有唯一最小点 $x_\varepsilon$。任意 $x\in\mathbb R^d$ 满足 $x=x_\varepsilon$，当且仅当
$$
\nabla F_\varepsilon(x)
=\sum_{i=1}^n\frac{x-a_i}{\sqrt{\|x-a_i\|^2+\varepsilon^2}}
=0.
$$

**证明。** 第 $i$ 个平滑距离项是向量 $(x-a_i,\varepsilon)$ 在 $\mathbb R^{d+1}$ 中的欧氏范数。若 $x\ne y$，则 $(x-a_i,\varepsilon)$ 和 $(y-a_i,\varepsilon)$ 不可能同向成比例：末坐标都是 $\varepsilon>0$，比例只能是 $1$，那又会推出 $x=y$。因此，对 $0<t<1$，这两个向量按权重 $1-t,t$ 相加时，欧氏范数的三角不等式严格成立。相加后的向量正是 $((1-t)x+ty-a_i,\varepsilon)$。所以每一项都严格凸，求和仍严格凸。

原目标 $F$ 的最小值由命题 4.2 保证存在。该命题中的三角不等式估计也给出
$$
F_\varepsilon(x)\ge F(x)\ge n\|x\|-\sum_{i=1}^n\|a_i\|.
$$
取一个足够大的闭球，使球外的下界大于 $F_\varepsilon(0)$。$F_\varepsilon$ 连续，在闭球上取到最小值，故也在全空间取到最小值。严格凸性排除了两个不同的最小点。

根号内始终为正，链式法则给出所列梯度式。在全空间的最小点处，每个方向的导数都为零，故梯度为零。反过来，由凸性，对任意 $y\in\mathbb R^d$ 和 $0<t<1$，
$$
F_\varepsilon(y)-F_\varepsilon(x)
\ge \frac{F_\varepsilon(x+t(y-x))-F_\varepsilon(x)}{t}.
$$
令 $t\downarrow0$，右边趋于 $\nabla F_\varepsilon(x)\cdot(y-x)$。若梯度为零，$F_\varepsilon(y)\ge F_\varepsilon(x)$ 对所有 $y$ 成立，于是 $x=x_\varepsilon$。

梯度式也说明，平滑距离并不等同于平方距离。原距离为 $r$ 时，单项梯度的长度是 $r/\sqrt{r^2+\varepsilon^2}$，不超过 $1$。当 $r$ 远大于 $\varepsilon$，这个长度接近 $1$，而不是随距离继续增大。

## 5.2 用贴住目标的二次式走一步

直接最小化 $F_\varepsilon$，难处在于每个平方距离都在根号里。如果把平方根换成关于根号内变量的一条直线，位置变量就只出现在二次项中。不过，随便找一条近似直线并不能保证下降：它必须处处在平方根图像上方，又在当前位置对应的那一点贴住图像。

**引理 5.3（平方根的切线不等式）。** 对任意实数 $s\ge0$ 和 $t>0$，
$$
\sqrt{s}\le \sqrt{t}+\frac{s-t}{2\sqrt{t}},
$$
且等号当且仅当 $s=t$。

**证明。** 右边减去左边等于 $(\sqrt{s}-\sqrt{t})^2/(2\sqrt{t})$。分母为正，分子非负，而且分子恰在 $s=t$ 时为零。

把 $t$ 取为当前位置对应的平方距离加上 $\varepsilon^2$。切线的斜率就是该处平滑距离的倒数再乘以 $1/2$。于是，开头设想的倒数权重有了来由。

**定义 5.4（权重、二次式与更新）。** 在定义 5.1 的条件下固定 $\varepsilon>0$。对当前位置 $x\in\mathbb R^d$，设
$$
w_i(x)=\frac{1}{\sqrt{\|x-a_i\|^2+\varepsilon^2}}
\quad (1\le i\le n),\qquad
W(x)=\sum_{i=1}^n w_i(x),\qquad
T_\varepsilon(x)=\frac{\sum_{i=1}^n w_i(x)a_i}{W(x)}.
$$
各权重均为正，因而 $W(x)>0$。对候选位置 $y\in\mathbb R^d$，定义
$$
Q_\varepsilon(y\mid x)
=F_\varepsilon(x)+\frac12\sum_{i=1}^n
w_i(x)\bigl(\|y-a_i\|^2-\|x-a_i\|^2\bigr).
$$

**命题 5.5（一次更新的下降量）。** 设 $n,d\ge1$ 为整数，$a_1,\ldots,a_n\in\mathbb R^d$，且 $\varepsilon>0$。对任意 $x\in\mathbb R^d$，定义 5.4 中的 $Q_\varepsilon(\cdot\mid x)$ 在全空间上界住 $F_\varepsilon$，并在 $x$ 处与它取相同的值。该二次式的唯一最小点是 $T_\varepsilon(x)$，且
$$
F_\varepsilon(x)-F_\varepsilon(T_\varepsilon(x))
\ge \frac{W(x)}2\|x-T_\varepsilon(x)\|^2.
\tag{5.1}
$$
特别地，只要位置发生改变，$F_\varepsilon$ 就严格下降。

**证明。** 对第 $i$ 项，在引理 5.3 中代入 $s=\|y-a_i\|^2+\varepsilon^2$、$t=\|x-a_i\|^2+\varepsilon^2$。这里 $t>0$。求和得 $F_\varepsilon(y)\le Q_\varepsilon(y\mid x)$，而 $y=x$ 时各项都取等。

令 $b=T_\varepsilon(x)$。由定义 5.4，$\sum_i w_i(x)(b-a_i)=0$。把 $y-a_i$ 写成 $(y-b)+(b-a_i)$ 后展开平方，交叉项求和为零，得到
$$
Q_\varepsilon(y\mid x)=Q_\varepsilon(b\mid x)+\frac{W(x)}2\|y-b\|^2.
$$
因为 $W(x)>0$，该式只在 $y=b$ 处最小。再用 $F_\varepsilon(x)=Q_\varepsilon(x\mid x)$ 和 $F_\varepsilon(b)\le Q_\varepsilon(b\mid x)$，便得到式 (5.1)。

**例 5.6（从一个观测点出发）。** 对样本 $(0,0)$、$(3/4,0)$、$(0,4/3)$，取 $\varepsilon=1$，由 $x_0=(0,0)$ 出发。求第一步的位置，并在不直接计算新位置的总距离的情况下验证下降。

**解。** 原点处的三个平滑距离分别为 $1,5/4,5/3$。对应权重为 $1,4/5,3/5$，权重和为 $12/5$。因此
$$
x_1=T_1(x_0)=\frac{(3/5,4/5)}{12/5}=(1/4,1/3).
$$
由命题 5.5，下降量至少为
$$
\frac{12/5}{2}\left(\frac1{16}+\frac1{9}\right)=\frac5{24}.
$$
原来的值是 $F_1(x_0)=47/12$，所以 $F_1(x_1)\le 89/24<47/12$。接下来若再走一步，要用 $x_1$ 重算权重，而不是继续拿原点处的权重作平均。这就是迭代重加权：每一步换一个二次上界，但它们贴住的是同一个 $F_1$。

## 5.3 值降下去，点也会收敛吗

函数值不断下降，并不直接说明位置会靠拢。不同位置可能取到同一个函数值。这里还要用到更新式的两条信息：第一步就把位置送进样本围成的凸包；而一旦某一步前后的函数值相同，下降式就不允许位置再变。

**定理 5.7（固定平滑量时全列收敛）。** 设 $n,d\ge1$ 为整数，$a_1,\ldots,a_n\in\mathbb R^d$，固定 $\varepsilon>0$，令 $K=\operatorname{conv}\{a_1,\ldots,a_n\}$ 为样本凸包。从任意 $x_0\in\mathbb R^d$ 出发，按定义 5.4 生成 $x_{k+1}=T_\varepsilon(x_k)$，$k=0,1,\ldots$。则每个 $k\ge1$ 都有 $x_k\in K$，且 $F_\varepsilon(x_k)$ 单调不增。序列的每个聚点都满足 $\nabla F_\varepsilon(x)=0$，全列收敛到命题 5.2 中的唯一最小点 $x_\varepsilon\in K$。

**证明。** 更新式中的归一化权重 $w_i(x)/W(x)$ 都为正，且和为 $1$，故 $T_\varepsilon(x)$ 是样本点的凸组合，总在 $K$ 内。非负且和为 $1$ 的系数向量在 $\mathbb R^n$ 中构成闭有界集，因而是紧集。$K$ 是这个紧集在连续映射 $\lambda\mapsto\sum_i\lambda_i a_i$ 下的像，所以也是紧集。即使样本凸包只是一条线段或一个点，这个论证仍适用。

由命题 5.5，$F_\varepsilon(x_k)$ 单调不增，且它由 $n\varepsilon$ 下界住，故有极限 $L$。取任意一个收敛子列 $x_{k_j}\to z$。权重连续且 $W$ 处处为正，所以 $T_\varepsilon$ 连续，于是 $x_{k_j+1}\to T_\varepsilon(z)$。两列对应的函数值都趋于 $L$，由 $F_\varepsilon$ 的连续性，
$$
F_\varepsilon(z)=L=F_\varepsilon(T_\varepsilon(z)).
$$
把 $x=z$ 代入式 (5.1)，因 $W(z)>0$，只能有 $z=T_\varepsilon(z)$。

由命题 5.2 的梯度公式和定义 5.4，对任意 $x\in\mathbb R^d$，
$$
\nabla F_\varepsilon(x)=W(x)\bigl(x-T_\varepsilon(x)\bigr).
$$
因此 $z$ 满足一阶条件，由命题 5.2 必有 $z=x_\varepsilon$。紧性保证至少有一个聚点，故 $x_\varepsilon\in K$。若全列不趋于 $x_\varepsilon$，就有无穷多项与它的距离至少为某个 $\delta>0$。这些项仍可在 $K$ 中抽出收敛子列，其极限与 $x_\varepsilon$ 的距离也至少为 $\delta$，这与所有聚点都等于 $x_\varepsilon$ 矛盾。

## 5.4 平滑量撤去之后

固定 $\varepsilon$ 时，迭代找的是平滑目标的最小点，还不是原问题的答案。现在要比较不同 $\varepsilon$ 下的最小点。只知道每个固定位置处的平滑误差趋于零还不够，因为最小点本身也在移动。好在这里可以用同一个误差上界，管住所有位置。

**定理 5.8（平滑中心回到唯一几何中位数）。** 设 $n,d\ge1$ 为整数，$a_1,\ldots,a_n\in\mathbb R^d$，按定义 5.1 记 $F,F_\varepsilon$。对任意 $\varepsilon>0$ 和 $x\in\mathbb R^d$，有
$$
0\le F_\varepsilon(x)-F(x)\le n\varepsilon.
$$
若 $F$ 在 $\mathbb R^d$ 上有唯一最小点 $m$，则命题 5.2 中的最小点满足 $x_\varepsilon\to m$，当 $\varepsilon\downarrow0$。特别地，样本不全落在同一条仿射直线上时，该结论适用。

**证明。** 对 $r\ge0$，比较平方可得 $r\le\sqrt{r^2+\varepsilon^2}\le r+\varepsilon$。逐项相加即得一致误差界。用它分别比较 $x_\varepsilon$ 和 $m$ 处的值，有
$$
F(m)\le F(x_\varepsilon)\le F_\varepsilon(x_\varepsilon)
\le F_\varepsilon(m)\le F(m)+n\varepsilon.
$$

由定理 5.7，所有 $x_\varepsilon$ 都在同一个紧集 $K$ 内。任给 $\delta>0$，考察 $K$ 内与 $m$ 的距离至少为 $\delta$ 的点。若没有这样的点，所有 $x_\varepsilon$ 都已在所需范围内。否则，这些点构成非空紧集，连续函数 $F(x)-F(m)$ 在其上取得最小值。由于 $m$ 是唯一最小点，这个最小值 $\eta_\delta$ 为正。只要 $n\varepsilon<\eta_\delta$，上面的夹逼就排除了 $x_\varepsilon$ 落在这个集合中的可能。因此 $\|x_\varepsilon-m\|<\delta$，所求极限成立。

最后，样本不共线时的唯一性正是命题 4.3 的结论。

**例 5.9（边界反例：不能任意指定极限）。** 设 $a_1=(-2,1)$、$a_2=(4,1)$。求原目标的全体最小点，以及每个 $\varepsilon>0$ 下的平滑最小点。

**解。** 采用第 4 章例 4.4 的两点距离判据：$F(x)\ge\|a_2-a_1\|=6$，取等当且仅当 $x$ 在线段 $[a_1,a_2]$ 上。在线段中点 $c=(1,1)$，两个平滑距离相等，而 $c-a_1$ 与 $c-a_2$ 互为相反向量。由命题 5.2，$\nabla F_\varepsilon(c)=0$，故每个 $\varepsilon>0$ 都有 $x_\varepsilon=c$。

这个例子中平滑中心有极限，却不会趋向任意指定的几何中位数，例如端点 $a_1$。一致误差界控制的是总距离值，并不替我们区分取到同一最小值的点。还要分清两个极限：定理 5.7 固定平滑量，让迭代步数趋于无穷；定理 5.8 比较的是各个平滑问题已经求得的最小点。它们没有给出每走一步就调小平滑量时的收敛保证。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（重复观测）。** 在一维取样本 $0,0,3$。令 $\varepsilon=4$、$x_0=0$，计算 $x_1$，并用命题 5.5 给出 $F_4(x_1)$ 的一个严格小于 $F_4(x_0)$ 的上界。再证明：对每个 $\varepsilon>0$，平滑最小点 $x_\varepsilon$ 都在 $(0,3)$ 内，但当 $\varepsilon\downarrow0$ 时，$x_\varepsilon\to0$。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（步长的平方和）。** 在定理 5.7 的条件下，令 $D=\max_{1\le i,j\le n}\|a_i-a_j\|$。证明
$$
\sum_{k=1}^{\infty}\|x_{k+1}-x_k\|^2
\le \frac{2\sqrt{D^2+\varepsilon^2}}{n}
\bigl(F_\varepsilon(x_1)-n\varepsilon\bigr).
$$
为什么仅凭步长平方和有限，不能断定步长之和也有限？

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（一步走多远）。** 固定 $\varepsilon>0$。在当前位置 $x$，记 $b=T_\varepsilon(x)$，把候选下一点改为 $y=x+\lambda(b-x)$。证明当 $0<\lambda<2$ 且 $x\ne b$ 时，$F_\varepsilon(y)<F_\varepsilon(x)$。给出一个例子，说明 $\lambda=2$ 时不能保证严格下降，$\lambda>2$ 时甚至可能上升。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（平滑量很大时）。** 对定义 5.1 中任意一组固定样本，证明 $x_\varepsilon$ 在 $\varepsilon\to+\infty$ 时趋向算术平均 $\frac1n\sum_{i=1}^n a_i$。提示：在 $x_\varepsilon$ 处，把更新式中的所有权重同乘 $\varepsilon$。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（最小点是一个区间时）。** 在一维取样本 $0,0,1,3$。求全体几何中位数。证明当 $\varepsilon\downarrow0$ 时，平滑最小点趋于这个区间内的一点 $\xi$，且 $\xi$ 严格大于区间中点。写出确定 $\xi$ 的方程，不必求出数值。提示：在固定的 $t\in(0,1)$ 处考察 $F_\varepsilon'(t)/\varepsilon^2$。

</div>
