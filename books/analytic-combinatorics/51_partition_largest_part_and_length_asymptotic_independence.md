# 第五十一章　分拆的最长行和最高列：边际相同，极限却彼此独立

Ferrers 图的最长一行与总行数通过转置互换，所以二者各自有相同的 Gumbel 极限。它们是在同一张面积固定的图上读出的两个量，光靠转置并不能证明独立。真正可用的区别是：决定最长行的是极少数很大的部件；决定总行数波动的主要是远小得多的部件。若把总行数中来自其余大小的部分换成一项常数，归一化误差会消失。于是两端的观测分离，在联合条件转移之后才得到渐近独立。

## 51.1 把总部件数的尾部换成平均数

令 $J=\sum_{j\ge1}X_j$ 为总部件数，取 $K=\lfloor t^{-1/4}\rfloor$，定义

$$
 V_t=t\sum_{j>K}(X_j-\mathbb E_tX_j).
$$

**引理。** 对每个固定 $\varepsilon>0$，有 $\Pr_t(|V_t|>\varepsilon)\le2\exp(-c_\varepsilon K)$（充分小的 $t$）。因此在给定 $S=n$ 后也有 $V_t\to0$ 依概率。

**证明。** 取实数 $b$ 且 $|b|\le K/2$。因 $j>K$，每项的指数母函数在使用的范围内存在。展开几何对数母函数并减去一阶项，有

$$
 \log\mathbb E_t\exp(b V_t)
   =\sum_{\substack{j>K\\k\ge1}}
        \frac{\mathrm e^{-tjk}}{k}
                 (\mathrm e^{bt k}-1-bt k)
 \le C b^2 t^2 \sum_{j>K}\sum_{k\ge1}k\mathrm e^{-t(j-|b|)k}.
$$

内和为 $\mathrm e^{-w}/(1-\mathrm e^{-w})^2$，其中 $w=t(j-|b|)$。因 $\mathrm e^{w/2}-\mathrm e^{-w/2}\ge w$，内和至多 $w^{-2}$。故右边至多 $C b^2\sum_{j>K}(j-|b|)^{-2}\le C' b^2/K$。取 $|b|=cK$，其中 $c>0$ 足够小且 $c\le1/2$，使 $\varepsilon c-C'c^2>0$，用指数 Markov 分别估计正负两侧便得。条件化时，概率至多除以 $\Pr_t(S=n)\asymp t^{3/2}$；$K\asymp t^{-1/4}$ 使指数尾仍趋零。

所以无条件和条件模型里，都可以用

$$
 U_t=t\sum_{j\le K}X_j+t\mathbb E_t\sum_{j>K}X_j-\log(1/t)
$$

近似归一化总部件数 $tJ-\log(1/t)$。二者的差就是 $V_t$，而 $U_t$ 只依赖小部件记录。尾部平均数虽然并不为零，却是固定的移位，不再提供随机波动。

## 51.2 独立性不是对称性送来的

**定理。** 对均匀 $n$ 分拆，令 $L_n$、$J_n$ 分别为最大部件与总部件数，取 $t=\sqrt{A/n}$。则

$$
 (tL_n-\log(1/t),\ tJ_n-\log(1/t))
$$

依分布收敛到两个相互独立的标准 Gumbel 变量。

**证明。** 置 $\Lambda(y)=\exp(-\mathrm e^{-y})$。先看未条件的 Boltzmann 分布：每份分拆的权只依赖于总和，Ferrers 转置保持总和，故未条件的 $L$ 和 $J$ 同分布。由[最大部件的乘积计算](46_integer_partition_largest_part_erdos_lehner.md)，两个归一化量的无条件边际都趋于 $\Lambda$，而引理说明 $U_t$ 也有同一极限。

对任意固定 $u,y$，事件 $\{U_t\le u\}$ 只依赖 $j\le K$ 的重数，事件 $\{tL-\log(1/t)\le y\}$ 只依赖 $j>m_t(y)$ 的重数。在无条件模型它们独立，联合概率趋于 $\Lambda(u)\Lambda(y)$。由于 $K=\lfloor t^{-1/4}\rfloor=o(t^{-1/2})$，[两端联合转移](50_partition_small_and_extreme_parts_joint_transfer.md)允许把这一联合概率转到给定 $S=n$ 的模型。最后在条件模型里用引理将 $U_t$ 换回 $tJ_n-\log(1/t)$：对任意小的 $\varepsilon$，除一个趋零事件外，两阈值只差 $\varepsilon$，由极限分布的连续性让 $\varepsilon$ 归零即可。由此所有联合分布函数值都趋于乘积。

## 51.3 两条边的差还有一个简单极限

若 $G_1,G_2$ 为独立标准 Gumbel，则 $E_i=\exp(-G_i)$ 独立且是速率一的指数变量。故对实数 $z$，

$$
 \Pr(G_1-G_2\le z)=\Pr(E_2\le\mathrm e^zE_1)
                 =1-\int_0^\infty \mathrm e^{-x}\mathrm e^{-\mathrm e^z x}\,dx
                 =\frac1{1+\mathrm e^{-z}}.
$$

因此 $t(L_n-J_n)$ 趋于这个 logistic 分布。可见渐近独立不只是一句对称的直觉，还实际决定了最长行与最高列相减后的波动。原来固定面积的几何约束没有消失；它只是不会在这两种极值尺度之间留下可见的相关。

## 习题

<div data-mb-exercise="ch51-ex01">

证明对 $j>K$ 且 $|b|\le K/2$，有 $j-|b|\ge j/2$，从而 $\sum_{j>K}(j-|b|)^{-2}\le4/K$。说明这个界怎样选择指数 Markov 参数来得到 $\exp(-c_\varepsilon K)$ 的概率。

</div>

<div data-mb-exercise="ch51-ex02">

若不把总部件数尾端换成 $\mathbb E_t\sum_{j>K}X_j$、而是直接丢掉它，为什么未必能保持同一中心？写出正文中真正趋于零的随机量。

</div>

<div data-mb-exercise="ch51-ex03">

由联合极限求两条归一化边长度的较大者不超过 $y$ 的极限概率。再把这一分布写成标准 Gumbel 的一个常数平移。

</div>

<div data-mb-exercise="ch51-ex04">

对任意 $n\ge2$，用两件可能发生的边界事件证明 $L_n,J_n$ 在有限样本下不独立。解释这与归一化后的联合极限没有矛盾。

</div>

<div data-mb-exercise="ch51-ex05">

求 $t|L_n-J_n|$ 的分布极限，并写出对 $z\ge0$ 的分布函数。

</div>
