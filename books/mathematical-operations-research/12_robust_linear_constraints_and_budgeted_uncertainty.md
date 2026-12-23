# 第十二章　把每个误差都算进去，还是只防最坏的几项

仓库要分配两类货物的库位，每箱实际占用比标称值稍有浮动。若所有误差都能同时取到最大值，就应按最坏的总占用留出余量；若已知只有少量误差会同时达到上限，逐项加满又会浪费库位。这两种说法区别不在求解器，而在允许的误差集合。本章把「对每种允许的误差都可行」改写为一个普通线性规划，并解释为什么有限误差预算恰好挑出影响最大的几项。

## 12.1　不确定系数为何只需要一个支持函数

考虑约束 $(\bar a+D\xi)^{\mathsf T}x\le b$。决策向量 $x$ 先选；$\bar a\in\mathbb R^d,\ D\in\mathbb R^{d\times k}$ 是固定的，而 $\xi$ 可以取集合 $\mathcal U\subseteq\mathbb R^k$ 中任意值。对非空紧集定义
$$
h_{\mathcal U}(u)=\max_{\xi\in\mathcal U}u^{\mathsf T}\xi,
$$
称为支持函数。由于最坏情形只影响这一线性组合，鲁棒约束正是 $\bar a^{\mathsf T}x+h_{\mathcal U}(D^{\mathsf T}x)\le b$。

**定理 12.1。** 设 $\mathcal U=\{\xi:R\xi\le r\}$ 非空且有界，$\xi$ 没有其他符号约定。那么鲁棒约束等价于存在 $\lambda\ge0$ 使
$$
R^{\mathsf T}\lambda=D^{\mathsf T}x,\qquad
\bar a^{\mathsf T}x+r^{\mathsf T}\lambda\le b.
$$
每条不确定约束可各用一组这样的辅助变量。

**证明。** 对固定 $x$，内层最大化问题以 $\xi$ 为自由变量，其对偶是
$$
\min_{\lambda\ge0}\{r^{\mathsf T}\lambda:R^{\mathsf T}\lambda=D^{\mathsf T}x\}.
$$
$\mathcal U$ 非空有界，内层线性目标有有限最优解；线性规划强对偶性保证对偶最优解存在且值相同。因此若鲁棒约束成立，取这个对偶最优解即可。反过来任意这样的 $\lambda$ 都满足 $(D^{\mathsf T}x)^{\mathsf T}\xi=\lambda^{\mathsf T}R\xi\le\lambda^{\mathsf T}r$，所以证书有效。对于多行约束，「对所有误差，所有行成立」等价于「每一行对所有误差成立」；没有必要用同一个误差向量同时达到各行的最坏值，也没有必要令各行共享同一 $\lambda$。$\square$

例如 $\mathcal U=[-1,1]^k$ 时，每个误差可独立沿本项不利的符号变化，故 $h_{\mathcal U}(u)=\sum_j|u_j|$。若误差之间只能一起变化，就不能把单项最坏误差分别取到再相加。

## 12.2　误差预算允许几个系数一起偏离

令 $0\le\Gamma\le k$ 为误差预算，取
$$
\mathcal U_\Gamma=\left\{\xi:|\xi_j|\le1,\ \sum_{j=1}^k|\xi_j|\le\Gamma\right\}.
$$
记 $s_{(1)}\ge\cdots\ge s_{(k)}$ 为 $s_j=|u_j|$ 排成的降序，令 $g=\lfloor\Gamma\rfloor$。

**定理 12.2。** 若 $g<k$，则
$$
h_{\mathcal U_\Gamma}(u)=\sum_{j=1}^g s_{(j)}+(\Gamma-g)s_{(g+1)}.
$$
若 $\Gamma=k$，右端是全体 $s_j$ 的和。对所有 $\Gamma\in[0,k]$，又有等价式
$$
h_{\mathcal U_\Gamma}(u)=\min_{\tau\ge0}\left(\Gamma\tau+\sum_{j=1}^k(s_j-\tau)_+\right),
\qquad z_+=\max\{z,0\}.
$$

**证明。** 对任意可行 $\xi$，令 $z_j=|\xi_j|$。反过来，给定 $0\le z_j\le1$、$\sum z_j\le\Gamma$，令 $\xi_j$ 沿 $u_j$ 的符号取幅值 $z_j$，便达到 $\sum_j s_jz_j$。对任意 $\tau\ge0$，
$$
\sum_j s_jz_j
=\tau\sum_jz_j+\sum_j(s_j-\tau)z_j
\le \Gamma\tau+\sum_j(s_j-\tau)_+.
$$
给排序前 $g$ 项取 $z_j=1$，给下一项取 $\Gamma-g$，其余取零；同时令 $\tau=s_{(g+1)}$，就使上式取等。若相邻值相等，任意打破并列的排序都有效；$\Gamma=0$ 时取 $\tau=\max_j s_j$，而 $\Gamma=k$ 时令所有 $z_j=1,\tau=0$。$\square$

从最后的最小值形式可直接建模，不必事先知道随 $x$ 变化的排序。令 $u=D^{\mathsf T}x$，加入 $\tau\ge0$ 和 $p_j\ge0,\ p_j\ge u_j-\tau,\ p_j\ge -u_j-\tau$，然后要求
$$
\bar a^{\mathsf T}x+\Gamma\tau+\sum_jp_j\le b.
$$
一方面每组辅助变量给出一个合法上界；另一方面可以选最小值处的 $\tau$ 并取 $p_j=(|u_j|-\tau)_+$，所以没有引入保守近似。

**例 12.3。** 若当前决策对应三项误差贡献 $u=(5,-3,2)$，$\Gamma=1.6$ 时最坏增量为 $5+0.6\cdot3=6.8$；沿 $\xi=(1,-0.6,0)$ 就能达到。把三项都取满则得到 $10$，那是预算三的答案，不是把同一个问题算得更精细。

## 12.3　习题

<div data-mb-exercise="ch12-ex01">

**1.** 设 $\bar a=(1,2)$、$D=\operatorname{diag}(2,1)$、$b=8$、$\mathcal U=[-1,1]^2$。写出鲁棒约束，并判断 $x=(-1,2)$、$x=(1,2)$ 是否可行。

</div>

<div data-mb-exercise="ch12-ex02">

**2.** 取 $\xi_1,\xi_2\ge0,\ \xi_1+2\xi_2\le2$，求方向 $(3,4)$ 的支持值，给出一个达到上界的误差，再给一个不等式证书。

</div>

<div data-mb-exercise="ch12-ex03">

**3.** 取 $u=(4,-3,1)$、$\Gamma=3/2$。分别用一个可行误差和一个可行的阈值证书核对支持值。若前两项绝对值并列，最优误差必须唯一吗？

</div>

<div data-mb-exercise="ch12-ex04">

**4.** 设 $x_1,x_2\ge0$，已有标称约束 $x_1+x_2\le6$。若再加 $D=I$ 的误差、预算取一，最大可行总量与分配是什么？把预算改成二后重新求最大值。

</div>

<div data-mb-exercise="ch12-ex05">

**5.** 对同升同降的误差 $\mathcal U=\{(t,t):|t|\le1\}$，求一般方向 $u$ 的支持函数。与独立盒 $\mathcal U=[-1,1]^2$ 比较方向 $(4,-4)$，解释为何独立盒多算了什么。

</div>

[查看本章题解](SOLUTIONS.md#第十二章)
