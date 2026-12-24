# 第十七章　看的是一大片能级时，总数约束删掉哪一份涨落

只看少数能级，固定总数几乎看不出来；把能级分成几大片之后，一个块多占的粒子却一定得由别处补回。各块的平均占据仍能用巨正则变量来定位，但波动不能直接照搬。下面从整数格点的条件分布推出一个具体的高斯协方差：独立模型中的一份总数涨落被整块扣掉。因此，两个大块之间虽没有直接相互作用，它们的计数也会呈现负相关。

## 17.1 把块涨落的格点放在同一把尺上

沿用上一章的放置：独立 Bernoulli 占据，选择逸度令 $\mathbb ES=N$，固定 $S=N$ 给正则系综。把能级分为固定数目 $r\ge2$ 个不交且覆盖全部的块 $A_1,\ldots,A_r$。记 $S_j$ 为块粒子数、$\mu_j=\mathbb ES_j$、$V_j=\operatorname{Var}S_j$，并假设
$$
V=\sum_j V_j\to\infty,\qquad V_j/V\to\theta_j>0 \quad (1\le j\le r).
$$
于是 $\sum_j\theta_j=1$。定义 $X_j=(S_j-\mu_j)/\sqrt V$；在条件 $S=N$ 下有 $\sum_jX_j=0$，因此只需看前 $r-1$ 个。

**定理 17.1（固定粒子总数的块高斯极限）。** 在正则系综中，$X=(X_1,\ldots,X_r)$ 弱收敛到零均值高斯向量，其协方差为
$$
C=\operatorname{diag}(\theta_1,\ldots,\theta_r)-\theta\theta^T,
\qquad \theta=(\theta_1,\ldots,\theta_r)^T .
\tag{17.1}
$$
它支撑在 $\sum_j x_j=0$ 的超平面上；一阶矩与二阶矩亦收敛。

**证明。** 在给定前 $r-1$ 个块总数 $s_j$ 后，令 $s_r=N-\sum_{j<r}s_j$。由独立性，条件概率是 $\prod_{j=1}^r\Pr(S_j=s_j)/\Pr(S=N)$。令 $x_j=(s_j-\mu_j)/\sqrt V$。对前 $r-1$ 个坐标的固定紧集，有 $x_r=-\sum_{j<r}x_j$ 也有界。上一章的局部极限在这个紧集上一致给出
$$
V^{(r-1)/2}\Pr(S_1=s_1,\ldots,S_{r-1}=s_{r-1}\mid S=N)
\longrightarrow
\frac{\exp\!\left[-\frac12\left(\sum_{j<r}\frac{x_j^2}{\theta_j}
+\frac{(\sum_{j<r}x_j)^2}{\theta_r}\right)\right]}
{(2\pi)^{(r-1)/2}\sqrt{\prod_{j=1}^r\theta_j}},
\tag{17.2}
$$
意思是左边与以该格点 $x$ 代入右边的差，一致趋于零。

为将格点结果搬成概率极限，先在紧支撑的连续测试函数上作网格间距 $1/\sqrt V$ 的 Riemann 和。尾部也要控制。任取一个块 $j$，其他块的和仍为独立 Bernoulli 和，方差是 $(1-\theta_j+o(1))V$。由（16.1），它的所有格点概率都有 $O(V^{-1/2})$ 的上界，而 $\Pr(S=N)\sim(2\pi V)^{-1/2}$。因此对某个与尺寸无关的 $K$，任意 $s$ 满足
$$
\Pr(S_j=s\mid S=N)\le K\,\Pr(S_j=s).
\tag{17.3}
$$
这让条件下的 $X_j$ 二阶矩一致有界，给紧性，于是紧支撑的测试可推广到有界连续测试。进一步，独立中心化 Bernoulli 和的四阶矩不超过 $V_j+3V_j^2$（只剩单项四次矩和成对的方差积）；结合（17.3），条件下每个 $X_j$ 四阶矩也一致有界。因此一阶与二阶矩可随弱收敛搬到极限。

最后，前 $r-1$ 个坐标的指数二次型矩阵是 $\operatorname{diag}(1/\theta_j)_{j<r}+\mathbf1\mathbf1^T/\theta_r$，其逆为 $\operatorname{diag}(\theta_j)_{j<r}-(\theta_j\theta_k)_{j,k<r}$（直接相乘可核对）。由 $x_r=-\sum_{j<r}x_j$ 补出最后一行、列就是（17.1）。该矩阵的行和零，符合总粒子数固定的约束。

## 17.2 哪些观察量还能看见原来的方差

独立块模型下，尺度 $\sqrt V$ 的极限协方差为 $\operatorname{diag}(\theta)$。现在对任意实系数 $u_1,\ldots,u_r$，正则系综中的极限方差为
$$
\sum_j\theta_j u_j^2-\left(\sum_j\theta_j u_j\right)^2.
$$
当 $u_j$ 全相同，这个量为零，因为观察的是固定的总数。当 $\sum_j\theta_j u_j=0$，修正项为零，这个加权对比仍有独立模型所给的极限方差。在两块情形，两块同尺度的极限方差都是 $\theta_1(1-\theta_1)$，交叉协方差是它的负值，正好反映一个块多出来的粒子数要由另一块减去。

这里分块的是单粒子**能级**，从独立占据出发后再作总数条件化；它不是第八章对空间位置窗口采用的行列式计数。对位置格子或其他重叠观测，不能只把能级名换成位置名而沿用（17.1）。

## 习题

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 对两个方差占比为 $\theta$、$1-\theta$ 的块，用（17.2）直接求第一个块的单变量极限方差，并解释交叉协方差的符号。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 设全部能级同权，固定 $N$，某一块含 $k$ 个能级。用上一章的两占据协方差求该块的精确方差。若 $N/m\to\rho\in(0,1)$、$k/m\to\theta\in(0,1)$，核对定理 17.1。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 设 $D=\operatorname{diag}(\theta_1,\ldots,\theta_{r-1})$，$u=D\mathbf1$。直接验证 $D-u u^T$ 是 $D^{-1}+\mathbf1\mathbf1^T/\theta_r$ 的逆，并算前者的行列式，核对（17.2）的归一化常数。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 三块方差占比为 $(1/5,1/5,3/5)$。写出（17.1）的矩阵，并分别求 $X_1-X_2$ 与 $X_1+X_2$ 的极限方差。哪个量保留了独立模型下的方差？

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 将任意实系数向量 $u$ 拆成与 $\theta$ 加权均值为零的部分与一个常量向量。说明这个拆法为何精确地把“总数约束删掉哪一项波动”说清楚，并证明（17.1）只有一个零方向。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
