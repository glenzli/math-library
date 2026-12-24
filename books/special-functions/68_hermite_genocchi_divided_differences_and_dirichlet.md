# 第六十八章　Hermite–Genocchi 递推与 Dirichlet 差商积分

前章刻画了均匀 Dirichlet 加权和的分段多项式密度。现在反过来从高阶差商出发，通过一个精确的单纯形积分表达式将离散节点上的差分与随机均值上的导数联系起来。这就是 Hermite–Genocchi 公式。它不仅为差商的符号、上下界及节点重合时的行为提供直接解释，还为下一章的整数形状 Dirichlet 积分计算提供工具。

## 68.1 差商及递推

设实函数 $f$ 定义于包含所有节点的区间 $I$，先取两两不同实节点 $x_0,\ldots,x_m\in I$。差商由下列递推确定：

$$
f[x_0]=f(x_0),\quad
f[x_0,\ldots,x_m]=
\frac{f[x_1,\ldots,x_m]-f[x_0,\ldots,x_{m-1}]}{x_m-x_0}.
$$

也可将它表示为 Lagrange 插值多项式的最高次系数：

$$
f[x_0,\ldots,x_m]=\sum_{i=0}^m
\frac{f(x_i)}{\prod_{j\ne i}(x_i-x_j)}.
$$

后一式可由递推归纳验证。设公式已成立于低一阶，则对每个中间指标 $1\le i<m$，将前后两份分母通分并除以 $x_m-x_0$，恰得到全体节点分母；首末指标只出现一次，符号和新引入的分母也匹配。于是该式明确说明差商关于节点对称，与选取的递推次序无关。

当 $m=1$ 时，微积分基本定理给出

$$
f[x_0,x_1]=\int_0^1 f'((1-t)x_0+tx_1)dt.
$$

高阶情形的关键是将一维积分替换成单纯形积分。

## 68.2 单纯形积分公式

设 $f\in C^m(I)$。定义自由坐标单纯形

$$
\Delta_m=\{(u_1,\ldots,u_m):u_i\ge0,\ \sum_{i=1}^m u_i\le1\},
\quad u_0=1-\sum_{i=1}^m u_i.
$$

其 $m$ 维体积为 $1/m!$（可由嵌套的一维积分归纳得到）。定义

$$
J_m(x_0,\ldots,x_m)
=\int_{\Delta_m} f^{(m)}\left(\sum_{i=0}^m u_i x_i\right)\,du_1\cdots du_m.
$$

$m=0$ 时将积分解释为节点值。我们证明 $J_m$ 满足差商递推，从而与差商一致。

若 $m\ge1$，在低阶积分中使用公共中间坐标 $u_1,\ldots,u_{m-1}$，令 $s=1-\sum_{i=1}^{m-1}u_i$、$Y=\sum_{i=1}^{m-1}u_i x_i$；当 $m=1$ 时这些公共坐标为空，$s=1,Y=0$。则

$$
\begin{aligned}
&J_{m-1}(x_1,\ldots,x_m)-J_{m-1}(x_0,\ldots,x_{m-1})\\
&=\int_{\Delta_{m-1}}
\big[f^{(m-1)}(Y+sx_m)-f^{(m-1)}(Y+sx_0)\big]du_1\cdots du_{m-1}.
\end{aligned}
$$

在第一项令隐自由坐标为 $x_m$ 对应的权重，在第二项令其为 $x_0$ 对应的权重；换隐坐标并重排自由坐标的 Jacobian 绝对值均为一。按基本定理，括号除以 $x_m-x_0$ 等于

$$
s\int_0^1 f^{(m)}(Y+s((1-v)x_0+vx_m))\,dv.
$$

再把 $u_m=sv$ 作为新自由坐标。由于固定之前坐标时 $du_m=s\,dv$，且 $u_m$ 在 $0\le u_m\le s$ 内变化，积分正好变成 $J_m(x_0,\ldots,x_m)$。边界 $s=0$ 的积分测度为零（$m=1$ 时不出现），因此不涉及除零问题。低阶递推与 $J_0=f$ 一致，归纳得到

$$
\boxed{
f[x_0,\ldots,x_m]=
\int_{\Delta_m} f^{(m)}\left(\sum_{i=0}^m u_i x_i\right)\,du.}
$$

这就是 Hermite–Genocchi 公式。

## 68.3 均匀 Dirichlet 和重合节点

由于 $\Delta_m$ 上的均匀概率密度为 $m!$，若 $U$ 具有 $m+1$ 个形状参数均为一的 Dirichlet 分布，则公式化为

$$
\boxed{f[x_0,\ldots,x_m]=\frac1{m!}\mathbb E
f^{(m)}\left(\sum_{i=0}^m U_ix_i\right).}
$$

它说明差商只是导数在凸包上的加权平均（乘固定因子）。所以

$$
\frac{\min_{I_x}f^{(m)}}{m!}\le f[x_0,\ldots,x_m]\le
\frac{\max_{I_x}f^{(m)}}{m!},
\quad I_x=[\min_i x_i,\max_i x_i].
$$

当节点重合时，68.1 的个别分母可能为零，但积分公式右侧连续：若所有节点趋于固定节点，由于导数在包含这些节点的共同紧区间内一致连续，权重均值的变化不超过最大节点变化，故被积函数一致收敛。这样可以把差商唯一地连续延拓到任意节点，包括重合节点。特别

$$
f[\underbrace{x,\ldots,x}_{m+1}]=f^{(m)}(x)/m!.
$$

这种延拓通常称为合流或 Hermite 差商（confluent divided difference）。若 $f^{(m)}$ 在相应区间满足连续模 $\omega$，则同阶两个节点组 $x,y$ 的差商误差还满足

$$
|f[x_0,\ldots,x_m]-f[y_0,\ldots,y_m]|
\le\frac1{m!}\omega\left(\max_i|x_i-y_i|\right).
$$

这说明节点近乎重合时数学上的差商本身保持连续；直接使用 Lagrange 权重却可能因巨大中间量相消而导致浮点计算不稳定。

## 68.4 幂函数与齐次对称多项式

以非负整数 $k$，取 $f(x)=x^{m+k}$，则 $f^{(m)}(x)=(m+k)!x^k/k!$。利用 Dirichlet 混合矩（第62章）,

$$
\mathbb E\left(\sum_{i=0}^m U_ix_i\right)^k
=\frac{k!}{(m+1)_k}\sum_{j_0+\cdots+j_m=k}
\prod_{i=0}^m x_i^{j_i}.
$$

因为展开多项式的系数为 $k!/\prod_i j_i!$，而混合矩为 $\prod_i j_i!/(m+1)_k$。所以

$$
(x^{m+k})[x_0,\ldots,x_m]=
\sum_{j_0+\cdots+j_m=k}\prod_{i=0}^m x_i^{j_i}.
$$

若原多项式的次数小于 $m$，其 $m$ 阶导数为零，差商也为零。以上恒等式对重复节点同样成立。这与第67章所涉及的 Lagrange 最高次系数关系一致，并将其推广至次数大于 $m$ 的单项式。

## 68.5 习题

<div data-mb-exercise="ch68-ex01">

从差商递推证明 Lagrange 最高次系数的显式和式，并说明为什么该式关于节点对称。

</div>

<div data-mb-exercise="ch68-ex02">

证明 Hermite–Genocchi 的单纯形积分递推，明确公共中间权重和新自由坐标的 Jacobian。

</div>

<div data-mb-exercise="ch68-ex03">

把差商写为均匀 Dirichlet 平均，证明导数上下界、重合节点极限及连续模估计。

</div>

<div data-mb-exercise="ch68-ex04">

推导 68.4 的高次幂差商恒等式，取 $m=2,k=2$、节点 $(1,2,2)$，求合流差商并直接核对。

</div>

<div data-mb-exercise="ch68-ex05">

若 $f^{(m)}$ 在节点凸包上 Lipschitz 常数为 $L$，证明当全部节点距 $x$ 不超过 $\delta$ 时，差商与 $f^{(m)}(x)/m!$ 的误差至多 $L\delta/m!$（假定 $x$ 与节点共同凸包也在该 Lipschitz 区间）。给出正导数导致非负差商的结论。

</div>

[本章习题解答](SOLUTIONS.md#第六十八章)
