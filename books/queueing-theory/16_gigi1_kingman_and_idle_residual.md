# 第十六章　少一点空闲或多一点波动，要多等多久

一般间隔的单服务台即使知道能够稳定运行，也不一定能写出一张等待时间分布表。一个更近的问题是：只知道平均空闲和净工作量的方差，能否给平均等待画一条可靠的上界？平方账本给出一条路。积压越多，同样一份负的平均净输入会让积压平方减得越快；忙完以后留下的空闲，又会改变这条平方账的计算。本章先从空队起步保证平均等待有限，再在平稳状态下把这份空闲的扣除项精确地留下。

## 16.1 先证明均值有限，不借用未知的二阶矩

沿用[第六章](06_lindley_recursion_and_stationary_wait.md)的独立同分布输入对 $(S_n,A_n)$ 和到达前等待 $W_n$。写 $Z_n=S_n-A_n$；设 $\mathbb E Z_n=-d<0$，$\mathbb E Z_n^2<\infty$。输入对内部可以相关，但第 $n$ 对独立于等待 $W_n$。以下 $W$ 表示任一平稳到达时刻的等待，$Z$ 为紧随它的净输入。

**命题 16.1（有限平方输入给有限平均等待）。** 平稳等待满足
$$
\mathbb EW\le\frac{\mathbb E Z^2}{2d}<\infty.
\tag{16.1}
$$

**证明。** 从 $W_0=0$ 更新，平方满足 $W_{n+1}^2\le (W_n+Z_n)^2$，且递推保证各有限步平方可积。用输入独立于过去，
$$
\mathbb EW_{n+1}^2-\mathbb EW_n^2
\le -2d\,\mathbb EW_n+\mathbb E Z^2 .
$$
从 $n=0$ 加到 $N-1$，左边只剩一个非负末项，故 $(1/N)\sum_{n<N}\mathbb EW_n\le\mathbb E Z^2/(2d)$。由第六章的后缀和表示和输入反序同分布，$W_n$ 与正向随机游走前 $n$ 步（含第 $0$ 步）的最大值同分布。后者随 $n$ 单调趋于无限步最大值，即平稳等待的律。它的期望也单调趋于 $\mathbb E W$（初时允许无穷）；Cesàro 平均的统一上界迫使这一极限有限，并得到式（16.1）。 $\square$

## 16.2 把每轮真正空闲量的平方减回去

令 $R=(W+Z)^-$，其中 $x^-=\max(-x,0)$。$R$ 是在当前服务完成后，到下一次到达之间未用掉的时间。记 $W'=(W+Z)^+$，它与 $W$ 同分布。

**定理 16.2（平稳闲置平方恒等式与 Kingman 上界）。** 有
$$
\mathbb E R=d,\qquad
2d\,\mathbb E W=\mathbb E Z^2-\mathbb E R^2
=\operatorname{Var}(Z)-\operatorname{Var}(R).
\tag{16.2}
$$
特别地，
$$
\mathbb E W\le\frac{\operatorname{Var}(Z)}{2d}.
\tag{16.3}
$$
若 $S,A$ 也相互独立，分子可写成 $\operatorname{Var}(S)+\operatorname{Var}(A)$（二者方差存在时）；一般应使用 $\operatorname{Var}(S-A)$。

**证明。** 由 $W'-W=Z+R$、命题 16.1 及 $0\le R\le Z^-$，取期望给 $\mathbb ER=d$。点态平方差为
$$
(W')^2-W^2=2WZ+Z^2-R^2.
$$
右边各项可积：$W$ 和 $Z$ 独立且各自有有限一阶矩，$R^2\le Z^2$。但不能假设 $\mathbb E(W')^2$ 与 $\mathbb EW^2$ 分别有限。对 $L>0$，平稳性给 $\mathbb E[\min((W')^2,L)-\min(W^2,L)]=0$；其绝对值被原来的平方差绝对值控制，因为截断函数是 $1$-Lipschitz。令 $L\to\infty$ 用支配收敛，得到平方差期望为零。再用 $\mathbb E WZ=-d\mathbb EW$，得到第一份平方恒等式。因 $\mathbb EZ=-d,\mathbb ER=d$，两者均值平方相等，相减后只剩方差。最后 $\operatorname{Var}(R)\ge0$ 给式（16.3）。 $\square$

如果 $\Pr(Z>0)>0$，那么 $R=0$ 以正概率发生，同时 $\mathbb ER=d>0$，故 $\operatorname{Var}(R)>0$，上界严格。若 $Z\le0$ 几乎必然，等待始终可清空，平稳等待本来就是零。上界给的是用很少参数可计算的保守数值，不应把它当作所有模型都准确的均值公式。一般到达队列的经典均值不等式可参见 [Kingman](https://doi.org/10.1093/biomet/49.3-4.315)。

## 16.3 指数到达为什么多出一份精确信息

若 $A\sim\operatorname{Exp}(\lambda)$，并独立于 $W+S$，则在一次有空闲的轮次上，$R=A-(W+S)$ 的条件律仍为率 $\lambda$ 的指数。确切地，对 $x\ge0$，$\Pr(R>x)=e^{-\lambda x}\mathbb E[e^{-\lambda(W+S)}]$。因此 $\mathbb ER^2=(2/\lambda)\mathbb ER=2d/\lambda$。在服务时长有有限二阶矩时，
$$
\mathbb E Z^2=\mathbb E S^2-\frac{2\mathbb ES}{\lambda}+\frac{2}{\lambda^2}
=\mathbb E S^2+\frac{2d}{\lambda}.
$$
代入式（16.2）即给 $\mathbb EW=\mathbb E S^2/(2d)$，与[第七章](07_mg1_waiting_laplace_transform.md)的等待均值一致。这一步确实用到了指数间隔的无记忆性；一般到达时不应把闲置剩余量也设成指数。

## 习题

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** M/M/1 中取到达率 $\lambda=1$、服务率 $\mu=2$。用式（16.3）求等待均值上界，再用本章指数到达的公式求精确均值，比较两者。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 令 $Z=1$ 的概率为 $p<1/2$，$Z=-1$ 概率为 $q=1-p$。使用第六章的整数平稳分布求 $R$ 的律，通过式（16.2）再算一次平均等待并与几何分布均值核对。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 到达间隔 $A$ 在 $2,6$ 处各有一半概率，服务时间与其同一对内满足 $S=A-1$。求 $d$、净输入方差和平稳平均等待；比较 $\operatorname{Var}(S)+\operatorname{Var}(A)$ 与实际分子。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 平稳等待的平方矩若未知有限，定理 16.2 为什么还能将平方差取期望为零？证明抽象结论：同分布的两个非负变量 $B,C$ 若 $B-C$ 可积，则 $\mathbb E(B-C)=0$，不必各自具有有限平均值。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 对 M/G/1，设 $A$ 指数且服务时长独立、有有限二阶矩。写出式（16.3）的上界比精确均值大多少，并证明这个差 $\frac12(\mathbb EA+\mathbb ES)$ 不含服务时长的方差。

</div>
