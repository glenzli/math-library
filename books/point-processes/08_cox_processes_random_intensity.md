# 第八章　先抽一层强度，再抽一张点图

每天用相同的办法记录一条街上的行人位置。平时的街上不太拥挤，节庆那天两端的路口都会多出不少人。如果把一天的条件固定，两端的点数可以近似为独立；混合所有天的记录时，一端人多却往往也意味着另一端人多。平均强度本身分辨不出这两种读法。本章先抽一张决定疏密的强度图，再按这张图抽泊松点，算清一块窗内的额外波动和不同窗之间的依赖是怎样进入的。

## 8.1 条件泊松不等于无条件泊松

沿用第六章的局部有限计数测度，记窗 $A$ 中的计数为 $N(A)$，有界 Borel 窗口的 Lebesgue 体积记作 $|A|$。

**定义 8.1（Cox 过程）。** 设 $\Lambda$ 是随机的局部有限非负 Borel 测度；对每个有界 Borel 集 $A$，$\Lambda(A)$ 是可测的。若给定 $\Lambda$ 后，$N$ 的条件律为 $\operatorname{PPP}(\Lambda)$，则称 $N$ 是由 $\Lambda$ 驱动的 Cox 过程。换言之，对任意有限组互不相交的有界窗口，给定 $\Lambda$ 后，各窗计数独立且分别服从均值 $\Lambda(A)$ 的泊松分布。

第六章的构造可以逐个给定强度测度来用。由有限组计数生成的柱事件的条件概率只依赖若干 $\Lambda(A)$，因而是可测的；由单调类推广到点图的事件，得到可积混合的概率核。强度 $\Lambda$ 不要求有密度；若它带原子，计数仍按份，允许同址多份。若 $\Lambda$ 恰好是同一个确定测度，就回到普通泊松点图。

**命题 8.2（混合的 Laplace 泛函）。** 对任意非负 Borel 函数 $f$，
$$
\mathbb E e^{-N(f)}
=\mathbb E\exp\left[-\int(1-e^{-f(x)})\,\Lambda(dx)\right].
\tag{8.1}
$$
积分允许为 $+\infty$，此时指数记为零。对有界窗 $A$，
$$
\mathbb P(N(A)=0)=\mathbb E e^{-\Lambda(A)}.
\tag{8.2}
$$

**证明。** 给定 $\Lambda$ 使用第六章的 Laplace 公式，再对 $\Lambda$ 取一次期望。可以先对有界支撑的非负简单函数成立，然后用非负函数的单调逼近和指数项的有界收敛推广。取 $f=\infty\cdot\mathbf1_A$，意思是在 $A$ 上取无穷、外面取零，即得空窗公式。

这和直接把 $\Lambda$ 换成平均图不同。若 $\mathbb E\Lambda(A)<\infty$，Jensen 不等式给出 $\mathbb E e^{-\Lambda(A)}\ge e^{-\mathbb E\Lambda(A)}$，且当 $\Lambda(A)$ 不是常量时严格大于。平均点数相同，疏密变化可以提供更多空窗。

## 8.2 把泊松波动与强度本身的波动分开

**命题 8.3（计数的均值与协方差）。** 设有界窗 $A,B$ 的 $\Lambda(A)$、$\Lambda(B)$ 有有限二阶矩，则
$$
\begin{aligned}
\mathbb E N(A)&=\mathbb E\Lambda(A),\\
\operatorname{Var}(N(A))&=\mathbb E\Lambda(A)+\operatorname{Var}(\Lambda(A)),\\
\operatorname{Cov}(N(A),N(B))
 &=\mathbb E\Lambda(A\cap B)+\operatorname{Cov}(\Lambda(A),\Lambda(B)).
\end{aligned}
\tag{8.3}
$$

**证明。** 给定 $\Lambda$ 后，分解 $A\setminus B,B\setminus A,A\cap B$ 上的三个独立泊松计数；交集项是两个计数真正共用的那一项，条件协方差为其方差 $\Lambda(A\cap B)$。将偏差 $N(A)-\mathbb E N(A)$ 拆为 $N(A)-\Lambda(A)$ 与 $\Lambda(A)-\mathbb E\Lambda(A)$，对 $B$ 同做。两种交叉项的期望为零，因为条件中心化部分给定 $\Lambda$ 的均值为零。剩下两项就是式（8.3），方差取 $B=A$ 即得。二阶矩条件也保证这些计算都有意义：条件二阶矩为 $\Lambda(A)+\Lambda(A)^2$。

也可以只数不同份的有序点对。沿用第七章定义，记
$$
N^{(2)}(A\times B)=N(A)N(B)-N(A\cap B).
$$
它把交集中同一份点的自配对扣掉，即使存在同址的不同份也不扣掉那些份对。给定 $\Lambda$，第七章的二阶计数公式给出 $\mathbb E[N^{(2)}(A\times B)\mid\Lambda]=\Lambda(A)\Lambda(B)$。因此决定二阶份对的不是平均强度的乘积，而是随机强度乘积的平均。

**例 8.4（整片区域共享一个强弱倍数）。** 设 $\Lambda(dx)=R\,dx$，其中 $R\ge0$ 是一个方差有限的随机量。对不交窗，
$$
\operatorname{Cov}(N(A),N(B))=|A|\,|B|\,\operatorname{Var}(R).
$$
哪怕两个窗离得很远，只要整片区域共用同一个 $R$，这个相关贡献也不会随距离减弱。若每次观察只允许两端中的一端拥挤，则强度反而会相互竞争，协方差可以变负，见练习 8.3。随机强度不单指“到处一起变多”。

## 8.3 一种可以把混合概率算到底的强度

**命题 8.5（Gamma 强度的混合计数）。** 在 $\Lambda(dx)=R\,dx$ 的模型中，令 $R$ 服从形状 $\alpha>0$、率 $\beta>0$ 的 Gamma 分布，即密度为
$g(r)=\beta^\alpha r^{\alpha-1}e^{-\beta r}/\Gamma(\alpha)$（$r>0$）。对体积为 $t>0$ 的窗口，
$$
\mathbb P(N(A)=k)
=\frac{\Gamma(k+\alpha)}{\Gamma(\alpha)\,k!}
 \left(\frac{\beta}{\beta+t}\right)^\alpha
 \left(\frac{t}{\beta+t}\right)^k,\qquad k=0,1,\ldots .
\tag{8.4}
$$
均值为 $t\alpha/\beta$，方差为 $t\alpha/\beta+t^2\alpha/\beta^2$。

**证明。** 给定 $R=r$，泊松质量为 $e^{-rt}(rt)^k/k!$。乘上 $g(r)$ 积分，把 $u=(\beta+t)r$ 换入 Gamma 积分，得到式（8.4）。从 Gamma 积分和 $\Gamma(\alpha+1)=\alpha\Gamma(\alpha)$，可算得 $\mathbb ER=\alpha/\beta$、$\mathbb ER^2=\alpha(\alpha+1)/\beta^2$，再用式（8.3）得均值与方差。特别地，空窗概率是 $(\beta/(\beta+t))^\alpha$；$t$ 增大时，它是幂次衰减，而同均值的确定强度模型是指数衰减。

共享强度的依赖也可以通过另一种读法看清。给定 $R$ 时，相邻两窗的计数独立泊松；若再固定两窗里的总点数，只有点落在两窗之间如何分配还不确定。此时的分配概率只比两窗体积，强度因子已经约掉。练习 8.2 会看到，固定总点数甚至可以改变协方差的符号。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 全区共享 Gamma 强度，形状为 $2$，率为 $3$。对体积为 $2$ 的窗，计算计数的均值、方差以及零个和一个点的概率。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 两个不交窗 $A,B$ 体积分别为 $1,2$，共享同一随机强度 $R$，假定 $R$ 的方差有限且为正。求无条件协方差。再固定两窗的总点数为 $3$，计算 $A$ 恰一个点的条件概率以及两窗计数的条件协方差。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 两个不交窗的体积都为 $1$。公平掷一次硬币，决定把强度密度 $4$ 放在整个 $A$ 还是整个 $B$，另一个窗则没有强度。计算两窗计数的边际均值、方差、协方差，并比较“两窗都空”的概率与各自空窗概率的乘积。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 两个不交窗的随机强度质量为 $\Lambda(A)=R$、$\Lambda(B)=(R-1)^2$，其中 $R$ 在 $0,1,2$ 上均匀取值。证明两窗计数不相关但不独立。可用两窗都空的概率与边际概率乘积比较。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 一个 Cox 过程在每个有理端点的有界半开矩形 $A=\prod_{i=1}^d(a_i,b_i]$ 上都有有限的计数二阶矩，且满足 $\operatorname{Var}N(A)=\mathbb EN(A)$。证明它的强度测度 $\Lambda$ 几乎必然是确定的，因此 $N$ 是普通泊松过程。

</div>
