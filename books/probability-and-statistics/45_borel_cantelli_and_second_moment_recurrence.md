# 第四十五章　单次偏差的概率很小，为什么还可能反复发生

一次测量超标的概率趋于零，并不能回答连续做很多次以后，系统是否总会再超标。这个问题至少要分两步：把各次风险加起来是否有限；若总和无限，风险有没有反复落在同一批样本路径上。本章先用最基础的并集与乘法规则得到两个极端判据，再用共同发生的概率控制中间情形，为下一章证明逐样本的长期平均作准备。

## 45.1　无穷多次发生，是所有尾部都至少发生一次

记事件列为 $A_1,A_2,\ldots$。“发生无穷多次”指

$$
A_\infty=\limsup_n A_n
=\bigcap_{k\ge1}\bigcup_{n\ge k}A_n.
$$

这不是 $\Pr(A_n)$ 的极限，也不是在问某个固定 $A_n$。若 $\sum_n\Pr(A_n)<\infty$，由并集界
$\Pr(\bigcup_{n\ge k}A_n)\le\sum_{n\ge k}\Pr(A_n)\to0$，于是 $\Pr(A_\infty)=0$。这就是第一条 Borel–Cantelli 引理，无需任何独立性。它真正使用的是可求和，而不是单项概率趋零。

反过来，若 $\sum_n\Pr(A_n)=\infty$ 且这些事件相互独立，固定 $k$ 仍有

$$
\Pr\!\left(\bigcap_{n=k}^m A_n^c\right)=\prod_{n=k}^m(1-\Pr(A_n))
\le \exp\!\left(-\sum_{n=k}^m\Pr(A_n)\right)\longrightarrow0 .
$$

于是每个尾部几乎必然发生一次。对可数个尾部取交，得 $\Pr(A_\infty)=1$。这条第二引理里，独立性正是让有限段“全都没发生”的概率可以相乘的条件。

## 45.2　若事件共享同一个隐变量，发散总和可以徒有其表

设 $U$ 在 $(0,1)$ 上均匀，令 $A_n=\{U\le1/n\}$。每次超标概率是 $1/n$，其和发散；可是对任何固定 $U>0$，只有有限个 $n$ 会满足，故 $\Pr(A_\infty)=0$。这里后面的事件全嵌在前面的事件中，风险并没有分散到新的路径。

另一端是独立试验中每次有同样的边缘概率 $1/n$，这时发生无穷多次的概率反而为一。二者同边缘概率、同发散速度，区别来自联合结构。要在没有全局独立性的情形做判断，就应问成对共同发生的量能否压住。

## 45.3　用二阶矩把“至少一次”从下方托起来

记 $S_n=\sum_{j\le n}\Pr(A_j)$、$V_n=\sum_{j\le n}\mathbf1_{A_j}$。假设 $S_n\to\infty$。对于任何有限尾段 $k,\ldots,n$，令 $W=\sum_{j=k}^n\mathbf1_{A_j}$。由柯西－施瓦茨，

$$
\mathbb E W=\mathbb E[W\mathbf1_{\{W>0\}}]
\le (\mathbb EW^2)^{1/2}\Pr(W>0)^{1/2}.
$$

因此 $\Pr(\bigcup_{j\ge k}A_j)\ge (S_n-S_{k-1})^2/\mathbb EV_n^2$，因为 $\mathbb EW^2\le\mathbb EV_n^2$。固定 $k$，取 $n$ 的上极限，并用 $(S_n-S_{k-1})/S_n\to1$；最后令 $k$ 趋无穷，用概率的上连续性，得到

$$
\Pr(A_\infty)\ge
\limsup_{n\to\infty}
\frac{S_n^2}{\displaystyle\sum_{i,j\le n}\Pr(A_i\cap A_j)}.
$$

这条二阶矩型下界称为 Kochen–Stone 界。它允许共同发生的项，只要这些项的总规模可控。对于上一节嵌套例子，分母为 $\sum_{k=1}^n(2k-1)/k=2n-S_n$，分子仅为调和和的平方，所以下界为零，并不错误地判定一定反复发生。

## 45.4　什么时候不需全独立，也能得到几乎必然

若 $S_n\to\infty$ 且 $\operatorname{Var}(V_n)=o(S_n^2)$，那么 $\mathbb EV_n^2=S_n^2+\operatorname{Var}(V_n)$，上面的下界趋于一。两两独立只给出二阶乘法，并不保证好多事件的交概率可相乘，却已使 $\operatorname{Var}(V_n)=\sum_{j\le n}\Pr(A_j)(1-\Pr(A_j))\le S_n$，因此足够。更一般，若成对协方差的正部总和是 $o(S_n^2)$，负项不会阻碍这一结论。下界如果只给出一个小于一的数，就不能据此再声称概率等于一；确实有共享扰动使下界恰好就是最终发生的概率。

## 习题

<div data-mb-exercise="ch45-ex01">

不要求独立，若 $\Pr(A_n)\le n^{-2}$，给出从第 $k\ge2$ 次起还会至少发生一次的概率上界，并写出无穷多次发生的概率。

</div>

<div data-mb-exercise="ch45-ex02">

令独立的 $X_n\in\{0,1\}$ 满足 $\Pr(X_n=1)=n^{-1/2}$，置 $A_n=\{X_n=X_{n+1}=1\}$。判断 $A_n$ 是否相互独立，并证明它会几乎必然发生无穷多次。

</div>

<div data-mb-exercise="ch45-ex03">

对嵌套例子 $A_n=\{U\le1/n\}$，直接求 $\mathbb EV_n^2$ 并核对第 45.3 节的结果；再比较真实的 $\Pr(A_\infty)$。

</div>

<div data-mb-exercise="ch45-ex04">

若 $\sum_n\Pr(A_n)=\infty$，且对不同 $i,j$ 有 $\Pr(A_i\cap A_j)\le K\Pr(A_i)\Pr(A_j)$，$K\ge1$ 固定，证明 $\Pr(A_\infty)\ge1/K$。构造一个达到该界的例子。

</div>

<div data-mb-exercise="ch45-ex05">

每组三个事件来自两个独立公平比特的第一位为一、第二位为一、二者不相等；不同组相互独立。将各组串成事件列，证明它们两两独立但并非相互独立，并求无穷多次发生的概率。

</div>
