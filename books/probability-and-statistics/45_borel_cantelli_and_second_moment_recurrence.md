# 第四十五章　Borel–Cantelli 引理与二阶矩法

事件列的边缘概率趋于零，并不能确定这些事件是否以概率一无穷多次发生。Borel–Cantelli 引理分别在概率级数收敛及独立事件的概率级数发散时给出判据。本章进一步利用二阶矩估计及成对交概率，建立依赖事件列无穷多次发生的概率下界，为下一章的强大数定律提供工具。

## 45.1　事件的上极限与 Borel–Cantelli 引理

记事件列为 $A_1,A_2,\ldots$。“发生无穷多次”指

$$
A_\infty=\limsup_n A_n
=\bigcap_{k\ge1}\bigcup_{n\ge k}A_n.
$$

事件上极限不同于边缘概率 $\Pr(A_n)$ 的极限，也不同于任一固定事件 $A_n$。若 $\sum_n\Pr(A_n)<\infty$，由并集概率不等式
$\Pr(\bigcup_{n\ge k}A_n)\le\sum_{n\ge k}\Pr(A_n)\to0$，故 $\Pr(A_\infty)=0$。这就是第一 Borel–Cantelli 引理。该引理仅要求事件概率级数收敛，并不要求事件相互独立；仅有单项概率趋于零尚不充分。

反之，若 $\sum_n\Pr(A_n)=\infty$ 且各事件相互独立，则对固定的 $k$ 有

$$
\Pr\!\left(\bigcap_{n=k}^m A_n^c\right)=\prod_{n=k}^m(1-\Pr(A_n))
\le \exp\!\left(-\sum_{n=k}^m\Pr(A_n)\right)\longrightarrow0 .
$$

故每个尾部至少发生一个事件的概率为一。对所有尾部的这一事件取可数交，得到 $\Pr(A_\infty)=1$。这就是第二 Borel–Cantelli 引理，其中独立性用于将有限个补事件同时发生的概率分解为边缘概率的乘积。

## 45.2　依赖事件的反例

设 $U$ 服从 $(0,1)$ 上的均匀分布，令 $A_n=\{U\le1/n\}$。各事件的边缘概率为 $1/n$，其级数发散；但对任何固定的 $U>0$，仅有有限个 $n$ 满足该条件，故 $\Pr(A_\infty)=0$。这是一个单调递减的嵌套事件列。

相反，若各独立事件的边缘概率仍为 $1/n$，则无穷多次发生的概率为一。两个例子具有相同的边缘概率，却由于联合分布的不同具有不同的上极限概率。缺少相互独立性时，可以利用成对交概率获得相应的二阶矩判据。

## 45.3　二阶矩概率下界

记 $S_n=\sum_{j\le n}\Pr(A_j)$、$V_n=\sum_{j\le n}\mathbf1_{A_j}$，假定 $S_n\to\infty$。对任意有限尾部 $k,\ldots,n$，令 $W=\sum_{j=k}^n\mathbf1_{A_j}$。由 Cauchy–Schwarz 不等式，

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

上述二阶矩概率下界称为 Kochen–Stone 不等式。该下界由事件交概率之和决定，因而允许一定的事件依赖性。在上一节的嵌套事件例子中，分母为 $\sum_{k=1}^n(2k-1)/k=2n-S_n$，分子为调和和的平方，所得下界为零，与真实的上极限概率相符。

## 45.4　弱依赖下的几乎必然发生

若 $S_n\to\infty$ 且 $\operatorname{Var}(V_n)=o(S_n^2)$，那么 $\mathbb EV_n^2=S_n^2+\operatorname{Var}(V_n)$，上面的下界趋于一。两两独立只给出二阶乘法，并不保证好多事件的交概率可相乘，却已使 $\operatorname{Var}(V_n)=\sum_{j\le n}\Pr(A_j)(1-\Pr(A_j))\le S_n$，因此足够。更一般，若成对协方差的正部总和是 $o(S_n^2)$，负项不会阻碍这一结论。下界如果只给出一个小于一的数，就不能据此再声称概率等于一；确实有共享扰动使下界恰好就是最终发生的概率。

## 习题

<div data-mb-exercise="ch45-ex01">

不假定独立性，若 $\Pr(A_n)\le n^{-2}$，求从第 $k\ge2$ 项起至少发生一个事件的概率上界，并求无穷多次发生的概率。

</div>

<div data-mb-exercise="ch45-ex02">

设随机变量 $X_n\in\{0,1\}$ 相互独立，满足 $\Pr(X_n=1)=n^{-1/2}$，令 $A_n=\{X_n=X_{n+1}=1\}$。判断事件列 $A_n$ 是否相互独立，并证明这些事件几乎必然无穷多次发生。

</div>

<div data-mb-exercise="ch45-ex03">

对嵌套事件列 $A_n=\{U\le1/n\}$，直接计算 $\mathbb EV_n^2$，验证第 45.3 节的结论，并比较真实的 $\Pr(A_\infty)$ 与所得下界。

</div>

<div data-mb-exercise="ch45-ex04">

若 $\sum_n\Pr(A_n)=\infty$，且对不同的 $i,j$ 有 $\Pr(A_i\cap A_j)\le K\Pr(A_i)\Pr(A_j)$，其中 $K\ge1$ 固定，证明 $\Pr(A_\infty)\ge1/K$，并构造使等号成立的例子。

</div>

<div data-mb-exercise="ch45-ex05">

每组取两个独立 Bernoulli(1/2) 随机变量，分别以第一个变量取一、第二个变量取一及两变量不同定义三个事件；各组相互独立。将各组依次排列为一个事件列，证明其两两独立但并非相互独立，并求无穷多次发生的概率。

</div>
