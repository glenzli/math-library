# #h-b47a76bac19b761b 交比的换位与重排

## #h-0b0f2fa9424cc581 命题 3.10 换位与重排

**命题 3.10（换位与重排）。** 设 $A,B,C,D$ 是实射影直线上四个两两相异的点，令 $\lambda=[A,B;C,D]$。每次只交换下表中的一对点，其余位置不动，则新交比如下：

| 交换的一对点 | 新交比 |
| --- | --- |
| $A,B$ 或 $C,D$ | $1/\lambda$ |
| $A,C$ 或 $B,D$ | $\lambda/(\lambda-1)$ |
| $A,D$ 或 $B,C$ | $1-\lambda$ |

任意重排这四点，所得交比的集合为
$$
\left\{\lambda,\frac1\lambda,1-\lambda,\frac1{1-\lambda},
\frac{\lambda-1}{\lambda},\frac{\lambda}{\lambda-1}\right\}.
$$
集合中列出的式子不一定给出六个不同的数。

**证明。** 由命题 3.7 和命题 3.8，原四点可归一化为 $(\infty,0,1,\lambda)$，且 $\lambda\ne0,1$。换位后的四点也可以用同一个变换来计算，因为命题 3.3 对每种次序都适用。用命题 3.4，六次单独的换位分别给出
$$
\begin{aligned}
[0,\infty;1,\lambda]&=\frac{0-1}{0-\lambda},&
[\infty,0;\lambda,1]&=\frac{0-1}{0-\lambda},\\
[1,0;\infty,\lambda]&=\frac{0-\lambda}{1-\lambda},&
[\infty,\lambda;1,0]&=\frac{\lambda-0}{\lambda-1},\\
[\lambda,0;1,\infty]&=\frac{\lambda-1}{0-1},&
[\infty,1;0,\lambda]&=\frac{1-\lambda}{1-0}.
\end{aligned}
$$
逐行化简，就得到表中的三种结果。

记 $R(t)=1/t$、$S(t)=1-t$，其中 $t\in\mathbb R\setminus\{0,1\}$。第三种函数 $t/(t-1)$ 可以写成 $R(S(R(t)))$。在列出的集合中，$R$ 把互为倒数的式子两两交换；$S$ 把 $\lambda$ 与 $1-\lambda$、$1/\lambda$ 与 $(\lambda-1)/\lambda$、$1/(1-\lambda)$ 与 $\lambda/(\lambda-1)$ 两两交换。因此连续换位不会跑出这个集合。任意重排都可以用换位完成：从第一位开始，逐位把所需的点换到该处。反过来，集合中的六个式子分别由原值以及 $R$、$S$、$R\circ S$、$S\circ R$、$R\circ S\circ R$ 作用于原值得到，而 $R,S$ 各可用一次换位实现。所以列出的每个值都能取到。
