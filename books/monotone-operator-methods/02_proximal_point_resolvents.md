# 第二章　单调方程怎样改写成一次隐式更新

在数轴上，设目标点右侧的箭头向右，左侧的箭头向左，箭头的长度总是到目标距离的两倍。站在目标右边三格处，沿箭头的反方向走六格，会落在目标左边三格处。再照同样的规则走一次，又回到了出发的地方。方向选对了，距离却没有缩短。

前章 1.2 在平面上的单值旋转型单调场中使用外梯度校正：先用旧点的箭头算出试探点，再用试探点的箭头决定从旧点迈出的那一步。现在换个想法：能不能让这一步所用的箭头，恰好取在真正到达的新点？出发时还不知道落点，自然不能先把那里的箭头读出来。我们只能把落点当成未知量，要求它既是箭头的取值位置，又是沿这支箭头反向移动的终点。这样一来，一次更新本身就是一道方程。

## 2.1 把箭头取在新点

**例 2.1（在数轴上试一次隐式更新）。** 设 $F:\mathbb R\to\mathbb R$，$F(t)=2(t-1)$。开头的目标点就是 $1$。从 $x=4$ 出发，取步长 $1$，用旧点的箭头更新会得到 $4-F(4)=-2$，到目标的距离仍是 $3$。

改用新点的箭头。对任意旧点 $x\in\mathbb R$ 和步长 $\lambda>0$，我们要求新点 $y$ 满足
$$
y=x-\lambda F(y).
$$
代入 $F(y)=2(y-1)$，得到 $(1+2\lambda)(y-1)=x-1$。因为 $1+2\lambda>0$，有且只有一个解：
$$
y=1+\frac{x-1}{1+2\lambda}.
$$
所以，从 $4$ 出发取步长 $1$，这次到达的是 $2$。一般地，新点到目标的距离是旧距离的 $1/(1+2\lambda)$ 倍；若旧点已经是 $1$，新点仍是 $1$。

旧点取值时，等式右边可以直接代入计算。新点取值时，右边也含有未知量 $y$，所以称为**隐式更新**。例 2.1 可以直接解出 $y$，但写得出更新方程，并不等于已经知道它有解。

下面在实 Hilbert 空间 $H$ 中讨论。带标准内积的 $\mathbb R^n$ 是其中的例子。记内积为 $\langle\cdot,\cdot\rangle$，相应范数为 $\|\cdot\|$。允许一个点有多支可选箭头，也允许一个点没有箭头。记号 $A:H\rightrightarrows H$ 表示 $A(y)$ 是 $H$ 的一个子集；有箭头的点组成定义域 $\operatorname{dom}A=\{y\in H:A(y)\ne\varnothing\}$。单值函数 $F$ 可以看成每个值集都是 $\{F(y)\}$ 的情形。

**定义 2.2（单调算子）。** 设 $H$ 为实 Hilbert 空间。若 $A:H\rightrightarrows H$ 对任意 $y,z\in H$ 及任意 $a\in A(y)$、$b\in A(z)$ 都满足
$$
\langle y-z,a-b\rangle\ge 0,
$$
就称 $A$ 为单调算子。要求比较的是任意两支可选箭头，而不是各挑一支恰好满足不等式的箭头。

对这样的值集，找零点写作 $0\in A(z)$。给定旧点 $x\in H$ 和步长 $\lambda>0$，隐式一步则要求
$$
x-y\in\lambda A(y),\qquad\text{即}\qquad \frac{x-y}{\lambda}\in A(y).
$$
这里的未知量是 $y$。一旦 $y$ 确定，这一步用的是哪支箭头也就确定了：只能是 $(x-y)/\lambda$。即使 $A(y)$ 有许多元素，也不能用另一支箭头替换它而仍落在同一个 $y$。

## 2.2 哪些旧点能够更新

把隐式方程改写为 $x\in y+\lambda A(y)$。令 $I$ 为 $H$ 上的恒等映射，记
$$
(I+\lambda A)(y)=\{y+\lambda a:a\in A(y)\},\qquad
D_\lambda=\operatorname{ran}(I+\lambda A)
=\bigcup_{y\in H}(I+\lambda A)(y).
$$
正向看，是从 $y$ 和一支箭头得到 $x$；做隐式更新时，已知的恰恰是 $x$，要反过来找 $y$。因此，能更新的旧点恰好是 $D_\lambda$ 中的点。还要问：同一个 $x$ 会不会对应两个不同的 $y$？

**命题 2.3（有解时新点唯一）。** 设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 单调。对任意 $\lambda>0$ 和 $x\in H$，方程 $x\in y+\lambda A(y)$ 在 $H$ 中至多有一个解 $y$。

**证明。** 若 $y_1,y_2$ 都是解，就有 $a_i\in A(y_i)$ 使 $x=y_i+\lambda a_i$，其中 $i=1,2$。两式相减，得到 $y_1-y_2=-\lambda(a_1-a_2)$。由定义 2.2 的单调性和 $\lambda>0$，
$$
-\|y_1-y_2\|^2
=\lambda\langle y_1-y_2,a_1-a_2\rangle\ge 0.
$$
因此 $\|y_1-y_2\|=0$，即 $y_1=y_2$。

**定义 2.4（预解算子）。** 设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 单调，$\lambda>0$。对每个 $x\in D_\lambda$，把方程 $x\in y+\lambda A(y)$ 的唯一解记为 $J_{\lambda A}x$。由 $D_\lambda$ 的定义和命题 2.3，这给出映射 $J_{\lambda A}:D_\lambda\to H$，称为 $A$ 在步长 $\lambda$ 下的**预解算子**（resolvent），记作
$$
J_{\lambda A}=(I+\lambda A)^{-1}.
$$
上标 $-1$ 表示把关系中的输入和输出对调，不是取倒数。若 $x\notin D_\lambda$，这个逆关系在 $x$ 处没有值。特别要区分：$\operatorname{dom}A$ 是可以**取箭头**的点集，$D_\lambda$ 是可以**作为旧点做更新**的点集。

**例 2.5（处处有箭头，仍有旧点不能更新）。** 在 $\mathbb R$ 上令
$$
S(y)=
\begin{cases}
\{-1\},& y<0,\\
\{0\},& y=0,\\
\{1\},& y>0.
\end{cases}
$$
这些单值按从左到右的顺序不减，所以位置之差与箭头之差的乘积非负。按定义 2.2，$S$ 单调，而且 $\operatorname{dom}S=\mathbb R$，$0\in S(0)$。

取任意 $\lambda>0$。若 $y<0$，则 $x=y-\lambda<-\lambda$；反过来，每个 $x<-\lambda$ 都给出负的新点 $y=x+\lambda$。若 $y>0$，则 $x=y+\lambda>\lambda$；每个 $x>\lambda$ 都给出正的新点 $y=x-\lambda$。若 $y=0$，只有 $x=0$ 可取。因此
$$
\operatorname{ran}(I+\lambda S)
=(-\infty,-\lambda)\cup\{0\}\cup(\lambda,\infty).
$$
例如，$x=\lambda/2$ 处虽然有箭头，却不能从那里做隐式更新。两个端点 $x=\pm\lambda$ 也不在更新的定义域内。

**例 2.6（在跳跃处补上箭头）。** 在例 2.5 中保留 $y\ne 0$ 时的值，改令 $B(0)=[-1,1]$。若 $y<z$，任取 $a\in B(y)$、$b\in B(z)$，仍有 $a\le b$：零点处新添的值都介于左侧的 $-1$ 和右侧的 $1$ 之间。若 $y>z$，可交换两点；若 $y=z$，位置之差为零。因此 $B$ 单调。

对任意 $\lambda>0$，当 $y=0$ 时，$x=\lambda a$ 已经能取遍 $[-\lambda,\lambda]$。其他两段与例 2.5 相同，所以 $\operatorname{ran}(I+\lambda B)=\mathbb R$，并且
$$
J_{\lambda B}x=
\begin{cases}
x+\lambda,& x<-\lambda,\\
0,& -\lambda\le x\le\lambda,\\
x-\lambda,& x>\lambda.
\end{cases}
$$
补上箭头以后，许多不同的旧点会到达同一个新点 $0$。这与命题 2.3 不冲突：唯一性说的是同一个旧点不能有两个不同的新点。

**经典输入 2.7（Minty 满射定理，外部结果）。** 设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 单调。若它的图 $\{(y,a)\in H\times H:a\in A(y)\}$ 不被任何更大的单调图真包含，就称 $A$ 为极大单调。Minty 满射定理断言：若 $A$ 极大单调，则对每个 $\lambda>0$，都有 $\operatorname{ran}(I+\lambda A)=H$。这一结果可用来保证任意旧点都能更新。下面的距离估计不使用它，只比较已经能更新的点。

## 2.3 距离不增，还多了什么

假设两个旧点都能更新。单调性比较的不是这两个旧点处的箭头，而是两个**新点**处实际用到的箭头。由于箭头正是旧点与新点之差除以步长，这个比较可以直接变成关于更新映射的不等式。

**定义 2.8（牢固非扩张）。** 设 $H$ 为实 Hilbert 空间，$D\subseteq H$，$T:D\to H$。若对任意 $x,x'\in D$ 都有
$$
\|Tx-Tx'\|^2\le \langle Tx-Tx',x-x'\rangle,
$$
就称 $T$ 在 $D$ 上牢固非扩张。这里不要求 $Tx$ 仍属于 $D$。

**命题 2.9（预解算子的牢固非扩张性）。** 设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 单调，$\lambda>0$。令 $J=J_{\lambda A}:D_\lambda\to H$ 为定义 2.4 的预解算子。则 $J$ 在 $D_\lambda$ 上牢固非扩张。等价地，对任意 $x,x'\in D_\lambda$，
$$
\|Jx-Jx'\|^2+\|(x-Jx)-(x'-Jx')\|^2\le \|x-x'\|^2.
$$

**证明。** 令 $y=Jx$、$y'=Jx'$。按定义 2.4，$a=(x-y)/\lambda\in A(y)$，$a'=(x'-y')/\lambda\in A(y')$。记
$$
d=y-y',\qquad e=(x-y)-(x'-y').
$$
由定义 2.2，$\langle d,e\rangle=\lambda\langle y-y',a-a'\rangle\ge 0$。又因为 $x-x'=d+e$，所以
$$
\langle d,x-x'\rangle=\|d\|^2+\langle d,e\rangle\ge\|d\|^2.
$$
这就是定义 2.8 的不等式。另一方面，
$$
\|x-x'\|^2=\|d\|^2+\|e\|^2+2\langle d,e\rangle.
$$
因此，命题中的平方和不等式也恰好等价于 $\langle d,e\rangle\ge 0$。

删去平方和左边的第二项，再开平方，就得到普通的非扩张性：$\|Jx-Jx'\|\le\|x-x'\|$。而保留第二项时，估计还管住了两次修正量 $x-Jx$ 与 $x'-Jx'$ 的差。如果这两次修正不同，新点之间的距离就必须比旧点之间的距离小。同一个新点也可以来自不同旧点，例 2.6 的中间一段正是如此；证明中并不需要除以新点之间的距离。

**例 2.10（两种不能混淆的界限）。** 在 $\mathbb R$ 上，反射 $T(x)=-x$ 保持任意两点之间的距离，所以非扩张。但取 $x=1$、$x'=0$，定义 2.8 的左边是 $1$，右边是 $-1$，故 $T$ 并不牢固非扩张。由命题 2.9，它不能是实线上某个单调算子在正步长下的预解算子。反过来，牢固非扩张也不意味着每对不同的点都会靠近：对任意 $y\in\mathbb R$ 取 $A(y)=\{0\}$，这个算子单调，且对任意 $\lambda>0$，$J_{\lambda A}x=x$ 对所有 $x\in\mathbb R$ 成立。此时牢固非扩张不等式取等号，距离完全不变。

## 2.4 零点是更新后不动的点

隐式更新所用的箭头是 $(x-J_{\lambda A}x)/\lambda$。如果这一步没有移动，所用箭头就是零向量。反过来，若某处允许选取零向量，那么留在原地就满足更新方程。唯一性保证了此时不会再有另一个落点。

**命题 2.11（不动点与一步距离估计）。** 设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 单调，$\lambda>0$，令 $J=J_{\lambda A}$，定义域为 $D_\lambda=\operatorname{ran}(I+\lambda A)$。则
$$
\{z\in H:0\in A(z)\}=\{z\in D_\lambda:Jz=z\}.
$$
对任意零点 $z$ 和任意 $x\in D_\lambda$，还有
$$
\|Jx-z\|^2+\|x-Jx\|^2\le\|x-z\|^2.
$$

**证明。** 若 $0\in A(z)$，则 $z=z+\lambda 0\in z+\lambda A(z)$，所以 $z\in D_\lambda$，并由定义 2.4 得 $Jz=z$。若 $z\in D_\lambda$ 且 $Jz=z$，则同一定义给出 $(z-Jz)/\lambda=0\in A(Jz)=A(z)$。由于零点 $z$ 和给定的 $x$ 都在 $D_\lambda$，可在命题 2.9 的平方和不等式中取 $x'=z$。代入 $Jz=z$，就得到所需估计。

于是，找零点可以改写成找更新的不动点。若旧点能更新而本身不是零点，则 $x-Jx\ne 0$。此时到每个已有零点的距离都会严格缩短。不过，能走一步不代表能连续走下去：例 2.5 中，从 $3\lambda/2$ 更新会到达 $\lambda/2$，后者已经不在更新的定义域内。新点落在 $\operatorname{dom}A$，但下一轮需要的是它落在 $D_\lambda$。

**例 2.12（每一步都有解，也可能没有零点）。** 在 $\mathbb R$ 上设 $C(y)=\{1\}$ 对所有 $y$ 成立。任意两支箭头之差都为零，所以 $C$ 单调。对任意 $\lambda>0$ 和 $x\in\mathbb R$，隐式方程 $x=y+\lambda$ 的唯一解是 $y=x-\lambda$。这个更新可以一直做，却没有不动点，与 $0$ 从不属于 $C(y)$ 完全一致。命题 2.11 的距离估计要先有一个零点才能使用；更新有解并不能提供这个零点。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1**　在带标准内积的 $\mathbb R^2$ 上设 $A(u,v)=\{(3u,0)\}$。验证 $A$ 单调。对任意 $\lambda>0$，求 $J_{\lambda A}$ 的定义域、更新公式及全部不动点。是否存在常数 $0\le q<1$，使任意两个输入之间的距离经这次更新后都至多是原来的 $q$ 倍？

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2**　在 $\mathbb R$ 上令
$$
N(y)=
\begin{cases}
\varnothing,& y<0,\\
(-\infty,0],& y=0,\\
\{0\},& y>0.
\end{cases}
$$
证明 $N$ 单调。对任意 $\lambda>0$，求 $J_{\lambda N}$ 的定义域和公式，并确定哪些输入对 $x,x'$ 在命题 2.9 的平方和不等式中取等号。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3**　取例 2.5 的算子 $S$，固定 $\lambda>0$。给定整数 $m\ge 1$，找出所有至少能连续更新 $m$ 步的初点 $x_0$。这里只要求前 $m$ 步各自有定义，不要求第 $m$ 步的落点还能更新。哪些初点能一直更新下去？

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4**　设 $H$ 为实 Hilbert 空间，$\varnothing\ne D\subseteq H$，且 $T:D\to H$ 牢固非扩张。固定 $\lambda>0$，对每个 $y\in H$ 定义
$$
A(y)=\{(x-y)/\lambda:x\in D,\ Tx=y\}.
$$
证明 $A$ 单调，并证明 $\operatorname{ran}(I+\lambda A)=D$ 且 $J_{\lambda A}=T$。证明不要求 $D$ 是闭集或凸集。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5**　设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 单调，$0\in A(z)$，$\lambda>0$。给定整数 $N\ge 1$，假设前 $N$ 步 $x_{k+1}=J_{\lambda A}x_k$ 都有定义。证明
$$
\sum_{k=0}^{N-1}\|x_k-x_{k+1}\|^2
\le \|x_0-z\|^2-\|x_N-z\|^2.
$$
再证明最后一步所用的箭头 $a_N=(x_{N-1}-x_N)/\lambda$ 属于 $A(x_N)$，且
$$
\|a_N\|\le \frac{\|x_0-z\|}{\lambda\sqrt N}.
$$

</div>
