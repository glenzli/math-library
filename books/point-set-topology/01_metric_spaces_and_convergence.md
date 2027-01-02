# 第一章　度量与收敛

在实数直线的通常度量下，$1/n$ 收敛到 $0$。若规定任意两个不同实数间的距离均为 $1$，则该序列与 $0$ 的距离恒为 $1$。这说明收敛依赖于所选度量。为研究集合 $\{1,1/2,1/3,\ldots\}$ 的逼近性质，需要引入开球、闭包与收敛的定义。

## 从距离到开球

**定义 1.1（度量）。** 集合 $X$ 上的度量是满足下列条件的函数 $d:X\times X\to[0,\infty)$。对任意 $x,y,z\in X$，

$$
d(x,y)=0\ \Longleftrightarrow\ x=y,\qquad
d(x,y)=d(y,x),\qquad
d(x,z)\le d(x,y)+d(y,z).
$$

赋予该度量的集合 $(X,d)$ 称为度量空间。空集带有唯一的度量，因为这些公理的量词均在空集中取值。若 $A\subseteq X$，限制 $d|_{A\times A}$ 仍满足度量公理，称为 $A$ 的子空间度量。

实数上的 $d(s,t)=|s-t|$ 由绝对值的三角不等式满足度量公理。任意两不同点距离为1的度量称为**离散度量**。其在相同点上取 $0$，在不同点上取 $1$。若 $x\ne z$，则 $x\ne y$ 或 $y\ne z$，所以三角不等式右端至少为 $1$。若 $x=z$，左端为 $0$，不等式由非负性成立。

以下反三角不等式用于研究距离函数。由三角不等式，

$$
d(x,z)-d(y,z)\le d(x,y),\qquad
d(y,z)-d(x,z)\le d(x,y).
$$

因而 $\lvert d(x,z)-d(y,z)\rvert\le d(x,y)$。固定 $z$ 后，映射 $x\mapsto d(x,z)$ 是到通常度量实直线的1-Lipschitz 映射。

**定义 1.2（开球与开集）。** 给定 $x\in X$ 和实数 $r>0$，定义开球
$B_d(x,r)=\{y\in X:d(x,y)<r\}$。子集 $U\subseteq X$ 称为开集，若每个 $x\in U$ 均存在 $r>0$ 使 $B_d(x,r)\subseteq U$。补集为开集的集合称为闭集。

**命题 1.3。** 每个开球都是开集。任意族开集的并、有限族开集的交都是开集。其中空并为 $\varnothing$，空交为 $X$。

**证明。** 若 $y\in B_d(x,r)$，取 $\rho=r-d(x,y)>0$。若 $z\in B_d(y,\rho)$，得 $d(x,z)\le d(x,y)+d(y,z)<r$，所以 $B_d(y,\rho)\subseteq B_d(x,r)$。

任取并集中的一点，它属于某个参与取并的开集，故存在以该点为中心并包含于该开集的开球，从而该开球包含于并集。若一点属于有限个开集，则在每个开集中分别取以该点为中心的开球，以各半径的最小值作为半径所得开球包含于交集。空并自动满足开集条件，$X$ 包含每个开球。证毕。

当 $X$ 取离散度量时，$B_d(x,1)=\{x\}$，所以每个子集都开。闭球 $\{y:d(x,y)\le r\}$ 是闭集。如果 $d(x,y)>r$，与 $y$ 的距离小于 $d(x,y)-r$ 的每个 $z$ 都满足 $d(x,z)>r$，故闭球的补集在其每个点处都包含一个开球。离散度量下半径 $1$ 的闭球是整个 $X$。若 $X$ 至少有两点，同半径开球的闭包仍为 $\{x\}$。因此闭球与同中心、同半径开球的闭包一般不相等。

## 闭包与序列

度量空间中的序列是映射 $\mathbb N_{\ge1}\to X$，记作 $(x_n)$。若对每个 $\varepsilon>0$ 都有 $N$，使 $n\ge N$ 时 $d(x_n,x)<\varepsilon$，称该序列**收敛**于 $x$，写作 $x_n\to x$。若 $x\ne y$，令 $\varepsilon=d(x,y)/3$。序列若同时收敛到 $x$ 和 $y$，则充分大的指标对应的序列项同时属于两个半径 $\varepsilon$ 的球，三角不等式给出 $d(x,y)<2\varepsilon$，矛盾。因此度量空间中的序列至多有一个极限。

对 $A\subseteq X$，将所有包含 $A$ 的闭集之交记作 $\overline A$，称为 **$A$ 的闭包**。该闭集族非空，其中包括 $X$。由命题 1.3 和补集运算，任意族闭集的交是闭集，所以 $\overline A$ 是含 $A$ 的最小闭集。

**命题 1.4（闭包判据）。** 对 $x\in X$ 和 $A\subseteq X$，以下条件等价。

1. $x\in\overline A$。
2. 每个以 $x$ 为中心的开球都与 $A$ 相交。
3. 存在取值于 $A$ 的序列收敛到 $x$。

**证明。** 若某个 $B_d(x,r)$ 与 $A$ 不交，则它的补集是含 $A$ 而不含 $x$ 的闭集，故条件 1 不成立。反过来，若 $x\notin\overline A$，开集 $X\setminus\overline A$ 在 $x$ 处含有一个开球，该开球与 $A$ 不交。

由条件 2，对每个 $n\ge1$ 选取 $a_n\in A\cap B_d(x,1/n)$。这里使用可数选择。对任意 $\varepsilon>0$ 取 $N$ 使 $1/N<\varepsilon$，则 $n\ge N$ 时 $d(a_n,x)<\varepsilon$，得到条件 3。若条件 3 成立，则序列最终属于每个以 $x$ 为中心的开球，从而该球与 $A$ 相交。对 $A=\varnothing$，三个条件均不成立。证毕。

例如，令 $A=\{1/n:n\ge1\}\subseteq\mathbb R$，则 $0$ 是闭包中的点。若 $x\notin A\cup\{0\}$，可取一个含 $x$ 且与某个含 $0$ 的开邻域不交的开球。由于 $1/n\to0$，该开球仅含有限多个 $1/n$。再缩小开球以排除其中有限个序列项，就得到与 $A$ 不交的开球。所以 $\overline A=A\cup\{0\}$。在离散度量下，单点开球 $B_d(0,1)$ 与 $A$ 不交，此时所有子集均为闭集。

## 连续性与一致连续性

设 $(X,d_X)$ 和 $(Y,d_Y)$ 是度量空间。映射 $f:X\to Y$ 在 $x\in X$ **连续**，如果对任意 $\varepsilon>0$，存在 $\delta>0$，使

$$
d_X(x,y)<\delta\quad\Longrightarrow\quad d_Y(f(x),f(y))<\varepsilon
\qquad (y\in X).
$$

在定义域中每一点连续的映射称为连续映射。若 $X=\varnothing$，从空集出发的唯一映射连续。

**定理 1.5。** 对映射 $f:X\to Y$，以下条件等价。

1. $f$ 连续。
2. $Y$ 中每个开集 $V$ 的逆像 $f^{-1}(V)$ 在 $X$ 中开。
3. 对任意 $x\in X$ 和每个收敛到 $x$ 的序列 $(x_n)$，序列 $(f(x_n))$ 收敛到 $f(x)$。

**证明。** 假设条件 1。若 $x\in f^{-1}(V)$，开集 $V$ 含有某个球 $B_{d_Y}(f(x),\varepsilon)$。根据在 $x$ 处的连续性，存在含于 $f^{-1}(V)$ 的球 $B_{d_X}(x,\delta)$，从而条件 2 成立。反过来，对任意 $x$ 和 $\varepsilon>0$，条件 2 使 $f^{-1}(B_{d_Y}(f(x),\varepsilon))$ 成为含 $x$ 的开集。取包含于该开集的、以 $x$ 为中心的开球，得到连续性所需的 $\delta$。

由条件 1，若 $x_n\to x$，对任意 $\varepsilon$ 可由连续性选取相应的 $\delta$。对充分大的 $n$，$x_n\in B_{d_X}(x,\delta)$，所以 $f(x_n)\to f(x)$。最后，若 $f$ 在某个 $x$ 不连续，则有 $\varepsilon_0>0$，使每个 $B_{d_X}(x,1/n)$ 都含有一个 $x_n$ 满足 $d_Y(f(x_n),f(x))\ge\varepsilon_0$。利用可数选择选取这些 $x_n$，得 $x_n\to x$ 而像序列各项均位于半径 $\varepsilon_0$ 的球外，这与条件 3 矛盾。证毕。

若对每个 $\varepsilon>0$ 均存在适用于所有 $x,y\in X$ 的同一个 $\delta>0$，使 $d_X(x,y)<\delta$ 蕴含 $d_Y(f(x),f(y))<\varepsilon$，称 $f$ **一致连续**。这里的参数不依赖于定义域中的具体点。

例如考虑 $f:(0,1]\to\mathbb R$，$f(x)=1/x$。在固定的 $x>0$ 处，若 $\lvert y-x\rvert<x/2$，得 $y>x/2$，因而

$$
\left|\frac{1}{y}-\frac{1}{x}\right|
=\frac{|y-x|}{xy}
\le\frac{2}{x^2}|y-x|.
$$

取 $\delta=\min(x/2,\varepsilon x^2/2)$，证明映射在该点连续。另一方面，$x_n=1/n$ 与 $y_n=1/(n+1)$ 的距离 $1/(n(n+1))$ 趋向 $0$，二者函数值之差的绝对值恒为 $1$。对 $\varepsilon=1/2$，任意正数 $\delta$ 均可取充分大的 $n$ 使输入距离小于它而输出距离不满足要求。

定理 1.5 的第二个条件只使用开集。下一章抽象出命题 1.3 中开集的运算规则，据此定义拓扑空间与连续映射。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="metric-product">

**练习 1.1.** 设 $(X,d_X)$ 和 $(Y,d_Y)$ 是度量空间。在 $X\times Y$ 上定义 $d((x,y),(x',y'))=\max(d_X(x,x'),d_Y(y,y'))$。证明它是度量，写出其开球，并用两个坐标的收敛判定积中的序列收敛。

</div>

<div data-mb-exercise="metric-convergent-subspace">

**练习 1.2.** 在 $S=\{0\}\cup\{1/n:n\ge1\}$ 的子空间度量中，令 $A=\{1/(2n):n\ge1\}$。求 $A$ 的闭包，并判定 $A$ 在 $S$ 中是否为开集。

</div>

<div data-mb-exercise="metric-uniform-square">

**练习 1.3.** 设 $M\ge0$。证明 $x\mapsto x^2$ 在 $[-M,M]$ 上一致连续，并证明它在整个 $\mathbb R$ 上不一致连续。

</div>

<div data-mb-exercise="metric-truncation">

**练习 1.4.** 给定度量 $d$，令 $d'(x,y)=\min(1,d(x,y))$。证明 $d'$ 是度量，并证明 $d$ 和 $d'$ 确定同一族开集。

</div>
