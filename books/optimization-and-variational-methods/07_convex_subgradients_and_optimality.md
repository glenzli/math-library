# 第七章　凸次梯度与最优性

把 $f(x)=|x|$ 的图像画出来，最低点一眼就找得到，却不能用方程 $f'(x)=0$ 把它求出来。零点的左导数是 $-1$，右导数是 $1$。如果给函数加上线性项 $cx$，折点还在零点，但它是否仍是最低点，就要看斜坡有多陡。在一维可以分左右讨论；在高维，方向不止两个，有约束时还不一定能往每个方向走。

不妨换一个问法：经过图像上的指定点，能画出哪些直线，使得图像没有任何一部分落在直线下方？若其中有一条是水平的，它经过的点就是全局最低点。这个问法不要求图像有切线，也不只打量指定点的附近。对于绝对值函数，零点虽然没有导数，却有不止一条这样的直线。

## 7.1 用斜率给出全局下界

在高维，直线换成仿射函数的图像，斜率换成向量。以下 $d$ 是正整数，$\langle\cdot,\cdot\rangle$ 和 $\|\cdot\|$ 分别表示 $\mathbb R^d$ 上的欧氏内积和范数。为了把约束也纳入比较，允许函数在某些点取 $+\infty$。

**定义 7.1（有效定义域与 proper 凸函数）。** 对于 $f:\mathbb R^d\to\mathbb R\cup\{+\infty\}$，称
$$
\operatorname{dom}f=\{x\in\mathbb R^d:f(x)<+\infty\}
$$
为 $f$ 的有效定义域。若 $\operatorname{dom}f$ 非空，则称 $f$ 是 proper 的。这里的值域已经排除了 $-\infty$。若 $f$ 是 proper 的，且对任意 $u,v\in\operatorname{dom}f$ 和 $\theta\in[0,1]$，点 $\theta u+(1-\theta)v$ 仍在有效定义域内，并且
$$
f\bigl(\theta u+(1-\theta)v\bigr)
\le \theta f(u)+(1-\theta)f(v),
$$
则称 $f$ 是 proper 凸函数。

处处实值的凸函数是其中的特例，其有效定义域是整个 $\mathbb R^d$。若只允许变量在某个集合内取值，可以把集合外的代价记为 $+\infty$。这样做不是给不可行点指定某个很大的有限代价，而是让它们退出有限函数值之间的比较。能否使用凸性，仍要检查定义 7.1 的条件。

**定义 7.2（次梯度与次微分）。** 设 $f$ 是 $\mathbb R^d$ 上的 proper 凸函数，$x\in\operatorname{dom}f$。若 $p\in\mathbb R^d$ 满足
$$
f(y)\ge f(x)+\langle p,y-x\rangle
\qquad \text{对所有 }y\in\operatorname{dom}f,
$$
就称 $p$ 是 $f$ 在 $x$ 处的一个**次梯度**。所有这样的 $p$ 构成的集合称为 $f$ 在 $x$ 处的**次微分**，记作 $\partial f(x)$。对 $y\notin\operatorname{dom}f$，不等式自动成立；本章只在 $f(x)$ 有限的点定义 $\partial f(x)$。

次梯度给出一个在 $x$ 处恰好取到 $f(x)$ 的仿射下界。这个下界可以只在 $x$ 处贴住图像，但不等式必须在整个有效定义域内成立。把 $y\ne x$ 固定，条件 $\langle p,y-x\rangle\le f(y)-f(x)$ 在斜率空间里给出一个闭半空间；$y=x$ 不加任何限制。因而次微分是这些闭半空间的交，是闭凸集，但这个交可能为空。

## 7.2 零次梯度与全局最小点

要判断一个点是否最低，不必先找出所有支撑斜率。只需问：水平的下界能不能经过这个点？

**命题 7.3（全局极小点判据）。** 设 $f$ 是 $\mathbb R^d$ 上的 proper 凸函数，$x\in\operatorname{dom}f$。则 $x$ 是 $f$ 的全局极小点，即 $f(x)\le f(y)$ 对所有 $y\in\mathbb R^d$ 成立，当且仅当 $0\in\partial f(x)$。

**证明。** 若 $0\in\partial f(x)$，在定义 7.2 的不等式中取 $p=0$，得到 $f(y)\ge f(x)$ 对每个 $y\in\operatorname{dom}f$ 成立。在有效定义域外，$f(y)=+\infty$，也不可能比 $f(x)$ 小。反过来，若 $x$ 是全局极小点，则对每个 $y\in\operatorname{dom}f$，都有 $f(y)\ge f(x)+\langle 0,y-x\rangle$。按定义 7.2，$0\in\partial f(x)$。

这里说的是次微分**包含**零向量，不是说其中**只有**零向量。若函数在该点可微，情况才会收紧：唯一可能的支撑斜率就是梯度。

**命题 7.4（可微点的次微分）。** 设 $f$ 是 $\mathbb R^d$ 上的 proper 凸函数，$x\in\mathbb R^d$。若 $f$ 在 $x$ 的一个开邻域内取有限实值，并且在 $x$ 处可微，则
$$
\partial f(x)=\{\nabla f(x)\}.
$$

**证明。** 先证明梯度确实给出全局下界。任取 $y\in\operatorname{dom}f$，$y=x$ 时所需的不等式是等式。若 $y\ne x$，对 $0<t<1$，定义 7.1 的凸性不等式给出
$$
\frac{f(x+t(y-x))-f(x)}{t}\le f(y)-f(x).
$$
当 $t\downarrow0$，由 $f$ 在 $x$ 处的可微展开，左边趋于 $\langle\nabla f(x),y-x\rangle$。因此 $\nabla f(x)$ 满足定义 7.2。这里没有要求 $f$ 在 $y$ 处可微。

再证没有别的斜率。设 $p\in\partial f(x)$，任取 $v\in\mathbb R^d$。当 $t>0$ 足够小时，$x+tv$ 在 $f$ 取有限值的开邻域内。定义 7.2 给出
$$
\langle p,v\rangle\le\frac{f(x+tv)-f(x)}{t}.
$$
令 $t\downarrow0$，得到 $\langle p,v\rangle\le\langle\nabla f(x),v\rangle$。用 $-v$ 作同样的检验，得到反向不等式。于是 $\langle p-\nabla f(x),v\rangle=0$ 对所有 $v$ 成立。取 $v=p-\nabla f(x)$，便有 $p=\nabla f(x)$。

这两步用了不同的信息：凸性把局部导数变成全局下界，而沿任意方向的两侧都能取点，保证下界的斜率没有别的选择。合用命题 7.3 和 7.4，在命题 7.4 的条件下，熟悉的 $\nabla f(x)=0$ 就是全局极小点判据。

## 7.3 从绝对值到欧氏范数

在折点处不能先求梯度，但可以直接检验下界。原点尤其适合这样做，因为仿射下界在那里没有常数项。

**例 7.5（绝对值的次微分）。** 令 $f:\mathbb R\to\mathbb R$ 为 $f(x)=|x|$。则
$$
\partial f(x)=
\begin{cases}
\{-1\},&x<0,\\
[-1,1],&x=0,\\
\{1\},&x>0.
\end{cases}
$$

**解。** 三角不等式给出 $|\theta u+(1-\theta)v|\le\theta|u|+(1-\theta)|v|$，其中 $\theta\in[0,1]$，所以 $f$ 是凸函数。在 $x=0$ 处，定义 7.2 的条件为 $|y|\ge py$ 对所有 $y\in\mathbb R$ 成立。考察 $y>0$ 得到 $p\le1$；考察 $y<0$，除以负数后得到 $p\ge-1$。反过来，这两个限制分别保证正、负两侧的不等式，而 $y=0$ 时恒为等式。在 $x<0$ 和 $x>0$ 处，函数分别在开邻域内等于 $-x$ 和 $x$，由命题 7.4 得到相应的单点集合。

**例 7.6（欧氏范数的次微分）。** 对 $N(x)=\|x\|$，$x\in\mathbb R^d$，有
$$
\partial N(x)=
\begin{cases}
\{p\in\mathbb R^d:\|p\|\le1\},&x=0,\\
\{x/\|x\|\},&x\ne0.
\end{cases}
$$

**解。** 与绝对值一样，三角不等式和范数的正齐次性给出凸性。在原点，所需的不等式是 $\langle p,y\rangle\le\|y\|$ 对所有 $y\in\mathbb R^d$ 成立。若 $\|p\|\le1$，柯西–施瓦茨不等式给出 $\langle p,y\rangle\le\|p\|\|y\|\le\|y\|$。反过来，在所需的不等式中取 $y=p$，得到 $\|p\|^2\le\|p\|$，所以 $\|p\|\le1$，包括 $p=0$ 的情形。

若 $x\ne0$，则在 $x$ 的一个开邻域内，$\langle x,x\rangle$ 所对应的平方范数保持为正。对 $N(x)=\sqrt{\langle x,x\rangle}$ 用链式法则，得到 $\nabla N(x)=x/\|x\|$。命题 7.4 给出该点的次微分。可见，一维折点处的区间在这里变成了闭单位球，而不只是球面。

**例 7.7（给绝对值加一道斜坡）。** 给定 $c\in\mathbb R$，令 $F_c(x)=|x|+cx$，$x\in\mathbb R$。则 $\partial F_c(0)=[c-1,c+1]$，而全局极小点的集合是
$$
\begin{cases}
\{0\},& |c|<1,\\
(-\infty,0],&c=1,\\
[0,+\infty),&c=-1,\\
\varnothing,& |c|>1.
\end{cases}
$$

**解。** 线性项在凸性不等式中取等号，所以加上它不改变例 7.5 中的凸性。在零点，$F_c(y)\ge py$ 对所有 $y$ 成立，等价于 $|y|\ge(p-c)y$ 对所有 $y$ 成立。由例 7.5，恰好有 $p-c\in[-1,1]$，于是命题 7.3 判定零点在 $|c|\le1$ 时为全局极小点。

要找出是否还有别的极小点，只需在两条半轴上比较函数值。在 $x\ge0$ 时，$F_c(x)=(1+c)x$；在 $x\le0$ 时，$F_c(x)=(c-1)x$。因此 $|c|<1$ 时，非零点的值都严格为正；$c=1$ 或 $c=-1$ 时，恰有一条半轴上的值恒为零。若 $c>1$，沿负半轴走向 $-\infty$，函数值无下界；若 $c<-1$，沿正半轴走向 $+\infty$ 也是如此。

## 7.4 有效定义域的边界

在有效定义域的端点，可能只有一侧的点需要比较。少检验一侧，有时会留下更多斜率；但剩下的一侧也可能把所有有限斜率都排除。下面两个现象出现在同一个函数上，而且它在自己的有效定义域上是连续的。

**例 7.8（闭区间上也可能没有支撑斜率）。** 令
$$
b(x)=
\begin{cases}
-\sqrt{x},&x\in[0,1],\\
+\infty,&x\notin[0,1].
\end{cases}
$$
则 $b$ 是 $\mathbb R$ 上的 proper 凸函数，并且 $\partial b(0)=\varnothing$，$\partial b(1)=[-1/2,+\infty)$。

**解。** 有效定义域 $[0,1]$ 非空且凸。对于 $u,v\in[0,1]$ 和 $\theta\in[0,1]$，
$$
\bigl(\theta\sqrt u+(1-\theta)\sqrt v\bigr)^2
=\theta u+(1-\theta)v-\theta(1-\theta)(\sqrt u-\sqrt v)^2
\le\theta u+(1-\theta)v.
$$
两边开平方，再取相反数，就得到定义 7.1 所需的凸性不等式。

在 $x=0$ 处，若 $p$ 是次梯度，则由定义 7.2，对每个 $0<y\le1$ 都必须有 $-\sqrt y\ge py$，也就是
$$
p\le-\frac{1}{\sqrt y}.
$$
当 $y\downarrow0$，右边趋于 $-\infty$。因此没有任何实数 $p$ 满足要求。

在 $x=1$ 处，对每个 $0\le y<1$，定义 7.2 的不等式等价于
$$
p\ge\frac{1-\sqrt y}{y-1}=-\frac{1}{1+\sqrt y}.
$$
右边不超过 $-1/2$，并且当 $y\uparrow1$ 时趋于 $-1/2$。所以这些限制合起来恰是 $p\ge-1/2$；$y=1$ 不加限制。由此得到所求的半直线。

注意，问题不在于边界点没有函数值，也不在于函数不连续。左端的割线斜率向下无界，任何有限斜率的直线都会在某些足够靠近左端的点高过图像。

## 7.5 相加时哪些斜率能保留

例 7.7 中可以直接平移斜率，是因为线性项的增量恰好等于斜率乘以位移。对两个一般的凸函数，把各自的支撑下界相加，仍可得到和函数的支撑下界；反过来却不一定能拆开。

**命题 7.9（次微分的求和包含关系）。** 设 $f,g$ 是 $\mathbb R^d$ 上的 proper 凸函数，且 $x\in\operatorname{dom}f\cap\operatorname{dom}g$。定义逐点和 $f+g$，其中 $+\infty$ 加上任一允许的函数值仍为 $+\infty$。则 $f+g$ 是 proper 凸函数，且
$$
\partial f(x)+\partial g(x)\subseteq\partial(f+g)(x).
$$
这里 $A+B=\{p+q:p\in A,\ q\in B\}$；若其中一个集合为空，集合和也为空。

**证明。** $f+g$ 的有效定义域是两有效定义域的交，且这个交含有 $x$。对交集中的任意两点，连接它们的线段在两个有效定义域内。把定义 7.1 中两个函数的凸性不等式相加，就得到 $f+g$ 的凸性。若 $p\in\partial f(x)$ 且 $q\in\partial g(x)$，对于任意 $y\in\operatorname{dom}(f+g)$，把定义 7.2 给出的两个下界相加，便有
$$
(f+g)(y)\ge(f+g)(x)+\langle p+q,y-x\rangle.
$$
所以 $p+q\in\partial(f+g)(x)$。若没有可取的 $p,q$，则左边为空，包含关系仍成立。

**例 7.10（求和包含关系可以是严格的）。** 取例 7.8 中的 $b$，令 $g$ 在 $[-1,0]$ 上为零，在其余点取 $+\infty$。则 $g$ 是 proper 凸函数，并且在 $x=0$ 处，
$$
\partial b(0)+\partial g(0)=\varnothing,
\qquad
\partial(b+g)(0)=\mathbb R.
$$

**解。** $g$ 在非空凸区间 $[-1,0]$ 上取常值，符合定义 7.1。由例 7.8，$\partial b(0)=\varnothing$，所以集合和为空。另一方面，$b+g$ 只在 $0$ 处取有限值，而且取值为零。按定义 7.2，只需要检验 $y=0$，任意斜率都满足不等式。这个反例中，和函数只在共同的有效定义域里接受检验；要把下界拆给两个函数，却必须分别在各自更大的定义域上经受检验。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 设 $H(t)=\max\{0,t,2t-1\}$，$t\in\mathbb R$。证明 $H$ 是凸函数，求每个 $t$ 处的 $\partial H(t)$，并用零次梯度判据确定全局极小点的集合。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 给定 $a\in\mathbb R^d$ 和 $\lambda>0$，令
$$
J(x)=\tfrac12\|x-a\|^2+\lambda\|x\|,
\qquad x\in\mathbb R^d.
$$
证明 $J$ 有唯一的全局极小点，并求出它。注意 $\|a\|=\lambda$ 和 $a=0$ 的情形。可用范数的支撑不等式与平方项的精确展开，不必求出整个 $\partial J(x)$。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 对非空凸集 $C\subseteq\mathbb R^d$，令 $\iota_C$ 在 $C$ 上为零，在其余点取 $+\infty$。写出任意 $x\in C$ 处的 $\partial\iota_C(x)$。再在 $\mathbb R^2$ 中取 $e_1=(1,0)$ 和两个圆盘
$$
C_\pm=\{z\in\mathbb R^2:\|z\mp e_1\|\le1\}.
$$
计算 $\partial\iota_{C_+}(0)$、$\partial\iota_{C_-}(0)$ 和 $\partial(\iota_{C_+}+\iota_{C_-})(0)$。在这个例子里，命题 7.9 是否取等号？

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 设 $f,g$ 是 $\mathbb R^d$ 上的 proper 凸函数，$x\in\operatorname{dom}f$，且 $g$ 在 $x$ 的一个开邻域内取有限实值并在 $x$ 处可微。

1. 证明 $\partial(f+g)(x)=\{u+\nabla g(x):u\in\partial f(x)\}$。证明反向包含时，任取 $y\in\operatorname{dom}f$，在 $x+t(y-x)$ 处检验和函数的支撑不等式，再令 $t\downarrow0$。
2. 对任意非空闭凸集 $C\subseteq\mathbb R^d$ 和 $a\in\mathbb R^d$，利用第 1 问与练习 7.3，证明给定的 $x\in C$ 到 $a$ 的距离在 $C$ 中最小，当且仅当 $\langle a-x,y-x\rangle\le0$ 对所有 $y\in C$ 成立。

</div>
