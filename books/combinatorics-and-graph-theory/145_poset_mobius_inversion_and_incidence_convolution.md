# 第一百四十五章　偏序上的 Möbius 反演：怎样从所有下方的总数，取回这一格本身

容斥可以从「满足某几项的总数」反推出「恰好满足哪些项」。相似的问题不只发生在性质的子集上：也可以给定一份划分，数所有比它更粗的划分；或在格点上只知道左下矩形的累计数。不同题目的共同结构是一个偏序。要反演累计，关键是找出每个区间自己的抵消权重。

## 145.1 有限偏序的卷积

令 $P$ 为有限非空偏序集。对每个可比点对 $x\le y$，记 $[x,y]=\{z:x\le z\le y\}$。在这些区间上取值的函数 $A,B$ 的**关联卷积**定义为
$$
 (A*B)(x,y)=\sum_{x\le z\le y}A(x,z)B(z,y).
 \tag{145.1}
$$
两种括号位置 $(A*B)*C$ 和 $A*(B*C)$ 都等于在 $x\le z\le w\le y$ 上对 $A(x,z)B(z,w)C(w,y)$ 求和，故卷积结合。令 $\delta(x,y)$ 在 $x=y$ 时为一、否则零，直接代入可知 $\delta$ 是双侧单位元。令 $\zeta(x,y)=1$ 对所有 $x\le y$ 成立，并记 $N=\zeta-\delta$。这样 $N$ 只在 $x<y$ 时取一。

对 $j\ge1$，$N^{*j}(x,y)$ 等于从 $x$ 到 $y$ 有 $j$ 次严格上升的链数。确实，卷积展开的每个非零项都由一列 $x=x_0<x_1<\cdots<x_j=y$ 给出，每项等于一。因此 $j\ge |P|$ 时乘方恒为零。有限几何和给出
$$
 \mu=\delta-N+N^{*2}-N^{*3}+\cdots+(-1)^{|P|-1}N^{*(|P|-1)}.
 \tag{145.2}
$$
两侧分别与 $\zeta=\delta+N$ 卷积，逐项抵消而只剩 $\delta$。这就是偏序的 **Möbius 函数**。任何双侧逆都唯一，因为若 $M*\zeta=\delta$、$\zeta*M'=\delta$，则 $M=M*(\zeta*M')=(M*\zeta)*M'=M'$。

从 $\mu*\zeta=\delta$ 得到更适合计算的递推：
$$
 \mu(x,x)=1,\qquad \mu(x,y)=-\sum_{x\le z<y}\mu(x,z)\quad(x<y).
 \tag{145.3}
$$
反过来由 $\zeta*\mu=\delta$ 也可从区间的另一端开始计算。式 (145.2) 则给出另一种读法：对区间内从 $x$ 到 $y$ 的所有严格链，按步数的奇偶交替求和。

## 145.2 上方累计与下方累计都能反演

**定理（有限偏序的 Möbius 反演）。** 对点函数 $f,g$，有
$$
 \begin{array}{ll}
 g(y)=\displaystyle\sum_{x\le y}f(x)
 &\Longleftrightarrow\quad
 f(y)=\displaystyle\sum_{x\le y}\mu(x,y)g(x),\\[2ex]
 g(x)=\displaystyle\sum_{y\ge x}f(y)
 &\Longleftrightarrow\quad
 f(x)=\displaystyle\sum_{y\ge x}\mu(x,y)g(y).
 \end{array}
 \tag{145.4}
$$

**证明。** 对下方累计，把左边定义代入右边的求和。固定 $f(z)$ 的贡献只来自 $z\le x\le y$，其系数为 $\sum_{z\le x\le y}\mu(x,y)=(\zeta*\mu)(z,y)=\delta(z,y)$，因此只剩 $f(y)$。若从右式出发从下方再累计，顺序反过来用 $\mu*\zeta=\delta$，也得到左式。对上方累计，代入反演式后 $f(w)$ 的系数是 $\sum_{x\le y\le w}\mu(x,y)=(\mu*\zeta)(x,w)=\delta(x,w)$；逆方向用 $\zeta*\mu=\delta$ 同理。证毕。

## 145.3 为什么子集格恰好变回正负交替

设 $P,Q$ 是两个有限偏序集，给 $P\times Q$ 以坐标逐个比较的偏序。其 Möbius 函数为
$$
 \mu_{P\times Q}((x,u),(y,v))=\mu_P(x,y)\,\mu_Q(u,v).
 \tag{145.5}
$$
因为将右式与乘积偏序的 $\zeta$ 卷积时，两坐标的区间可分别求和，各自抵消成一个 $\delta$；对另一个方向的卷积同样成立，由双侧逆唯一性得结论。

子集格可看成若干二点链的乘积，每个坐标记录元素是否在集合中。二点链的 Möbius 权重在相同点上是一、从小到大是负一。因此 $\mu(S,T)=(-1)^{|T\setminus S|}$，回到[第 1 章](01_counting_and_inclusion_exclusion.md)的交替权重。比如三种字母构成的四位词中，若 $g(S)=|S|^4$ 表示只使用 $S$ 中字母的词数，则 $g(S)$ 是「恰用字母集合为 $T$」在 $T\subseteq S$ 上的和。反演得到恰用全部三种字母的词数为 $3^4-3\cdot2^4+3\cdot1^4=36$。

## 习题

<div data-mb-exercise="ch145-ex01">

求全序链 $x_0<\cdots<x_r$ 的 Möbius 函数，说明为什么下方反演就是相邻前缀和相减。若四个依次累计值为 $2,5,5,9$，求原值。

</div>

<div data-mb-exercise="ch145-ex02">

五点偏序有最小点 $0$、最大点 $1$，以及中间三个两两不可比的点。用递推求 $\mu(0,1)$，再按链的步数核对。这个值为何不能只用 $(-1)^{\text{步数}}$ 表示？

</div>

<div data-mb-exercise="ch145-ex03">

用乘积公式在 $\{0,1,2\}\times\{0,1\}$ 中求 $\mu((0,0),(2,1))$ 和 $\mu((1,0),(2,1))$。若 $G(i,j)$ 是左下闭矩形的累计和，写出恢复格点 $(i,j)$ 处原值的公式，约定越界累计值为零。

</div>

<div data-mb-exercise="ch145-ex04">

二十个对象可满足三项性质 $A,B,C$ 中的若干项。各自满足人数为 $9,8,7$，满足 $AB,AC,BC$ 的人数为 $4,3,2$，三项都满足的是一人。用上方反演，求没有满足任何一项、及恰好满足一项的人数。

</div>

<div data-mb-exercise="ch145-ex05">

若区间 $[x,y]$ 中存在一点 $a$ 满足 $x<a<y$，且每个 $x<z\le y$ 都有 $a\le z$，证明 $\mu(x,y)=0$。尝试用式 (145.2) 对严格链作插入或删除配对。

</div>
