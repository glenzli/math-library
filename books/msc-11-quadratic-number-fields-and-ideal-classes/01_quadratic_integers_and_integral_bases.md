# 第一章　在二次数域中找出所有代数整数

数 $(1+\sqrt5)/2$ 有分母 $2$，却满足首一整系数方程 $X^2-X-1=0$。在二次数域中，整数的定义因此不能只看写成 $a+b\sqrt d$ 时的两个系数。若漏掉这个带半整数系数的元素，模 $2$ 比较多项式时，就会把本来不可约的情形算成一个重根。本章用乘法作用的矩阵判定整性，再用迹和范数算出二次数域的全体代数整数。

## 1.1 整方程与有限生成的模

设 $A$ 是域 $L$ 的一个含幺子环。若 $x\in L$ 是某个首一 $A$ 系数多项式的根，称 $x$ 在 $A$ 上整。当 $A=\mathbb Z$ 时，这样的 $x$ 称为**代数整数**。

**引理 1.1（有限生成判据）。** $x$ 在 $A$ 上整，当且仅当存在一个非零有限生成 $A$ 子模 $M\subseteq L$，使 $xM\subseteq M$。

**证明。** 若 $x$ 满足 $n$ 次首一方程，$M=A[x]$ 由 $1,x,\ldots,x^{n-1}$ 生成。较高次幂可用方程逐次化回这些幂。这个模含 $1$ 且对乘以 $x$ 封闭。

反过来，若 $m_1,\ldots,m_r$ 生成这样的 $M$，可写 $xm_i=\sum_{j=1}^{r}b_{ij}m_j$，其中 $b_{ij}\in A$。令 $B=(b_{ij})$，在域 $L$ 上有 $(xI_r-B)(m_i)_i=0$。生成元向量非零，所以 $xI_r-B$ 的行列式为零。多项式 $\det(XI_r-B)$ 首一且系数属于 $A$，用 $x$ 代入便给出所需方程。$\square$

若 $x,y$ 都在 $A$ 上整，则环 $A[x,y]$ 作为 $A$ 模有限生成。确实，分别用两条首一方程，把乘积 $x^iy^j$ 的两个指数都约化到固定范围。用此非零模和引理 1.1 考察 $x+y,-x,xy$ 的乘法，可知它们都在 $A$ 上整。因此域 $L$ 中的代数整数形成一个环。

**命题 1.2（有理代数整数）。** 一个有理数是代数整数，当且仅当它是整数。

**证明。** 写 $x=a/b$，其中 $a,b$ 互素、$b>0$。若 $x$ 满足 $n$ 次首一整方程，乘以 $b^n$ 后除第一项 $a^n$ 外每项都被 $b$ 整除，所以 $b$ 整除 $a^n$。互素性迫使 $b=1$。反过来，整数 $a$ 满足 $X-a=0$。$\square$

## 1.2 两个共轭值怎样判定整性

固定平方自由整数 $d\ne0,1$，取 $K=\mathbb Q(\sqrt d)$。每个 $\alpha=a+b\sqrt d$（$a,b\in\mathbb Q$）的共轭是 $\bar\alpha=a-b\sqrt d$。这个运算是 $K$ 上一个保 $\mathbb Q$ 的域自同构。定义
$$
 T(\alpha)=\alpha+\bar\alpha=2a,\qquad
 N_{K/\mathbb Q}(\alpha)=\alpha\bar\alpha=a^2-db^2 .
\tag{1.1}
$$
两者都是有理数，分别称为迹和域范数。范数在乘法下相乘，因为共轭保持乘法。

**定理 1.3（迹范数判据）。** $\alpha\in K$ 是代数整数，恰当且仅当 $T(\alpha)$ 与 $N_{K/\mathbb Q}(\alpha)$ 都是整数。

**证明。** 若 $\alpha$ 代数整，对其首一整方程施加共轭可知 $\bar\alpha$ 也代数整。因此两者的和、积都是代数整数。它们又有理，由命题 1.2 便是整数。反过来，$\alpha$ 满足
$$
 X^2-T(\alpha)X+N_{K/\mathbb Q}(\alpha)=0
$$
这个方程由 $(X-\alpha)(X-\bar\alpha)$ 展开。当两个系数都是整数时，它是首一整方程。$\square$

例如 $\alpha=(1+\sqrt5)/2$ 的迹为 $1$、范数为 $-1$，所以代数整。若把 $\sqrt5$ 换成 $\sqrt2$，迹仍为 $1$，范数却为 $-1/4$，所以整性失效。

## 1.3 确定整数环的一组整基

**定理 1.4（二次数域的整数环）。** 记 $\mathcal O_K$ 为 $K$ 的代数整数环。令
$$
 \omega=
 \begin{cases}
 (1+\sqrt d)/2,&d\equiv1\pmod4,\\
 \sqrt d,&d\equiv2,3\pmod4.
 \end{cases}
$$
则 $\mathcal O_K=\mathbb Z[\omega]=\mathbb Z+\mathbb Z\omega$，并且 $1,\omega$ 是其 $\mathbb Z$ 基。

**证明。** 对代数整数 $\alpha=a+b\sqrt d$，令 $m=2a\in\mathbb Z$。由 (1.1) 有 $d(2b)^2=m^2-4N_{K/\mathbb Q}(\alpha)\in\mathbb Z$。若 $2b=u/v$ 为既约分数，$v>0$，则 $v^2$ 必整除 $d$，所以平方自由性给 $v=1$。记 $n=2b\in\mathbb Z$。范数为整数等价于
$$
 m^2\equiv d n^2\pmod4 .
\tag{1.2}
$$
若 $d\equiv1\pmod4$，(1.2) 要求 $m,n$ 同奇偶，故 $\alpha=(m-n)/2+n\omega$ 属于 $\mathbb Z+\mathbb Z\omega$。反过来该集合的每个元素都给出同奇偶的 $m,n$，由迹范数判据代数整。若 $d\equiv2,3\pmod4$，$n$ 奇数会使右侧余数为 $2$ 或 $3$，不可能是平方。因此 $n$ 偶，进而 $m$ 偶，恰给出整数系数 $a,b$。平方自由的 $d\ne0$ 没有 $d\equiv0\pmod4$ 的情形。

$\omega$ 代数整且满足二次方程，所有高次幂都可化成 $1,\omega$ 的整线性组合，所以 $\mathbb Z[\omega]=\mathbb Z+\mathbb Z\omega$。因为 $\omega\notin\mathbb Q$，表达唯一。$\square$

以 $f(X)=X^2-tX+u$ 表示 $\omega$ 的首一最小多项式，其中 $t=T(\omega)$，$u=N_{K/\mathbb Q}(\omega)$。定义整基 $(1,\omega)$ 的判别式为迹配对矩阵的行列式。其值为
$$
 \Delta_K=\det
 \begin{pmatrix}2&t\\t&t^2-2u\end{pmatrix}
 =t^2-4u
 =\begin{cases}
 d,&d\equiv1\pmod4,\\
 4d,&d\equiv2,3\pmod4.
 \end{cases}
\tag{1.3}
$$
换整基的矩阵行列式是 $\pm1$，故同余变换保持此值。这个判别式同时是 $f$ 的多项式判别式，下一章用它分辨模素数时的重根。二次整数环和判别式的标准表述见 [奥克兰大学 MATHS 714《Quadratic Fields》，讲义第 31 讲 §31.1](https://www.math.auckland.ac.nz/class714/08-lect31.pdf#page=1)。

非零代数整数 $\alpha$ 是 $\mathcal O_K$ 的单位，当且仅当 $N_{K/\mathbb Q}(\alpha)=\pm1$。一方面 $\alpha$ 和它的逆的范数都是整数，且积为 $1$。另一方面，当范数为 $\pm1$，逆为 $\bar\alpha/N_{K/\mathbb Q}(\alpha)\in\mathcal O_K$。例如在 $\mathbb Q(\sqrt{-5})$ 中，每个代数整数写成 $a+b\sqrt{-5}$，范数为 $a^2+5b^2$，所以单位只有 $1,-1$。

## 习题

[本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 逐个计算 $(3+\sqrt5)/2$、$(1+\sqrt2)/2$ 的迹与范数，判定整性，并找出其中的单位的逆。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 对 $K=\mathbb Q(\sqrt{-7})$ 写出 $\omega$、$f(X)$ 与 $\Delta_K$。在基 $1,\omega$ 中求 $N_{K/\mathbb Q}(a+b\omega)$ 的公式，再计算 $2-\omega$ 的迹和范数。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 取 $M=\mathbb Z+\mathbb Z\sqrt5$。在基 $1,\sqrt5$ 下写出左乘 $1+\sqrt5$ 的矩阵，并用引理 1.1 的行列式方法给出一个首一整方程。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 用域范数求 $\mathbb Z[i]$ 的单位群。检验 $1+i$ 是否可逆，以及它为何仍是代数整数。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 在 $\mathbb Q(\sqrt5)$ 中，计算 $\mathbb Z[\sqrt5]$ 在整数环中的指数，并分别计算 $(1,\sqrt5)$ 与整基 $(1,\omega)$ 的迹配对判别式。

</div>
