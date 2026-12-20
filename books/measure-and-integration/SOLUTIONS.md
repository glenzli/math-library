# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 正整数的一个子集是无限的，当且仅当对每个 $m\ge1$，其中都有一个下标 $n\ge m$。因此，发生无穷多次的集合是
$$
L=\bigcap_{m\ge1}\bigcup_{n\ge m}E_n.
$$
只发生有限次意味着从某个 $m$ 开始不再发生；一次都不发生时可以取 $m=1$。这个集合是
$$
L^c=\bigcup_{m\ge1}\bigcap_{n\ge m}E_n^c.
$$
两式只用到取补、可列并和可列交，所以两个集合都可测。对每个 $m\ge1$，由单调性和可列次可加性，
$$
0\le\mu(L)\le\mu\left(\bigcup_{n\ge m}E_n\right)
\le\sum_{n=m}^{\infty}\mu(E_n).
$$
末项是收敛的非负级数的尾和，等于总和减去前 $m-1$ 项的部分和，故趋于零。因此 $\mu(L)=0$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 对有限个两两不交的集合，若各项都有限，并集也有限，有限可加等式的两边都是零。若有一项无限，并集也无限，两边都是 $+\infty$。空集的取值为零，所以空族也满足等式。

但 $\mathbb N$ 是单点集 $\{n\}$ 的不交并，而
$$
v(\mathbb N)=+\infty,\qquad \sum_{n=1}^{\infty}v(\{n\})=0.
$$
因此 $v$ 不可列可加。再令 $F_m=\{1,\ldots,m\}$，则 $F_m\uparrow\mathbb N$，但 $\lim_m v(F_m)=0\ne v(\mathbb N)$，从下连续的等式失败。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 记 $E$ 为偶数集，$O$ 为奇数集。所求的集合族是
$$
\mathcal D=\{H:H\subseteq E\}\ \cup\ \{H\cup O:H\subseteq E\}.
$$
也就是说，偶数可以逐个取舍，奇数要么全取，要么全不取。

先证 $\sigma(\mathcal C)\subseteq\mathcal D$。$\mathcal D$ 含有 $\mathbb N$ 和每个生成元 $\{2n\}$。取补会交换“包含全部奇数”和“不含奇数”两种情形；取可列并时，只要有一项包含全部奇数，并就包含全部奇数，否则并不含奇数。因此 $\mathcal D$ 是包含 $\mathcal C$ 的 $\sigma$ 代数，最小性给出所求包含关系。

再证 $\mathcal D\subseteq\sigma(\mathcal C)$。对任意 $H\subseteq E$，在第 $n$ 项取 $\{2n\}$ 或 $\varnothing$，分别对应 $2n$ 属于或不属于 $H$，这些项的并就是 $H$。所以每个 $H$ 都可测，特别地 $E$ 可测，因而 $O=E^c$ 及 $H\cup O$ 也可测。

原子是所有 $\{2n\}$ 以及 $O$。偶数单点没有更小的非空子集，而 $O$ 没有非空真可测子集，因为可测集只要包含一个奇数，就包含所有奇数。任何含偶数且不等于该偶数单点的集合，都有一个非空真可测子集；非空而不含偶数的可测集只能是 $O$。所以没有其他原子。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 四个原子依次是
$$
A\cap B=\{3,4\},\qquad A\setminus B=\{1,2\},\qquad
B\setminus A=\{5\},\qquad X\setminus(A\cup B)=\{6,7\}.
$$
前两个原子合成 $A$，第一个和第三个合成 $B$，四个合成 $X$。用有限可加性，若第一个原子的概率为 $t$，则四个原子的概率依次必须为
$$
t,\qquad \frac35-t,\qquad \frac12-t,\qquad t-\frac1{10}.
$$
四个数都非负，当且仅当 $\frac1{10}\le t\le\frac12$。

反过来，对区间内任一个 $t$，上述四个数非负且和为 $1$。给每个可测集赋值为它所含各原子的权重之和，就得到概率测度：空集没有原子，全集包含全部原子；对两两不交的可测集列，每个原子至多属于其中一项，所以对并求权重与逐项求和是同一件事。这样定义的概率满足题给条件，端点处某个原子权重为零也不妨碍定义。由于任一可测集都是原子的不交并，有限可加性已决定其概率，因此给定 $t$ 后 $P$ 唯一。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 若 $v$ 是测度且只取有限值，则对任意 $F_n\downarrow\varnothing$，有 $v(F_1)<+\infty$。从上连续给出 $v(F_n)\to v(\varnothing)=0$。

反过来，假定每个递减到空集的可测集列都有这个性质。任取两两不交的可测集列 $(D_k)_{k\ge1}$，令
$$
D=\bigcup_{k\ge1}D_k,\qquad R_m=D\setminus\bigcup_{k=1}^{m}D_k.
$$
$R_m$ 可测且递减。每个 $x\in D$ 都属于某个 $D_k$，因而从 $m=k$ 起就不在 $R_m$ 中，所以 $R_m\downarrow\varnothing$。由有限可加性，
$$
v(D)=\sum_{k=1}^{m}v(D_k)+v(R_m).
$$
由假设 $v(R_m)\to0$。取极限得 $v(D)=\sum_{k\ge1}v(D_k)$，这就是可列可加性。

若允许 $+\infty$，**必要性不再成立**。计数测度是测度，但 $\{m,m+1,\ldots\}\downarrow\varnothing$，每一项的测度都是 $+\infty$。**充分性仍成立**：仍用上面的分解。若 $v(D)<+\infty$，按原证明取极限即可；若 $v(D)=+\infty$，由于 $v(R_m)\to0$，充分大的 $m$ 满足 $v(R_m)<+\infty$。此时等式迫使部分和 $\sum_{k=1}^{m}v(D_k)$ 已为 $+\infty$，故整个级数也是 $+\infty$，仍等于 $v(D)$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 因为 $\lambda$ 定义在整个幂集上，以下出现的集合都在它的定义域内。对不交的两个集合，可列可加性配合 $\lambda(\varnothing)=0$ 给出两项的可加性。若 $A\subseteq B$，把 $B$ 分成 $A$ 和 $B\setminus A$，得到
$$
\lambda(B)=\lambda(A)+\lambda(B\setminus A)\ge\lambda(A).
$$
所以 $\lambda$ 单调。

任取一列 $A_n\subseteq X$。沿用定理 2.9 证明中的去重办法，令 $D_n=A_n\setminus\bigcup_{k<n}A_k$，其中 $n=1$ 时减去的是空集。各 $D_n$ 两两不交，并和原序列有同一个并集：每个点恰在第一次出现时被保留。由可列可加性以及 $D_n\subseteq A_n$，
$$
\lambda\left(\bigcup_{n=1}^\infty A_n\right)
=\sum_{n=1}^\infty\lambda(D_n)
\le\sum_{n=1}^\infty\lambda(A_n).
$$
连同空集值为零，定义 2.1 的条件已经全部验证。对任意 $E,T\subseteq X$，$T\cap E$ 和 $T\setminus E$ 不交，且并为 $T$，所以两项可加性恰好给出定义 2.3 的等式。故每个 $E\subseteq X$ 都可测。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 令 $N=A\triangle B$。因为 $A\subseteq B\cup N$，由定义 2.1 的单调性和次可加性，
$$
\mu^*(A)\le\mu^*(B\cup N)\le\mu^*(B)+\mu^*(N)=\mu^*(B).
$$
交换 $A$ 与 $B$ 可得反向不等式，所以二者的外测度相等，即使其中的值为 $+\infty$。

由命题 2.6，$N$ 可测。若 $A$ 可测，则
$$
B=(A\setminus N)\cup(N\setminus A)
$$
也由命题 2.7 可测。这个集合等式成立，因为前一片是 $A\cap B$，后一片是 $B\setminus A$。交换 $A$ 和 $B$，仍是同一个 $N$，所以从 $B$ 可测也能推出 $A$ 可测。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 记所求集合为 $L$。一个点属于无穷多个 $A_n$，恰好是说不管从哪个下标开始往后找，都有一个 $A_n$ 含这个点。因此
$$
L=\bigcap_{m=1}^\infty\bigcup_{n=m}^\infty A_n.
$$
对每个 $m\ge 1$，由定义 2.1，
$$
0\le\mu^*(L)\le\mu^*\left(\bigcup_{n=m}^\infty A_n\right)
\le\sum_{n=m}^\infty\mu^*(A_n).
$$
题设保证整个非负级数的和是有限实数，所以尾和趋于零。上式对所有 $m$ 成立，这就给出 $\mu^*(L)=0$。由命题 2.6，$L$ 本身可测。这里没有把 $A_n$ 当成可测集，也没有对它们使用测度的可列可加性。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 空集不与任何一对相交。若 $A\subseteq B$，与 $A$ 相交的每一对也与 $B$ 相交，所以 $\rho^*$ 单调。给定一列 $A_n\subseteq X$，若 $\sum_n\rho^*(A_n)=+\infty$，次可加不等式直接成立。若这个和有限，则每一项都有限，且只有有限多个 $A_n$ 非空，因为每个非空集合至少与一对相交。与 $\bigcup_n A_n$ 相交的每一对，至少在某个 $A_n$ 的计数中出现一次，所以并集的计数不超过各项计数之和。由定义 2.1，$\rho^*$ 是外测度。

若 $E$ 是若干整对的并，每一对 $P_k$ 或全在 $E$ 内，或全在 $E$ 外。对任意 $T\subseteq X$，与 $T$ 相交的那些对恰好分成两类：与 $T\cap E$ 相交的对，以及与 $T\setminus E$ 相交的对。若总对数有限，两类的计数按整数相加；若总对数无限，至少一类的计数是 $+\infty$。在两种情形下，式 (2.1) 都成立。

反过来，若 $E$ 不是整对的并，就有某一对 $P_k$ 的一个点在 $E$ 中，另一个点不在。取 $T=P_k$，式 (2.1) 左端为 $1$，右端为 $1+1=2$，因此 $E$ 不可测。特别地，当 $E=\{1\}$ 时，取 $T=P_1$ 得到的正是 $1$ 和 $2$；但取 $T=X$，左端为 $+\infty$，右端为 $1+(+\infty)=+\infty$。整空间的检验没有发现这一对被切开。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 若 $A$ 可测，取 $M=A$，则 $\mu^*(M\setminus A)=0<\varepsilon$。反过来，对每个 $n\ge 1$，取一个可测集 $M_n\supseteq A$，使 $\mu^*(M_n\setminus A)<1/n$。令 $M=\bigcap_{n=1}^\infty M_n$。定理 2.9 保证可测集族是 $\sigma$ 代数，故由取补和可列并的封闭性，$M$ 可测，且仍包含 $A$。又因为 $M\setminus A\subseteq M_n\setminus A$ 对每个 $n$ 成立，单调性给出
$$
0\le \mu^*(M\setminus A)<1/n\qquad(n\ge 1).
$$
所以 $\mu^*(M\setminus A)=0$。由命题 2.6，$M\setminus A$ 可测；再由命题 2.7 的集合差封闭性，$A=M\setminus(M\setminus A)$ 可测。这里估计的是多出来的部分，并没有用两个集合的总量作差。

改成 $\mu^*(M)\le\mu^*(A)+\varepsilon$ 后，必要性仍成立，但充分性不成立。用练习 2.4 的 $\rho^*$，取 $A=\{1\}$、$M=P_1$。$M$ 可测且包含 $A$，并且 $\rho^*(M)=\rho^*(A)=1$，所以修改后的不等式对每个 $\varepsilon>0$ 都成立。但 $A$ 切开了 $P_1$，不可测。事实上，多出来的 $\{2\}$ 的外测度也是一，并没有因为两个总量相等就变成零。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1　解。**　记指标集为 $J$。选取全部指标得到 $X$。若 $A=\bigcup_{j\in I}E_j$，其中 $I\subseteq J$，则由各块互不相交且覆盖 $X$，
$$
X\setminus A=\bigcup_{j\in J\setminus I}E_j.
$$
若 $A_n=\bigcup_{j\in I_n}E_j$，则 $\bigcup_{n\ge1}A_n$ 是指标属于 $\bigcup_{n\ge1}I_n$ 的各块的并。因此 $\mathcal A$ 满足 $\sigma$ 代数的条件。

若 $f$ 在每块上为常数，则对每个 $q\in\mathbb Q$，$\{f>q\}$ 是那些常数值大于 $q$ 的块的并，故由命题 3.2，$f$ 可测。反过来，若同一块中有 $x,y$ 使 $f(x)<f(y)$，则可以选有理数 $q$ 严格介于这两个值之间：对于有限值，用有理数的稠密性；若一端为无穷值，只需在有限值的相应一侧取有理数；若两端分别为 $-\infty,+\infty$，任意有理数均可。于是 $\{f>q\}$ 含 $y$ 而不含 $x$，不可能是整块的并。这与命题 3.2 的必要条件矛盾。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2　解。**　若 $f$ 可测，由命题 3.2 及可列交的封闭性，
$$
\{f=+\infty\}=\bigcap_{n\ge1}\{f>n\}\in\mathcal A.
$$
这里每个有限实数都不超过某个正整数，故不可能出现在交集中。

反过来，若 $\{f=+\infty\}$ 可测，则对任意实数 $t$，
$$
\{f>t\}=\{f=+\infty\}\ \cup\
\bigcup_{\substack{a,b\in\mathbb Q\\t<a<b}} f^{-1}((a,b)).
$$
有限值 $f(x)>t$ 时，可以选 $t<a<f(x)<b$；而落入任一这样的开区间就必有 $f(x)>t$。$+\infty$ 由第一项补入，$-\infty$ 不被计入。右边是可列并，故由命题 3.2 得到 $f$ 可测。

换成 $\{f=-\infty\}\in\mathcal A$ 也成立。因为有限值点组成的集合
$$
F=\bigcup_{n\ge1} f^{-1}((-n,n))
$$
由假设可测，而两个无穷值水平集与 $F$ 互不相交，并为 $X$。其中任一个无穷值水平集可测，就可用另两部分的补集得到另一个可测。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3　解。**　按阈值的符号，有
$$
\{r>t\}=
\begin{cases}
\{0<g<1/t\},&t>0,\\
\{g>0\},&t=0,\\
\{g\ge0\}\cup\{g<1/t\},&t<0.
\end{cases}
$$
当 $t>0$ 时，只有 $g>0$ 才可能满足 $r>t$；此时 $1/g>t$ 等价于 $g<1/t$。当 $t=0$ 时，正倒数恰好来自正分母。若 $t<0$，所有 $g\ge0$ 的点都满足 $r\ge0>t$，包括补零的点。在 $g<0$ 处，把 $1/g>t$ 乘以 $g$ 得 $1<tg$，再除以负数 $t$ 得 $g<1/t$。

因为 $g$ 可测，右侧各集合由命题 3.2 以及有限交、并的封闭性可测。同一判据说明 $r$ 可测。现在 $h=fr$ 在每个点都成立，包括 $g=0$ 的点。由命题 3.5 的实值乘积结论，$h$ 可测。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4　解。**　函数 $x\mapsto x$ 从 $X$ 到 $\mathbb R$ 可测，因为任一实 Borel 集 $B$ 的原像为 $X\cap B$。反复使用命题 3.5 的乘积与加法结论，得到各 $u_n$ 可测。它们都非负，视作扩展实值函数仍可测，故由命题 3.6，$u$ 可测。

当 $0\le x<1$ 时，将有限和乘以 $1-x$，各中间项抵消，得到
$$
(1-x)u_n(x)=x-x^{n+1}.
$$
因 $x^{n+1}\to0$，且 $u_n(x)$ 随 $n$ 非递减，其上确界等于极限 $x/(1-x)$：极限是各项的上界，而任何更小的数都会被后面的项超过。当 $x=1$ 时，$u_n(1)=n$，故 $u(1)=+\infty$。于是
$$
u(x)=
\begin{cases}
x/(1-x),&0\le x<1,\\
+\infty,&x=1,
\end{cases}
\qquad
\{u\ge1\}=[1/2,1].
$$
对于 $x<1/2$，上确界小于 $1$，没有任何一项达到 $1$。对于 $x>1/2$，上确界严格大于 $1$，必有一项超过 $1$，否则 $1$ 就是上界。剩下的 $x=1/2$ 满足 $u_n(1/2)=1-2^{-n}<1$，故
$$
\bigcup_{n\ge1}\{u_n\ge1\}=(1/2,1].
$$
两个集合恰好相差点 $1/2$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5　解。**　先设 $f$ 可测且 $f(x)\le M$ 对所有 $x\in X$ 成立，其中 $M$ 有限。给定 $\varepsilon>0$，选正整数 $n$，使得 $n>M$ 且 $2^{-n}<\varepsilon$。定理 3.8 所构造的 $s_n$ 是非负简单函数。因为所有读数都小于最高档 $n$，该定理证明中的档宽估计在每个 $x$ 处都适用，给出 $s_n(x)\le f(x)<s_n(x)+\varepsilon$。

反过来，先用 $\varepsilon=1$ 取一个满足条件的 $s$。它只取有限多个实值，故有有限上界 $C$，于是 $f\le C+1$。再对每个 $n\ge1$ 用 $\varepsilon=1/n$ 取一个非负简单函数 $v_n$。对每个 $x$，
$$
f(x)-1/n\le v_n(x)\le f(x).
$$
所以 $\sup_{n\ge1}v_n(x)=f(x)$：右侧是上界，而任何小于 $f(x)$ 的数在 $1/n$ 小于两者之差时都会被 $v_n(x)$ 超过。这里不要求 $v_n$ 随 $n$ 单调。各 $v_n$ 都非负且可测，故命题 3.6 给出 $f$ 可测。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 三个示性函数涉及的集合都可测。按各点所在的地段，得到下列水平集：
$$
\begin{array}{c|l|c}
a & \{s=a\} & \lambda(\{s=a\})\\ \hline
0 & \mathbb R\setminus[0,3) & \infty\\
2 & [0,1) & 1\\
3 & [2,3) & 1\\
5 & (1,2) & 1\\
9 & \{1\} & 0
\end{array}
$$
零值层包含所有 $[3,3+n)$，其测度不小于任意正整数 $n$，所以为无穷。$(1,2)$ 是 $[1,2)$ 去掉零测度的单点 $\{1\}$，由测度有限可加性仍有测度 $1$。在 $x=1$ 处三项都有贡献，故取值为 $2+3+4=9$。

由定义 4.2，
$$
\int_{\mathbb R}s\,d\lambda
=0\cdot\infty+2\cdot1+3\cdot1+5\cdot1+9\cdot0=10.
$$
另一种算法不必先拆出重叠部分。对三个非负简单函数反复使用命题 4.4 的加法公式，再用命题 4.3 的示性函数积分公式，得到
$$
\int_{\mathbb R}s\,d\lambda
=2\lambda([0,2))+3\lambda([1,3))+4\lambda(\{1\})
=2\cdot2+3\cdot2+4\cdot0=10.
$$

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 给定定义 4.5 中的任一候选 $s\in\mathcal S(f)$，将它在 $N$ 上置零，得到 $s_0=s\mathbf{1}_{X\setminus N}$。设 $s$ 取值为 $a_i$ 的水平集为 $E_i$。将每个 $E_i$ 分成 $E_i\setminus N$ 和 $E_i\cap N$，所得有限可测划分上 $s$ 和 $s_0$ 都是常值。由定义 4.1，$s_0$ 仍是非负简单函数。各 $E_i\cap N$ 可测且测度为零，由命题 4.3，
$$
\int_X s\,d\mu
=\sum_i a_i\mu(E_i\setminus N)+\sum_i a_i\mu(E_i\cap N)
=\int_X s_0\,d\mu.
$$
在 $X\setminus N$ 上，$s_0=s\le f\le g$；在 $N$ 上，$s_0=0\le g$。因此 $s_0\in\mathcal S(g)$，所以 $\int_X s\,d\mu=\int_X s_0\,d\mu\le\int_X g\,d\mu$。对所有 $s\in\mathcal S(f)$ 取上确界，得到所求不等式。若 $f=g$ 在 $X\setminus N$ 上成立，交换 $f,g$ 又得到反向不等式，所以积分相等，包括两者都为无穷的情形。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 记 $A_t=\{f\ge t\}$；它是 Borel 集 $[t,\infty]$ 的原像，故可测。对有限的 $t>0$，非负简单函数 $t\mathbf{1}_{A_t}$ 逐点不超过 $f$。由命题 4.3 的示性函数积分公式及定义 4.5，
$$
t\mu(A_t)=\int_X t\mathbf{1}_{A_t}\,d\mu\le\int_X f\,d\mu.
$$

如果积分为零，取 $t=1/n$，得到 $\mu(A_{1/n})=0$。因为 $\{f>0\}=\bigcup_{n\ge1}A_{1/n}$，它也是零测集：把并中的每一项去掉此前已出现的部分，就得到两两不交的可测零测集，再用第一章的可列可加性即可。反过来，若 $\mu(\{f>0\})=0$，则 $f$ 在这个可测零测集以外为零，满足例题 4.9 的条件，故积分为零。因此充要条件是 $\mu(\{f>0\})=0$。

最后，若 $I=\int_X f\,d\mu<\infty$，可测集 $\{f=\infty\}$ 包含于每个 $A_t$。由测度单调性及上面的估计，$\mu(\{f=\infty\})\le I/t$ 对每个有限的 $t>0$ 成立。右端可以任意小，故该集合的测度为零。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 当 $t<0$ 时，$\{f>t\}=X$；当 $t=0$ 时，它是 $(0,1)$；当 $t>0$ 时，它是 $(0,\min\{1,1/t\})$。这些集合均可测，故由第三章的可测性判据，$f$ 可测。

对正整数 $k$，令 $B_k=[2^{-k},2^{1-k})$。这些区间两两不交，$\lambda(B_k)=2^{-k}$。若 $x\in B_k$，则 $x<2^{1-k}$，所以 $f(x)>2^{k-1}$。因此对每个正整数 $n$，非负简单函数
$$
s_n=\sum_{k=1}^n 2^{k-1}\mathbf{1}_{B_k}
$$
都逐点不超过 $f$。由命题 4.3 和定义 4.5，
$$
\int_X f\,d\lambda\ \ge\ \int_X s_n\,d\lambda
=\sum_{k=1}^n 2^{k-1}2^{-k}=\frac n2.
$$
这个下界没有有限上限，故积分为 $\infty$。这里 $\lambda(X)=1$，而且 $f$ 在每一点都有限；这两个条件加在一起仍不能保证积分有限。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 任取满足 $u\ge h$ 的非负简单函数 $u$。因为 $h(k)>0$ 对每个 $k$ 都成立，$u$ 的每个取值都是正数。又因为取值只有有限多个，其中有最小值 $a>0$。于是 $a\mathbf{1}_X\le u$，从命题 4.4 的单调性及命题 4.3 的示性函数积分公式得到
$$
\int_X u\,d\nu\ge\int_X a\mathbf{1}_X\,d\nu=a\nu(X)=\infty.
$$
这样的上方简单函数确实存在，例如常值函数 $1$。但它们的积分全是 $\infty$，所以上方下确界为 $\infty$。例题 4.8 所算出的下方上确界却是 $1$。因此，哪怕 $h$ 有界，两种定义也可能给出不同结果。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 令 $S_n=\sum_{k=1}^n h_k$。由命题 5.5 逐项相加，$S_n$ 非负可测，且 $\int S_n\,d\mu=\sum_{k=1}^n\int h_k\,d\mu$。由于每一项非负，$S_n$ 逐点递增到所给级数的和。定理 5.1 保证和函数可测，并且把积分与 $n\to\infty$ 的极限交换。右边有限和的极限就是所求的无穷级数，故等式成立，包括极限为无穷大的情形。

在本题的具体函数中，第 $k$ 项的积分是区间长度 $2^{-k}$，故 $\int_{[0,1]}H\,d\lambda=\sum_{k=1}^\infty 2^{-k}=1$。在 $0$ 处每项都是 $1$，所以 $H(0)=+\infty$；对每个 $x>0$，当 $k$ 充分大时 $2^{-k}<x$，余下各项都为零。因此只有 $0$ 处取无穷大。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 若 $\int u\,d\mu=0$，对每个整数 $m\ge1$ 令 $B_m=\{u\ge1/m\}$。由第四章的简单函数积分公式和单调性，
$$
0\le m^{-1}\mu(B_m)=\int m^{-1}\mathbf{1}_{B_m}\,d\mu\le\int u\,d\mu=0.
$$
故每个 $B_m$ 都是零测集，$\{u>0\}=\bigcup_m B_m$ 也是零测集。反过来，若 $\{u>0\}$ 零测，则每个不超过 $u$ 的非负简单函数，其正值格都在这个零测集内，积分为零。对这些积分取上确界，得到 $\int u\,d\mu=0$。

在 $f<\infty$ 的点上令 $v=g-f$，在 $f=\infty$ 的点上令 $v=0$。前一种情形只从 $g$ 减去有限值，后一种情形因 $g=\infty$，仍有 $f+v=g$。对 $t\ge0$，
$$
\{v>t\}=\bigcup_{q\in\mathbb Q}\bigl(\{f<q\}\cap\{g>q+t\}\bigr).
$$
这个等式来自有理数的稠密性，在 $g=\infty$、$f<\infty$ 时也成立。对 $t<0$，$\{v>t\}=X$。由第三章的水平集判据，$v$ 非负可测。命题 5.5 给出 $\int g\,d\mu=\int f\,d\mu+\int v\,d\mu$，相同的有限积分值迫使 $\int v\,d\mu=0$。由前一问，$\{v>0\}=\{f<g\}$ 零测。

若在 $\mathbb R$ 上使用 Lebesgue 测度，取 $f\equiv1$、$g\equiv2$，则两个积分都是无穷大，而 $\{f<g\}=\mathbb R$ 不是零测集。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 由于 $f=\inf_n f_n$ 且 $\{f<t\}=\bigcup_n\{f_n<t\}$，由第三章的水平集判据，$f$ 可测。令 $N=\{f_1=\infty\}$。对每个正整数 $m$，有 $m\mathbf{1}_N\le f_1$，故 $m\mu(N)\le\int f_1\,d\mu<\infty$。让 $m$ 增大，得到 $\mu(N)=0$。

把各 $f_n$ 和 $f$ 在 $N$ 上改为零，分别记为 $\widetilde f_n$ 和 $\widetilde f$。它们都是有限实值可测函数，且仍有 $\widetilde f_n\downarrow\widetilde f$。原函数等于改后的函数加上它在 $N$ 上的部分；后者由练习 5.2 的零积分判据积分为零。因此命题 5.5 保证改值前后的积分相等。

现在令 $d_n=\widetilde f_1-\widetilde f_n$、$d=\widetilde f_1-\widetilde f$。这些都是有限实值可测函数之差，非负且 $d_n\uparrow d$。设 $A=\int\widetilde f_1\,d\mu<\infty$。由命题 5.5，
$$
A=\int\widetilde f_n\,d\mu+\int d_n\,d\mu,
\qquad
A=\int\widetilde f\,d\mu+\int d\,d\mu.
$$
各项积分都有限。由定理 5.1，$\int d_n\,d\mu\uparrow\int d\,d\mu$，故 $\int\widetilde f_n\,d\mu=A-\int d_n\,d\mu\downarrow A-\int d\,d\mu=\int\widetilde f\,d\mu$。换回原函数即得结论。所有逐点减法都在改成有限值之后进行，所有积分值的减法也都只涉及有限数。

若不要求 $\int f_1\,d\mu<\infty$，可在 $\mathbb R$ 上用 Lebesgue 测度取 $f_n=\mathbf{1}_{[n,\infty)}$。它们逐点递减到零，但每个 $[n,\infty)$ 都包含任意长的有限区间，所以每个积分都是无穷大，极限不等于零函数的积分。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 每个正长度的小区间都含有无理点，且 $h\ge0$，所以每个分划的下和都为零。为估计上和，先固定 $N\ge1$，再把 $[0,1]$ 等分成 $m$ 个小区间。以闭小区间来取上确界时，每个点至多属于两个小区间；因而含有 $r_1,\ldots,r_N$ 中任一点的小区间至多有 $2N$ 个。这些区间上的上确界至多为 $1$，对上和的总贡献至多为 $2N/m$。其余区间至多含有编号大于 $N$ 的有理点，故上确界至多为 $2^{-N}$，总贡献至多为 $2^{-N}$。

于是上和不超过 $2N/m+2^{-N}$。给定任意 $\varepsilon>0$，先取 $N$ 使 $2^{-N}<\varepsilon/2$，再取 $m$ 使 $2N/m<\varepsilon/2$。上和与下和之差便小于 $\varepsilon$。由 Darboux 判别法，$h$ Riemann 可积，且积分为零；由定理 5.6，它的 Lebesgue 积分也为零。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 令 $w_{p,n}(x)=(\max\{x,1/n\})^{-p}$。因为 $p>0$，底数随 $n$ 非增时，负幂随 $n$ 非降。对 $x>0$，当 $1/n\le x$ 时，$w_{p,n}(x)=x^{-p}$；对 $x=0$，$w_{p,n}(0)=n^p\uparrow\infty$。所以 $w_{p,n}\uparrow w_p$，定理 5.1 给出可测性及积分的极限等式。

对每个 $n$，$w_{p,n}$ 是有界非负连续函数，在闭区间上 Riemann 可积。由定理 5.6，它的 Lebesgue 积分可用 Riemann 积分计算。在 $[0,1/n]$ 上它等于 $n^p$，所以
$$
\int_{[0,1]}w_{p,n}\,d\lambda=n^{p-1}+\int_{1/n}^1 x^{-p}\,dx.
$$
若 $0<p<1$，第二项等于 $(1-n^{p-1})/(1-p)$，而 $n^{p-1}\to0$。若 $p=1$，右边是 $1+\log n$，趋于无穷大。若 $p>1$，第一项本身就趋于无穷大，第二项又非负。因此
$$
\int_{[0,1]}w_p\,d\lambda
=\begin{cases}
1/(1-p),&0<p<1,\\
+\infty,&p\ge1.
\end{cases}
$$

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解**

固定 $x\in A$。每个尾部都含有任意大的偶数 $k$，这些项满足 $f_k(x)=1/k$。所有项都非负，因此尾部下确界为 $0$。对 $x\in B$，改取奇数项，同样得到下确界为 $0$。所以每个 $g_n$ 都是零函数，尽管没有一项 $f_k$ 在任何点取零值。

由第四章的简单函数积分公式和第五章的非负加法，$\int f_n=\tfrac12+\tfrac1n$。定理 6.1.1 左、右两侧分别为
$$
\int\liminf_n f_n=0,\qquad
\liminf_n\int f_n=\frac12.
$$
常数 $2$ 是共同的可积上界，因为空间的测度为 $1$。但是在 $A$ 的每一点，奇数项趋于 $1$、偶数项趋于 $0$；在 $B$ 上两者对调。因此函数列在任何点都不收敛，而整个空间的测度不是零。定理 6.3.3 缺少几乎处处收敛这一假设，不能使用。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解**

把各项下界不等式和下极限等式的例外集并成一个可测零测集。将 $u_n,u,h$ 都在这个集合上置零。由引理 6.3.2，积分不变，而现在 $u_n+h\ge0$、$u=\liminf_n u_n$ 处处成立。

在每个点，给所有项加上同一个有限数 $h(x)$，会给每个尾部的下确界加上这个数。因此 $\liminf_n(u_n+h)=u+h$，特别地，$u+h\ge0$。对非负可测函数列 $u_n+h$ 用定理 6.1.1，得
$$
\int(u+h)\le \liminf_n\int(u_n+h).
$$
这些和都是可积函数，故由命题 6.2.2，两边分别是 $\int u+\int h$ 和 $\liminf_n\int u_n+\int h$。后一等式用到了下极限可提出有限的常数 $\int h$。消去这个常数即得结论。

反例取 $I_n=(1/(n+1),1/n)$，$u_n=-n(n+1)\mathbf{1}_{I_n}$。每一点最终都不在 $I_n$ 内，所以 $u_n\to u=0$。此时 $u_n^+=0$，而 $u_n^-=n(n+1)\mathbf{1}_{I_n}$ 的积分是 $n(n+1)|I_n|=1$，其中 $|I_n|$ 是区间长度。按定义 6.2.1，$\int u_n=-1$。若没有共同下界仍使用该不等式，就会得到错误的 $0\le-1$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解**

因为 $f$ 可测，$A_n$ 是可测集。由定义有 $(1/n)\mathbf{1}_{A_n}\le |f|$，故第四章的简单函数公式和非负积分单调性给出
$$
\frac1n\mu(A_n)\le\int |f|<\infty.
$$
于是 $\mu(A_n)\le n\int |f|$，特别地，$A_n$ 的测度有限。

由第三章的可测函数运算性质，截断函数 $\max\{-n,\min\{f,n\}\}$ 可测；把它在可测集 $A_n$ 外置零，得到的 $p_n$ 仍可测。它满足 $|p_n|\le n$，也满足 $|p_n|\le |f|$，因为截断和置零都不会增大绝对值。若 $f(x)=0$，则 $p_n(x)=0$ 对每个 $n$ 都成立；若 $f(x)\ne0$，那么 $n$ 充分大时有 $1/n<|f(x)|\le n$，既不会置零，也不需要截断，所以 $p_n(x)=f(x)$。因此 $p_n\to f$ 处处成立。共同上界 $|f|$ 非负可测且积分有限，定理 6.3.3 给出 $\int|p_n-f|\to0$ 和 $\int p_n\to\int f$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解**

区间 $D_n$ 两两不交，每个点至多属于其中一个区间，所以在每一点，$v_n$ 至多有一项非零，且 $v_n\to0$。区间 $D_n$ 长为 $2^{-n}$，由简单函数公式，
$$
\int |v_n|=\frac{2^n}{n}\,2^{-n}=\frac1n\longrightarrow0.
$$

若有非负可积函数 $H$ 几乎处处支配每个 $v_n$，就可以去掉所有支配不等式的共同零测例外集。由于 $D_n$ 两两不交，其余点上有 $H\ge\sum_{n=1}^m v_n$，对每个正整数 $m$ 都成立。由引理 6.3.2、非负积分单调性和第五章的非负加法，
$$
\int H\ge\int\sum_{n=1}^m v_n=\sum_{n=1}^m\frac1n.
$$
右侧无界：从 $n=2^j+1$ 到 $n=2^{j+1}$ 的 $2^j$ 项，每项至少为 $2^{-(j+1)}$，每组之和至少为 $1/2$。这与 $\int H<\infty$ 矛盾。由此可见，共同的可积上界是支配收敛定理的充分条件，并不是绝对误差积分趋于零的必要条件。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解**

令 $W_m=\sum_{k=1}^m|u_k|$，$H=\lim_m W_m$。各个 $W_m$ 非负可测，且逐点递增。由第五章的单调收敛定理及非负加法，$H$ 可测，并且
$$
\int H=\lim_{m\to\infty}\int W_m
=\lim_{m\to\infty}\sum_{k=1}^m\int|u_k|<\infty.
$$
记 $N=\{H=\infty\}$。由 $m\mathbf{1}_N\le H$ 和非负积分单调性，$m\mu(N)\le\int H$ 对每个 $m\ge1$ 都成立，所以 $\mu(N)=0$。在 $X\setminus N$ 上，绝对值级数有有限和，原级数因而绝对收敛。

令 $P_m=\sum_{k=1}^m u_k$。各个 $P_m$ 都是实值可测函数。在 $N$ 上把每个 $P_m$ 置零，所得函数列处处趋于题设定义的 $u$，故由第三章的可测函数极限性质，$u$ 可测。使用原来的 $P_m$ 时，仍有 $P_m\to u$ 几乎处处，且处处满足 $|P_m|\le W_m\le H$。因为 $\int H<\infty$，定理 6.3.3 给出 $u$ 可积、$\int|P_m-u|\to0$，并且 $\int P_m\to\int u$。

每个 $u_k$ 都可积，因为 $\int|u_k|$ 是所给有限和中的非负项。由命题 6.2.2，$\int P_m=\sum_{k=1}^m\int u_k$，令 $m\to\infty$ 即得积分公式。同一命题还给出
$$
\sum_{k=1}^{\infty}\left|\int u_k\right|
\le \sum_{k=1}^{\infty}\int |u_k|<\infty,
$$
所以右端的数值级数绝对收敛。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 两个因子均为 $\sigma$ 有限。由命题 7.4，先对 $j$ 积分和先对 $x$ 积分所得的内积分函数分别为
$$
U_s(x)=4\mathbf1_{(0,3/2)}(x)+3\mathbf1_{(1,2)}(x),\qquad
V_s(j)=3\mathbf1_{\{1,2\}}(j)+\mathbf1_{\{2,3,4\}}(j).
$$
前一式用到了两个计数测度分别为 $2,3$ 的集合，后一式用到了长度分别为 $3/2,1$ 的区间。矩形重叠处两项相加。积空间积分为 $4\cdot(3/2)+3\cdot1=9$。

加上 $\mathbf1_{\{1\}\times Y}$ 后，固定 $x=1$ 时增加的截面在 $Y$ 上恒为 $1$，其计数积分为 $\infty$；在其他 $x$ 处增加的截面为零。因此只有 $U_s(1)$ 变为 $\infty$。固定任一 $j$ 时，增加的截面是 $\mathbf1_{\{1\}}$，其长度积分为零，故 $V_s$ 处处不变。由定理 7.2，增加的矩形测度是 $0\cdot\infty=0$，所以积空间积分仍为 $9$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 区域 $D=\{(x,y)\in(0,1)^2:x^2<y<x\}$ 积可测：坐标函数的 Borel 原像是可测矩形，而 $D$ 是两个实值可测函数 $y-x^2$ 和 $x-y$ 同时为正的区域。故可对非负积可测函数 $2y\mathbf1_D$ 使用定理 7.7。

固定 $x$ 时，$x^2<y<x$，原积分为
$$
\int_0^1 [y^2]_{y=x^2}^{y=x}\,dx
=\int_0^1(x^2-x^4)\,dx=\frac{2}{15}.
$$
固定 $0<y<1$ 时，原不等式等价于 $y<x<\sqrt y$。所以换序后为
$$
\int_0^1\left(\int_y^{\sqrt y}2y\,dx\right)dy
=\int_0^1 2y(\sqrt y-y)\,dy
=\frac45-\frac23=\frac{2}{15}.
$$
开闭端点不影响这些长度积分，因为单点的长度为零。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 命题 7.6 给出 $(\mu\otimes\nu)(E)=\int_X u_E\,d\mu$，其中 $u_E(x)=\nu(E_x)$ 非负可测。若积分为零，则对每个整数 $n\ge1$，由单调性，
$$
0\ge \frac{1}{n}\,\mu(\{u_E\ge1/n\}),
$$
故每个集合 $\{u_E\ge1/n\}$ 都是零测集，其可数并 $\{u_E>0\}$ 也是零测集。反之，若 $u_E=0$ 几乎处处，由引理 6.3.2 在所余零测集上将其置零，积分不变，因而积分为零。

反例：两个因子都取 $[0,1]$ 上的 Borel 长度测度，令 $E=\{0\}\times[0,1]$。由矩形公式，积测度为零，但 $x=0$ 的截面为 $[0,1]$，其长度为 $1$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 记 $E=\{(x,t):t<u(x)\}$。由正有理数的稠密性，对 $0<t<u(x)$，总存在有理数 $q$ 满足 $t<q<u(x)$；当 $u(x)=\infty$ 时也如此。因此
$$
E=\bigcup_{q\in\mathbb Q,\ q>0}\{x:u(x)>q\}\times(0,q)
$$
是可数个可测矩形的并。固定 $x$，竖截面为 $(0,u(x))$，在 $u(x)=0$ 时为空，在 $u(x)=\infty$ 时为整个 $T$，长度总为 $u(x)$。固定 $t$，横截面为 $\{x:u(x)>t\}$。对 $E$ 使用命题 7.6 即得
$$
\int_X u\,d\mu=\int_0^\infty\mu(\{x:u(x)>t\})\,dt.
$$
对 $u(x)=x^{-1/2}$，$0<t\le1$ 时右侧内测度为 $1$；$t>1$ 时条件化为 $0<x<t^{-2}$，内测度为 $t^{-2}$。故长度积分为 $\int_0^1 1\,dt+\int_1^\infty t^{-2}\,dt=2$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 在 $[0,1]^2$ 中，$\{(x,y):x<y\}$ 可写成可数并
$$
\bigcup_{q\in\mathbb Q\cap(0,1)} [0,q)\times(q,1] .
$$
交换坐标可得 $\{(x,y):y<x\}$ 也积可测。两者并集的补就是可测对角线 $\Delta$。固定 $x$，竖截面是长度为零的单点；固定 $y$，横截面是计数测度为 $1$ 的单点。因此
$$
\int_X\!\left(\int_Y\mathbf1_\Delta(x,y)\,d\nu(y)\right)d\mu(x)=0,\qquad
\int_Y\!\left(\int_X\mathbf1_\Delta(x,y)\,d\mu(x)\right)d\nu(y)=1.
$$
第一个外积分是零函数的积分，不因 $\mu(X)=\infty$ 而改变。$\mu$ 不满足 $\sigma$ 有限性：计数测度有限的集合必有限，可数个有限集的并不可能盖住不可数的 $[0,1]$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 两因子都 $\sigma$ 有限，$f$ 由可测坐标经连续运算得到，因而积可测。因为 $0<y<1$、$x>0$，
$$
|f(x,y)|\le e^{-x}.
$$
对这个非负上界用Tonelli 公式 (8.1)，先在长度为 $1$ 的 $y$ 区间积分，得到它的积积分为 $\int_0^\infty e^{-x}\,dx=1$。这里从有限区间取极限用的是非负函数的单调收敛。因此 $f$ 绝对可积，可以用定理 8.4 换序。对每个 $y\in(0,1)$，$\int_0^\infty e^{-(1+y)x}\,dx=1/(1+y)$，所以所求积分为
$$
\int_0^1\frac{1-2y}{1+y}\,dy
=\int_0^1\left(\frac{3}{1+y}-2\right)dy
=3\log 2-2 .
$$

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 充要条件是：至少一个因子几乎处处为零，或者两个因子都绝对可积。

事实上，$a(x)b(y)$ 积可测。令 $A=\int_X|a|\,d\mu$、$B=\int_Y|b|\,d\nu$。由Tonelli 公式 (8.1)，只需考察 $x\mapsto\int_Y |a(x)b(y)|\,d\nu(y)$ 的积分。若 $B=0$，则 $b=0$ 在 $Y$ 上几乎处处成立，每条这样的内积分都是零。若 $A=0$，则对几乎所有 $x$ 有 $a(x)=0$，内积分也几乎处处为零，即使 $B=+\infty$。这两种情形下积积分都为零，不必把零与无穷相乘。

现设 $A>0$、$B>0$。若 $B=+\infty$，在 $\{|a|>0\}$ 上内积分等于 $+\infty$。这个集合有正测度，否则 $A$ 就为零；因此积积分为无穷。若 $0<B<\infty$，内积分为 $B|a(x)|$，其外积分为 $BA$，恰在 $A<\infty$ 时有限。这就证明了充要条件。

当 $A,B$ 都有限时，固定任一 $x$，按正负部的定义及非负积分的齐次性，有
$\int_Y a(x)b(y)\,d\nu(y)=a(x)\int_Y b\,d\nu$；当 $a(x)<0$ 时，正、负部交换。由定理 8.4，
$$
\int_{X\times Y} f\,dm
=\left(\int_X a\,d\mu\right)\left(\int_Y b\,d\nu\right).
$$

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 令 $s(0)=0$，$s(t)=1/t$ 对 $0<t\le1$，并设
$$
f(x,y)=\mathbf 1_E(x)s(y)+s(x)\mathbf 1_H(y).
$$
这是有限值、非负的积可测函数。它在 $(E\times[0,1])\cup([0,1]\times H)$ 外为零；由矩形公式，这个并集的积测度为零。由单调收敛，$\int_0^1 s(t)\,dt=\lim_n\log n=+\infty$。

若 $x\in E$，则 $f_x\ge s$，所以 $f_x$ 不可积。若 $x\notin E$，则 $f_x=s(x)\mathbf 1_H$，积分为零。同样，若 $y\in H$，则 $f^y\ge s$，不可积；若 $y\notin H$，则 $f^y=s(y)\mathbf 1_E$，积分为零。这个构造也适用于其中一个例外集或两个例外集都为空的情形。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 对每个 $k\ge1$，在行、列编号都属于 $\{2k-1,2k\}$ 的方块内，按编号顺序填入
$$
\begin{pmatrix}
1&-1\\
-1&1
\end{pmatrix},
$$
其余位置填零。单点是可测矩形，整个积空间可数，所以任意子集都积可测，所构造的函数也积可测。

每行、每列都恰有一个 $1$ 和一个 $-1$，所以每次内积分都为零，两种迭代积分也都为零。另一方面，对 $f^+$ 和 $f^-$ 来说，每行的积分都等于 $1$。计数测度是 $\sigma$ 有限的，对这两个非负函数用Tonelli 公式 (8.1)，其积积分都是 $\sum_{n=1}^\infty 1=+\infty$。因此 $f$ 不满足定理 8.4 的绝对可积条件。两个迭代结果恰好相同，并没有为 $f$ 定义一个有符号的积积分。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 对每个有理数 $q$，按完备化的可测集描述，选取 $B_q,N_q\in\mathcal F$，使
$$
\{u>q\}\mathbin{\triangle}B_q\subseteq N_q,\qquad m(N_q)=0 .
$$
令 $N=\bigcup_{q\in\mathbb Q}N_q$，则 $N$ 是积可测零测集。令 $v=u$ 于 $N$ 外，并在 $N$ 上令 $v=0$。对每个有理数 $q$，若 $q\ge0$，则 $\{v>q\}=B_q\setminus N$；若 $q<0$，则 $\{v>q\}=(B_q\setminus N)\cup N$。这些集合均属于 $\mathcal F$。有理端点的这些半直线生成实数的 Borel $\sigma$ 代数，故 $v$ 积可测。

若 $\int |u|\,d\bar m<\infty$，则 $v$ 在完备化下也绝对可积，且 $\int v\,d\bar m=\int u\,d\bar m$。对 $v^+,v^-$ 用原积 $\sigma$ 代数上的非负简单函数递增逼近；每个简单函数在 $m$ 和 $\bar m$ 下的积分相同。由单调收敛，$v$ 在 $m$ 下绝对可积，且 $\int v\,dm=\int u\,d\bar m$。

Tonelli 公式 (8.1) 用于 $\mathbf 1_N$，给出 $\nu(N_x)=0$ 对 $\mu$ 几乎所有 $x$ 成立，$\mu(N^y)=0$ 对 $\nu$ 几乎所有 $y$ 成立。以 $x$ 为例，在 $\nu(N_x)=0$ 时，$u_x$ 只在可测零测集 $N_x$ 内可能不同于 $v_x$。对任一 Borel 集，$u_x$ 的原像在 $N_x$ 外与 $v_x$ 的原像一致，在 $N_x$ 内的部分是零测集的子集；由 $\nu$ 的完备性，后者也可测。因此 $u_x$ 可测。同理，由 $\mu$ 的完备性，在 $\mu(N^y)=0$ 时 $u^y$ 可测。

再排除定理 8.4 对 $v$ 给出的不可积截面的参数集。在余下的参数上，$u$ 的相应截面与 $v$ 的截面几乎处处相等，因而可积，积分相等。把两个方向的内积分函数在各自排除的可测零测集上补零，就得到与 $v$ 的外层积分函数几乎处处相等的可测函数。由定理 8.4，两种迭代积分都等于 $\int v\,dm=\int u\,d\bar m$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 两个坐标函数在 $(I^2,\mathcal L\otimes\mathcal L)$ 上可测：对实线的 Borel 集 $C$，它们的原像分别是 $(C\cap I)\times I$ 和 $I\times(C\cap I)$。由命题 3.5，同一可测空间上的两个实值可测函数之差仍可测，故 $(x,y)\mapsto x-y$ 可测。$\mathbb Q$ 是可数个闭单点的并，是 Borel 集，因此 $\{(x,y)\in I^2:x-y\in\mathbb Q\}$ 积可测。加上可测矩形 $\{0\}\times I$，仍得积可测集。

竖直截面和水平截面分别为
$$
E_x=
\begin{cases}
I,&x=0,\\
(x+\mathbb Q)\cap I,&x\ne 0,
\end{cases}
\qquad
E^y=((y+\mathbb Q)\cap I)\cup\{0\}\quad(y\in I).
$$
因为 $\mathbb Q=-\mathbb Q$，两种解法中出现的有理数平移都是上述形式。除 $E_0=I$ 外，列出的截面都至多可数，故长度为零。竖直方向恰在 $x=0$ 处有正长度截面，水平方向没有。两因子均为有限测度，且 $E$ 积可测，由定理 9.3 得 $(\lambda\otimes\lambda)(E)=0$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 不能。若 $A,B$ 均在 $I$ 中具有全测度，则
$$
I\setminus(A\cap B)=(I\setminus A)\cup(I\setminus B)
$$
是零集，故 $\lambda(A\cap B)=1$。取 $t\in A\cap B$，则 $(t,t)\in\Delta\cap(A\times B)$。

对每个固定的 $x$，只要从纵坐标中删去 $\{x\}$ 就避开了 $\Delta_x$。定理 9.3 允许纵坐标的例外集依赖于 $x$；它没有断言存在一个对所有 $x\in A$ 都管用的全测度集 $B$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 若 $W\in\mathcal L$，则 $W\times I$ 是可测矩形，且 $D_W=(W\times I)\cap\Delta$。由例题 9.4，$D_W$ 积可测。

反过来，令 $\delta:I\to I^2$，$\delta(t)=(t,t)$。对于每个 $A,B\in\mathcal L$，有 $\delta^{-1}(A\times B)=A\cap B\in\mathcal L$。原像属于 $\mathcal L$ 的那些子集构成 $I^2$ 上的一个 $\sigma$ 代数，因为取原像保补集和可数并。该 $\sigma$ 代数包含生成矩形，故包含 $\mathcal L\otimes\mathcal L$。若 $D_W$ 积可测，则 $W=\delta^{-1}(D_W)\in\mathcal L$。

取 $W$ 为例题 9.8 中的 $V$，便有 $D_W\notin\mathcal L\otimes\mathcal L$。每个方向的截面都是空集或单点，因而都可测且零测。又因为 $D_W\subseteq\Delta$，而 $\Delta$ 是积可测零集，所以 $D_W$ 属于完成后的积 $\sigma$ 代数，且其完成测度为零。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** $X$ 可由有限子集穷尽，每个有限子集的测度有限，所以 $\mu$ 是 $\sigma$ 有限的。$\mathcal A$ 是幂集，故 $\overline{\mathcal A}=\mathcal A$。另外，$X_0$ 是至多可数个零测单点的并，故 $\mu(X_0)=0$。

若 $E\in\overline{\mathcal P}$，命题 9.9 给出一个 $\mu$ 零集 $S$，使 $E_x\in\overline{\mathcal B}$ 对 $x\notin S$ 成立。若 $\mu(\{x\})>0$，由单调性 $x$ 不可能属于 $S$。这证明了必要性。

反过来，若 $X\setminus X_0$ 上的截面都属于 $\overline{\mathcal B}$，则
$$
E\cap((X\setminus X_0)\times Y)
=\bigcup_{x\in X\setminus X_0}(\{x\}\times E_x)
$$
是至多可数个 $\mathcal Q$ 中矩形的并，因而由命题 9.7 属于 $\overline{\mathcal P}$。剩下的部分包含于可测矩形 $X_0\times Y$。这个矩形在 $X_0$ 之外的竖直截面都是空集，故由定理 9.3 为 $\rho$ 零集。剩下的部分也属于 $\overline{\mathcal P}$，于是 $E\in\overline{\mathcal P}$。

命题 9.2 用于完成后的因子表明，$\mathcal Q$ 中的集合在每个 $x$ 处都有 $\overline{\mathcal B}$ 可测截面。反过来，若所有截面都可测，就可把 $E$ 写成至多可数个矩形 $\{x\}\times E_x$ 的并，故 $E\in\mathcal Q$。因此，若 $X_0=\varnothing$，或 $\overline{\mathcal B}$ 已包含 $Y$ 的每个子集，两个 $\sigma$ 代数的截面条件就等价。若两项都不成立，取 $x_0\in X_0$ 和 $V\subseteq Y$、$V\notin\overline{\mathcal B}$。$\{x_0\}\times V$ 满足 $\overline{\mathcal P}$ 的截面条件，却不满足 $\mathcal Q$ 的截面条件，包含便是严格的。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** $\kappa$ 的有限测度集都是有限集，可数个有限集不能覆盖不可数的 $I$。所以 $\kappa$ 不 $\sigma$ 有限。

例题 9.4 中对角线的可数矩形表示仍适用：两边的区间都是各自因子中的可测集。第二个因子的 $\sigma$ 代数是幂集，因而 $I\times V$ 也是生成矩形。于是 $E=\Delta\cap(I\times V)$ 积可测。

当 $x\in V$ 时 $E_x=\{x\}$，否则 $E_x=\varnothing$，所以 $\kappa(E_x)=\mathbf 1_V(x)$。若这个函数在第一因子上可测，则其取值为 $1$ 的集合 $V$ 也应属于 $\mathcal L$，矛盾。对每个 $y$，$E^y$ 都是空集或单点，故 $\lambda(E^y)=0$，这个函数可测。练习 7.5 中两个截面测度函数都可测，只是逐次积分值不同；这里失效得更早：虽然每个截面都可测，且每次内积分都有限，其中一个内积分却不是外变量的可测函数。

</div>
