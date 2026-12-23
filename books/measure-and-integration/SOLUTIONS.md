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

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 由推论 10.7，$\nu=f\mu$，且 $\int_X f\,\mathrm d\mu=\nu(X)<\infty$。因为 $f\mathbf1_{\{f\le M\}}$ 随 $M$ 增大递增到 $f$ 几乎处处（$f$ 几乎处处有限），单调收敛给出 $\int_{\{f>M\}} f\,\mathrm d\mu\to0$。给定 $\varepsilon>0$，选 $M\ge1$ 使尾部积分小于 $\varepsilon/2$，并取 $\delta=\varepsilon/(2M)$。若 $\mu(A)<\delta$，则
$$
\nu(A)=\int_A f\,\mathrm d\mu
\le M\mu(A)+\int_{\{f>M\}} f\,\mathrm d\mu<\varepsilon.
$$
这里只要求 $\nu$ 是有限测度，不要求 $\mu(X)$ 有限。

反例取 $\mu$ 为 $[0,\infty)$ 上的长度测度。令 $f(t)=n$ 当 $t\in[n,n+1)$、$n\ge1$，且令 $f=0$ 在 $[0,1)$ 上。则 $\nu=f\mu\ll\mu$。每段 $[n,n+1)$ 都有有限的 $\nu$ 测度，这些段连同 $[0,1)$ 覆盖全空间，故 $\nu$ 与 $\mu$ 都 $\sigma$ 有限，而 $\nu(X)=\sum_{n\ge1}n=\infty$。取 $A_n=[n,n+1/n)$，则 $\mu(A_n)=1/n\to0$，但 $\nu(A_n)=1$。所以一致的小集控制可能失效。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 记 $f=\mathrm d\nu/\mathrm d\mu$、$g=\mathrm d\eta/\mathrm d\nu$。对任意可测 $A$，用公式 (10.1) 得
$$
\eta(A)=\int_A g\,\mathrm d\nu=\int_A gf\,\mathrm d\mu.
$$
由 $\eta\ll\nu\ll\mu$ 得 $\eta\ll\mu$，用推论 10.7 的唯一性即得链式法则。改变 $f$ 的代表只在 $\mu$ 零集上改变乘积。若改变 $g$ 的代表，改动可放在某个 $\nu$ 零集 $N$ 内；因 $\int_N f\,\mathrm d\mu=\nu(N)=0$，非负性给出 $f=0$ 在 $N$ 上 $\mu$ 几乎处处成立。所以采用 $0\cdot\infty=0$ 的约定后，这种改动也不影响乘积的 $\mu$ 几乎处处值。

若 $\mu\ll\nu$ 也成立，令 $E=\{f=0\}$，则 $\nu(E)=\int_E f\,\mathrm d\mu=0$，故 $\mu(E)=0$。$f$ 也在 $\mu$ 几乎处处有限。令 $h=1/f$ 在 $\{0<f<\infty\}$ 上取值，其余处取零。于是 $hf=1$ 在 $\mu$ 几乎处处成立。由 (10.1)，对每个可测 $A$，
$$
\int_A h\,\mathrm d\nu=\int_A hf\,\mathrm d\mu=\mu(A).
$$
所以 $h$ 是 $\mathrm d\mu/\mathrm d\nu$ 的一个代表。因为 $\nu\ll\mu$，$h=1/f$ 同样在 $\nu$ 几乎处处成立。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 令 $\gamma=\mu\otimes\alpha$，$\theta$ 为以 $f(x)g(y)$ 对 $\gamma$ 加权的测度。两个因子函数各自可测，拉回积空间后乘积仍为非负可测函数。对可测矩形 $A\times B$，由第七章的 Tonelli 定理，
$$
\theta(A\times B)
=\left(\int_A f\,\mathrm d\mu\right)\left(\int_B g\,\mathrm d\alpha\right)
=(f\mu)(A)\,\beta(B).
$$
这里取 $A=X$、$B=Y$ 可知 $\theta$ 有限。由有限测度在生成矩形上的唯一性，$\theta=(f\mu)\otimes\beta$。同样按矩形检验，
$$
\nu\otimes\beta=(f\mu)\otimes\beta+\nu_{\mathrm s}\otimes\beta,
$$
因为该等式两边都是有限测度，且在每个矩形上的值由 $\nu=f\mu+\nu_{\mathrm s}$ 直接相等。

取 $\mu(N)=0$、$\nu_{\mathrm s}(X\setminus N)=0$ 的可测 $N$。此时 $\gamma(N\times Y)=0$，且 $(\nu_{\mathrm s}\otimes\beta)((X\setminus N)\times Y)=0$，所以第二项集中在 $N\times Y$ 这个乘积零集上。第一项由密度表示，故对 $\gamma$ 绝对连续。由定理 10.6 的唯一性，这正是要求的分解。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** $\mu$ 的零集只有空集，所以 $\nu\ll\mu$。假设有非负可测 $f$ 使 $\nu=f\mu$。对每个 $t\in[0,1]$，$\{t\}$ 是可测的，且 $\mu(\{t\})=1$、$\nu(\{t\})=0$。因此
$$
0=\nu(\{t\})=\int_{\{t\}}f\,\mathrm d\mu=f(t).
$$
最后一个等式即使 $f(t)=\infty$ 也成立：对这个点上按有限高度截断，积分就等于相应截断高度，再由单调收敛取极限。故 $f$ 必处处为零，与 $\nu([0,1])=1$ 矛盾。

条件失效的是参考测度 $\mu$ 的 $\sigma$ 有限性：每个 $\mu$ 有限的集合都是有限集，可数个这样的集至多覆盖一个可数集，不能覆盖 $[0,1]$。另一方面，$\nu$ 本身是有限测度。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 记 $Z_i=\mathbb E[Y\mid\mathcal G_i]$，再记 $W=\mathbb E[Z_2\mid\mathcal G_1]$；因为 $Z_2$ 可积，后一个条件期望有定义。$W$ 是 $\mathcal G_1$ 可测且可积的。对任意 $A\in\mathcal G_1$，也有 $A\in\mathcal G_2$，故两次使用式 (10.3) 得
$$
\int_A W\,\mathrm d\mathbb P
=\int_A Z_2\,\mathrm d\mathbb P
=\int_A Y\,\mathrm d\mathbb P.
$$
因此 $W$ 是给定 $\mathcal G_1$ 时 $Y$ 的条件期望，由唯一性知 $W=Z_1$ 几乎处处。

算例中，令 $C_1=[0,1/2)$、$C_2=[1/2,1]$。任何 $\mathcal G_2$ 可测的实函数必须在每个分块上为常数，否则取一个介于不同取值之间的阈值便得到一个不由整块组成的可测水平集。式 (10.3) 给出两块的常值
$$
\frac{\int_0^{1/2}t\,\mathrm dt}{1/2}=\tfrac14,\qquad
\frac{\int_{1/2}^1t\,\mathrm dt}{1/2}=\tfrac34.
$$
在平凡 $\sigma$ 代数 $\mathcal G_1$ 上，$Y$ 的条件期望只能取常值，由 $A=[0,1]$ 的积分要求，该常值就是 $\int_0^1t\,\mathrm dt=1/2$。对 $Z_2$ 取给定 $\mathcal G_1$ 的条件期望，也得到 $\tfrac12\cdot\tfrac14+\tfrac12\cdot\tfrac34=\tfrac12$，与上式一致。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** 令 $a=|f|/\|f\|_p$、$b=|g|/\|g\|_q$。Young 不等式给出非负函数 $a^p/p+b^q/q-ab$。Hölder 取等号当且仅当这个非负差值的积分为零，即差值几乎处处为零。由 Young 的等号条件，这等价于 $a^p=b^q$ 几乎处处，也就是题中的归一化关系。

若 $1<p<\infty$，令
$$
g(x)=
\begin{cases}
\overline{f(x)}\,|f(x)|^{p-2}/\|f\|_p^{p-1},&f(x)\ne0,\\
0,&f(x)=0.
\end{cases}
$$
因为 $(p-1)q=p$，有 $\int |g|^q\,\mathrm d\mu=\int |f|^p\,\mathrm d\mu/\|f\|_p^p=1$。而 $fg=|f|^p/\|f\|_p^{p-1}$，所以其积分为 $\|f\|_p$。

若 $p=1$，取 $g=\bar f/|f|$ 在 $\{f\ne0\}$ 上，其他点取 $0$。由于 $f$ 非零于等价类意义，$\{f\ne0\}$ 的测度为正，故 $\|g\|_\infty=1$；且 $fg=|f|$。这些积分若为复函数的积分，可对实部和虚部分别定义，因为绝对值可积。Hölder 给出上界，所以两种情形都找到了真正取到该上界的函数。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** Hölder 给出右端不超过 $M=\|f\|_\infty$。若 $M=0$，等式成立。否则任取 $0<a<M$，由引理 11.2，$E=\{|f|>a\}$ 的测度为正。由于 $\mu$ $\sigma$ 有限，可取有限测度的可测集列 $(X_n)$ 覆盖 $X$。若每个 $E\cap X_n$ 都为零集，则其并 $E$ 也为零集，所以存在 $B=E\cap X_n$ 使 $0<\mu(B)<\infty$。取
$$
g=\frac{\overline f}{|f|\,\mu(B)}\quad\text{在 }B\text{ 上},\qquad g=0\quad\text{在 }B\text{ 外}.
$$
则 $\|g\|_1=1$，且 $\int_X fg\,\mathrm d\mu=\mu(B)^{-1}\int_B |f|\,\mathrm d\mu\ge a$。令 $a$ 从下方趋向 $M$，得到所求等式。

对 $f(t)=t$，由靠近 $1$ 的正长度区间可知 $\|f\|_\infty=1$。但 $0<t<1$，故对非零的 $g\in L^1$，$\int_0^1(1-t)|g(t)|\,\mathrm dt>0$。因此
$$
\left|\int_0^1 t g(t)\,\mathrm dt\right|\le\int_0^1 t|g(t)|\,\mathrm dt<\|g\|_1.
$$
零函数也不能取到上界 $1$，所以这里只能取上确界。

最后，取仅有一点的集合 $X=\{x\}$，赋予测度 $\mu(X)=\infty$。它不 $\sigma$ 有限，其 $L^1$ 只有零元，而常函数 $1$ 的 $L^\infty$ 范数为 $1$。右端恒为零，公式不成立。这一反例中，正测度集合找不到有限正测度的可测子集，正是上述下界论证所欠缺的条件。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** 每个指标 $n\ge1$ 唯一地写成 $2^k+j$，其中 $0\le j<2^k$；当 $n\to\infty$ 时 $k\to\infty$。该项为一个长度 $2^{-k}$ 的区间的指示函数，故
$$
\|f_{2^k+j}\|_p=2^{-k/p}\quad(1\le p<\infty).
$$
所以原列按每个有限 $p$ 的范数趋于零。由于每个区间长度为正，$\|f_{2^k+j}\|_\infty=1$，不按 $L^\infty$ 范数趋零。

对任意固定的 $t\in[0,1)$，每一级 $k$ 的半开小区间恰划分全区间，故这一组的函数中恰有一个在 $t$ 处取值 $1$；当 $k\ge1$ 时，还有至少一个在 $t$ 处取值 $0$。每一级的指标都大于此前各级的指标，所以原列在每一点都无限次取到 $1$，也无限次取到 $0$，没有逐点极限。

只取 $n_k=2^k$，对应区间 $[0,2^{-k})$。当 $t>0$ 固定后，充分大的 $k$ 有 $2^{-k}<t$，故该子列在 $t$ 处最终为零；只有点 $0$ 一直取值 $1$。因此它几乎处处收敛到零。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 若题设的逼近成立，给定 $\varepsilon>0$，取有限测度集 $E$ 上有支撑的简单函数 $s$，使 $\|f-s\|_\infty<\varepsilon/2$。由引理 11.2，在某个可测零集之外有 $|f-s|\le\varepsilon/2$。在 $E$ 外又有 $s=0$，所以 $\{|f|>\varepsilon\}$ 包含在 $E$ 与该零集之并中，测度有限。

反之，若这些水平集均有有限测度，给定误差目标 $\varepsilon>0$，取 $E=\{|f|>\varepsilon/2\}$。令 $v=f\mathbf1_E$，则 $\|f-v\|_\infty\le\varepsilon/2$。先把 $v$ 在可测零集 $\{|v|>\|v\|_\infty\}$ 上改成零，使其代表处处有界；再将它在 $E$ 上的有界值域分成有限个直径小于 $\varepsilon/2$ 的区间或矩形，在每块的原像上用常数近似，并在 $E$ 外取零。所得简单函数 $s$ 仍在 $E$ 上有支撑，且 $\|v-s\|_\infty\le\varepsilon/2$，故 $\|f-s\|_\infty\le\varepsilon$。

正整数的计数测度只有有限集才有有限测度。因此条件就是：对每个 $\varepsilon>0$，满足 $|f(n)|>\varepsilon$ 的指标只有有限多个。对有界数列，这等价于 $f(n)\to0$。所以在上确界范数中，有限支撑数列的闭包是趋零数列，而不是所有有界数列。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** 取 $(0,2)$ 上的长度测度，令 $f=\mathbf1_{(0,1)}$、$g=\mathbf1_{[1,2)}$。两者的 $p$ 次积分都是 $1$，但 $(\int |f+g|^p)^{1/p}=2^{1/p}>2$，故这个量不满足三角不等式。

对非负 $a,b$，当 $a>0$ 时写 $t=b/a$。函数 $(1+t)^p-t^p$ 在 $t>0$ 上的导数为 $p[(1+t)^{p-1}-t^{p-1}]\le0$，且 $t=0$ 时值为 $1$，所以 $(a+b)^p\le a^p+b^p$。$a=0$ 时等号成立。用此不等式及标量三角不等式可知所给等价类对加减封闭，并有
$$
d(f,h)\le d(f,g)+d(g,h).
$$
$d$ 有限、对称，且 $d(f,g)=0$ 当且仅当 $f=g$ 几乎处处，所以它确实是度量。

设 $(f_n)$ 是这个度量下的 Cauchy 列，取子列 $(f_{n_k})$ 使 $d(f_{n_{k+1}},f_{n_k})\le2^{-k}$，并记 $v_k=f_{n_{k+1}}-f_{n_k}$。由单调收敛，
$$
\int_X\sum_{k\ge1}|v_k|^p\,\mathrm d\mu\le \sum_{k\ge1}2^{-k}<\infty.
$$
故在一个可测零集之外，$\sum_k|v_k|^p$ 有限。在这些点，$|v_k|\to0$，所以充分靠后的项满足 $|v_k|\le1$，此时 $|v_k|\le|v_k|^p$，可知 $\sum_k|v_k|$ 也有限。令 $f=f_{n_1}+\sum_k v_k$ 在该零集之外成立，并在零集上补零。$f$ 可测，由有限和的次可加性再取极限，得到
$$
|f-f_{n_k}|^p\le\sum_{j\ge k}|v_j|^p\quad\text{几乎处处}.
$$
因此 $d(f,f_{n_k})\le\sum_{j\ge k}2^{-j}\to0$；由 $|f|^p\le |f-f_{n_k}|^p+|f_{n_k}|^p$，可知 $f$ 仍属于所给空间。再用度量三角不等式和原列的 Cauchy 性可推出 $d(f,f_n)\to0$。所以度量完备，即使原来的开方量不是范数。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解。** 积分不受代表的零测改动影响，且至多为 $\mu(X)$。若 $d(f,g)=0$，非负被积函数几乎处处为零，于是 $f=g$ 几乎处处；反过来也成立。对任何非负实数 $a,b$，$\min(1,a+b)\le\min(1,a)+\min(1,b)$：若有一项至少为 $1$，右侧至少为 $1$；否则右侧就是 $a+b$。和通常的三角不等式合用，便得到 $d$ 的三角不等式，对称性由定义给出。

对 $A=\{|f-g|>\varepsilon\}$，有
$$
\min(1,\varepsilon)\mu(A)\le d(f,g).
$$
因此 $d(f_n,f)\to0$ 推出依测度收敛。反过来，在 $A$ 外被积函数至多为 $\varepsilon$，在 $A$ 上至多为 $1$，故
$$
d(f,g)\le\varepsilon\mu(X)+\mu(A).
$$
若 $f_n\xrightarrow{\mu}f$，先用 $\mu(X)<\infty$ 把第一项变小，再令 $n$ 足够大把第二项变小，便得到 $d(f_n,f)\to0$。

若原列为 $d$-Cauchy 列，取子列使 $d(f_{n_{k+1}},f_{n_k})\le 2^{-2k}$。由第一个不等式，
$$
\mu\bigl(\{|f_{n_{k+1}}-f_{n_k}|>2^{-k}\}\bigr)\le 2^{-k}.
$$
临界事件的尾部并的测度至多为 $\sum_{k\ge m}2^{-k}$，故它们的尾部并之交为零集。在这个可测零集之外，相邻差最终逐点不超过 $2^{-k}$，因此 $(f_{n_k})$ 在每一点是标量 Cauchy 列。取逐点极限并在零集上补零，得到可测的有限值函数 $f$。由推论 12.5，$f_{n_k}\xrightarrow{\mu} f$，因而 $d(f_{n_k},f)\to0$。再用原列的 $d$-Cauchy 性与三角不等式，得到 $d(f_n,f)\to0$，即度量完备。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解。** 取 $E=(1-\delta,1]$，其测度为 $\delta$，在补集上 $\sup t^n=(1-\delta)^n$。

反过来，给任意 $\mu(E)\le\delta$ 的可测 $E$，记 $s=\sup([0,1]\setminus E)$。补集有正测度，所以非空。若 $s<1-\delta$，则 $(s,1]\subseteq E$，其长度 $1-s>\delta$，矛盾。故 $s\ge1-\delta$。因为 $t\mapsto t^n$ 连续递增，即使补集没有最大点，$\sup_{t\notin E}t^n$ 仍为 $s^n$，所以它至少为 $(1-\delta)^n$。

所求下确界正是 $(1-\delta)^n$，而选取同一个 $E=(1-\delta,1]$ 对每个 $n$ 都实现它。这给出统一误差随 $n$ 指数下降的具体 Egorov 估计。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解。** 对任何固定的正阈值，超出它的集合都包含于 $(0,n^{-b})$，其长度 $n^{-b}\to0$，所以总有依测度收敛。积分为
$$
\int_0^1 |f_n|\,\mathrm d\mu=n^a n^{-b}=n^{a-b},
$$
故 $L^1$ 收敛到零恰好要求 $a<b$。

当 $a<b$ 时，给定 $\varepsilon>0$，先选 $N$ 使 $n\ge N$ 时整个绝对值积分已小于 $\varepsilon$。然后取 $M$ 至少等于前 $N-1$ 项的所有峰高，这些项的截尾积分都为零。对剩下的项，截尾积分不超过整个绝对值积分，故其上确界至多为 $\varepsilon$；这证明一致可积。

若 $a\ge b$，因 $b>0$，峰高 $n^a$ 趋于无穷。给任何 $M$，取 $n$ 使 $n^a>M$，则在整个支撑区间上都超过阈值，截尾积分为 $n^{a-b}\ge1$。由 (12.1)，这列函数不一致可积。所以一致可积与 $L^1$ 收敛在此都恰对应 $a<b$；临界情形 $a=b$ 虽有统一 $L^1$ 界，却不一致可积。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解。** 由命题 12.7，$\mathcal U,\mathcal V$ 的 $L^1$ 范数分别有共同上界 $C,D$。于是 $\|a u+b v\|_1\le C+D$。给定 $\varepsilon>0$，先为两个函数族各选一个 $\delta$，保证小集上的绝对值积分的上确界各小于 $\varepsilon/2$，再取两者中较小的 $\delta$。由于 $|a u+b v|\le|u|+|v|$，在这样的集合上，新族的积分上确界小于 $\varepsilon$。用命题 12.7 得一致可积。

令 $\overline{\mathcal U}$ 为 $\mathcal U$ 的 $L^1$ 范数闭包。对每个 $w\in\overline{\mathcal U}$，可取 $u_n\in\mathcal U$ 使 $u_n\to w$ 按范数成立，故 $\|w\|_1\le C$。给定 $\varepsilon>0$，选 $\delta>0$，使 $\mu(A)<\delta$ 时 $\sup_{u\in\mathcal U}\int_A|u|<\varepsilon/3$。对任意 $w\in\overline{\mathcal U}$，可选 $u\in\mathcal U$ 使 $\|w-u\|_1<\varepsilon/3$，于是
$$
\int_A |w|\,\mathrm d\mu\le\|w-u\|_1+\int_A|u|\,\mathrm d\mu<2\varepsilon/3.
$$
虽然近似的 $u$ 可随 $w$ 改变，但 $\delta$ 不变，所以上确界仍然小于 $\varepsilon$。再用命题 12.7，即得闭包一致可积。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解。** 先假定 $\{|f_n|^p\}$ 一致可积。由命题 12.7，$\sup_n\int_X|f_n|^p<\infty$，且这些幂函数在小集合上的积分可以统一控制。由命题 12.3 取一条几乎处处收敛到 $f$ 的子列，再用 Fatou 引理得
$$
\int_A |f|^p\,\mathrm d\mu\le \sup_n\int_A|f_n|^p\,\mathrm d\mu
$$
对每个可测集 $A$ 成立。取 $A=X$ 得 $f\in L^p$，也得到 $|f|^p$ 在小集合上的同样控制。令 $A_n=\{|f_n-f|>\eta\}$，则
$$
\|f_n-f\|_p^p\le \eta^p\mu(X)
+2^{p-1}\left(\int_{A_n}|f_n|^p\,\mathrm d\mu+\int_{A_n}|f|^p\,\mathrm d\mu\right).
$$
给定误差，先取 $\eta>0$ 使第一项足够小，再由依测度收敛知 $\mu(A_n)\to0$，使后两项也足够小。故 $\|f_n-f\|_p\to0$。

反过来，若 $f\in L^p$ 且 $f_n\to f$ 按 $L^p$ 范数成立，则由三角不等式，$\sup_n\|f_n\|_p<\infty$。对任意可测 $A$，
$$
\int_A |f_n|^p\,\mathrm d\mu
\le 2^{p-1}\left(\|f_n-f\|_p^p+\int_A|f|^p\,\mathrm d\mu\right).
$$
给定 $\varepsilon>0$，选 $N$ 使 $n\ge N$ 时第一项在乘以 $2^{p-1}$ 后小于 $\varepsilon/3$。再用各个固定的可积函数 $|f|^p,|f_1|^p,\ldots,|f_{N-1}|^p$ 的小集积分控制，选同一个 $\delta>0$，使 $\mu(A)<\delta$ 时这几个积分都小于 $\varepsilon/(3\cdot 2^{p-1})$。按上式，所有 $n$ 的幂积分在这类 $A$ 上的上确界至多为 $2\varepsilon/3$。由命题 12.7，$\{|f_n|^p\}$ 一致可积。

若 $p<q<\infty$ 且 $\sup_n\|f_n\|_q\le C$，在 $\{|f_n|^p>M\}$ 上有 $|f_n|^p\le M^{1-q/p}|f_n|^q$，所以该集合上的 $|f_n|^p$ 积分至多为 $M^{1-q/p}C^q$，一致趋零。若 $q=\infty$ 且 $\sup_n\|f_n\|_\infty\le C$，则 $M\ge C^p$ 时每个截尾集合都是零集，所以截尾积分为零。两种情形都验证了 (12.1)。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解 13.1。** 在 $0$ 处，$\psi_n$ 和 $\mathbf1_{\{0\}}$ 都为 $1$，所以原子在误差的 $p$ 次积分中不贡献任何量。在 $(0,1]$，误差只有 $\psi_n$，且它在 $1/n$ 以外为零，故
$$
\|\psi_n-\mathbf1_{\{0\}}\|_{L^p(\mu)}^p
=\int_0^{1/n}(1-nx)^p\,dx=\frac{1}{n(p+1)}.
$$
所求范数为 $[n(p+1)]^{-1/p}$。若待选函数 $h$ 必须满足 $h(0)=0$，则误差在原点原子的贡献固定是 $1$，故 $\|h-\mathbf1_{\{0\}}\|_{L^p(\mu)}\ge1$；取 $h=0$ 得到等号。这里不能用 Lebesgue 意义下的「单点可忽略」替代对给定 $\mu$ 的判断。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解 13.2。** 级数绝对收敛，因为 $|f(1/j)|\le\|f\|_\infty$ 且 $\sum_{j\ge1}2^{-j}=1$。有限非负测度 $\mu=\sum_{j\ge1}2^{-j}\delta_{1/j}$ 给出所述积分（可逐项用非负积分的单调收敛，再处理实值 $f$ 的正负部）。它就是由定理 13.6 唯一决定的表示测度。

由于每个 $1/j$ 都不是 $0$，$\mu(\{0\})=0$。而 $1/j\in[0,1/n]$ 当且仅当 $j\ge n$，故
$$
\mu([0,1/n])=\sum_{j=n}^\infty 2^{-j}=2^{1-n}.
$$
每个 $1/j$ 都有正的点质量；任一个包含 $0$ 的相对开邻域又一定包含某个 $[0,1/n]$，因而有正质量。除这些点外，其他点都可以选与闭集 $\{0\}\cup\{1/j:j\ge1\}$ 不交的邻域，质量为零。所以支撑正是这闭集；$0$ 在支撑中，却不是原子。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解 13.3。** 对 $f\ge0$，$0\le A(f)\le\|L\|\|f\|_\infty$，正齐次性来自候选函数的缩放。若 $f,g\ge0$，将 $0\le h\le f$ 与 $0\le k\le g$ 的候选相加，得到 $A(f+g)\ge A(f)+A(g)$。反过来，任取 $0\le w\le f+g$，令 $h=\min(w,f)$、$k=w-h$。这两个函数连续，且 $0\le h\le f$、$0\le k\le g$，故 $L(w)\le A(f)+A(g)$。取上确界得等号。

若实连续函数 $v$ 表示为 $v=f-g$，其中 $f,g\ge0$，令 $\widetilde A(v)=A(f)-A(g)$。如果也有 $v=f'-g'$，则 $f+g'=f'+g$，由可加性知两个取值相同。每个 $v$ 都有这种表示（取其正负部）。相加两个这样的表示、或对它们作数乘，即可得 $\widetilde A$ 线性；负数倍时只需交换正负两项。对非负 $f$，$\widetilde A(f)=A(f)\ge0$，又因为 $f$ 本身是 $A(f)$ 的可用候选，$\widetilde A(f)-L(f)\ge0$。所以 $\widetilde A$、$\widetilde A-L$ 均是正线性泛函。

分别用定理 13.6，取相应的有限非负 Borel 测度 $\mu_1,\mu_2$；则 $L$ 由 $\sigma=\mu_1-\mu_2$ 表示。若另有 $\nu_1-\nu_2$ 给出同样读数，把两式重排，$\mu_1+\nu_2$ 与 $\nu_1+\mu_2$ 给出相同的正泛函，由唯一性，它们相等，故两种测度差相同。

最后，可用[第十章引理 10.4](10_radon_nikodym_and_lebesgue_decomposition.md)的 Hahn 分割，取正部区域 $P$ 与负部区域 $N=K\setminus P$。令
$$
|\sigma|(E)=\sigma(E\cap P)-\sigma(E\cap N),\qquad s=\mathbf1_P-\mathbf1_N .
$$
这是有限非负测度。对任意可测划分，绝对值之和不超过这两个正量相加，而按 $P,N$ 划分能达到该上界，所以它就是全变差测度。由定义有 $L(f)=\int f s\,d|\sigma|$，所以 $\|L\|\le|\sigma|(K)$。反过来，由推论 13.3 取连续函数逼近 $s$ 于 $L^1(|\sigma|)$，再把它们截断在 $[-1,1]$ 得 $h_n$。截断不增加相对 $s$ 的逐点误差，故 $h_n\to s$ 于 $L^1(|\sigma|)$，且 $\|h_n\|_\infty\le1$。于是
$$
L(h_n)=\int h_n s\,d|\sigma|\longrightarrow
\int s^2\,d|\sigma|=|\sigma|(K).
$$
这给出反向不等式，证明范数公式。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解 13.4。** 对每个整数 $j\ge1$，取覆盖 $K$ 的有限个半径 $1/j$ 的开球，圆心记为 $x_{j,i}$。令
$$
b_{j,i}(x)=\max\{0,2/j-d(x,x_{j,i})\},\qquad
\theta_{j,i}(x)=\frac{b_{j,i}(x)}{\sum_k b_{j,k}(x)}.
$$
分母处处为正，因为至少有一个圆心离 $x$ 小于 $1/j$；因此权重连续且非负，总和为 $1$。有 $\theta_{j,i}(x)>0$ 时必有 $d(x,x_{j,i})<2/j$，故对 $f\in C(K)$，
$$
\left\|f-\sum_i f(x_{j,i})\theta_{j,i}\right\|_\infty
\le\omega_f(2/j).
$$
由一致连续性，右端趋零。再把每个系数换成充分接近的有理数，因权重总和为 $1$，误差增加量不超过系数误差的最大值。对每个 $j$ 只使用有理系数组合，再对所有 $j$ 取并，就得到可数稠密集 $D$。

枚举 $D$。对其中每个 $g$，数列 $\int g\,d\mu_n$ 有界于 $\|g\|_\infty$。逐个抽数列收敛的子列，再取对角子列 $(n_k)$，得到对每个 $g\in D$ 的积分收敛。对任意连续 $f$ 和 $g\in D$，
$$
\left|\int f\,d\mu_{n_k}-\int f\,d\mu_{n_\ell}\right|
\le 2\|f-g\|_\infty
+\left|\int g\,d\mu_{n_k}-\int g\,d\mu_{n_\ell}\right|.
$$
先选 $g$ 逼近，再令 $k,\ell$ 充分大，知积分对每个 $f$ 都有极限。将其记为 $L(f)$，它是正线性泛函，且常函数 $1$ 的读数是 $1$。定理 13.6 给出有限非负 Borel 表示测度，质量 $L(1)=1$，所以它是所求的概率测度。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解 13.5。** 用有限个以 $x_i\in K$ 为心、半径为 $\delta$ 的开球 $B_i$ 覆盖 $K$。按顺序分配每个点，令 $E_i=B_i\setminus\bigcup_{j<i}B_j$。这些集合为 Borel 集，互不相交，其并为 $K$。取
$$
\nu_\delta=\sum_i\mu(E_i)\,\delta_{x_i}.
$$
它的总质量是 $\mu(K)$，且
$$
\left|\int f\,d\mu-\int f\,d\nu_\delta\right|
\le\sum_i\int_{E_i}|f(x)-f(x_i)|\,d\mu(x)
\le\sum_i\mu(E_i)\omega_f(\delta)
=\mu(K)\omega_f(\delta).
$$
这里划分和点质量的选择与 $f$ 无关，所以同一构造对所有连续函数都给出了估计。

在 $[0,1]$ 上取 $\mu=dx$。设 $S$ 是 $\nu_\delta$ 的有限支撑，则 $\mu(S)=0$、$\nu_\delta(S)=1$。同时 $\mu(K\setminus S)=1$、$\nu_\delta(K\setminus S)=0$。在 $S$ 内，$\mu-\nu_\delta$ 是非正测度；在 $K\setminus S$ 内，它是非负测度。因此全变差为
$$
|\mu-\nu_\delta|(K)=\nu_\delta(S)+\mu(K\setminus S)=2
$$
对每个 $\delta>0$ 都成立。即使所有连续函数的读数趋近，也没有全变差收敛。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解。** 在 $L^1$ 上，范数为 $\|h\|_\infty=2$；取 $f=2\mathbf1_{(0,1/2)}$，则 $\|f\|_1=1$ 且 $\int fh=4(1/2)=2$。在 $L^2$ 上，
$$
\|h\|_2=\sqrt{4/2+1/2}=\sqrt{5/2}.
$$
取 $f=h/\|h\|_2$，它的 $L^2$ 范数为一，积分读数为 $\|h\|_2$。两个范数上界都来自定理 14.2，给出的测试函数分别达到上界。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解。** 有 $\|h\|_2=(\int_0^1 t^2\,\mathrm dt)^{1/2}=1/\sqrt3$。由定理 14.2，这也是泛函范数。选 $f=\sqrt3\,t\,e^{-2\pi i t}$，使 $fh=\sqrt3\,t^2$ 且 $\|f\|_2=1$，故读数为 $1/\sqrt3$。若用 $h/\|h\|_2$，乘积中相位变为 $e^{4\pi it}$，不是同一个相位；积分模严格小于 $\int|fh|$。若三角不等式取等，乘一个单位复数把积分转为非负实数后，非负函数 $|fh|-\operatorname{Re}(e^{i\theta}fh)$ 的积分必为零，迫使该相位几乎处处恒定，这里并非如此。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解。** 若延拓存在，定理 14.2 的密度在 $j$ 处必须等于 $\Lambda(e_j)=j^{-s}$，其中 $e_j$ 是第 $j$ 个单位向量。反之，若该序列属于 $\ell^q$，定理直接给出一个延拓；有限支撑序列在 $\ell^p$ 中稠密，故延拓唯一。对 $1<p<\infty$，$\sum_{j\ge1} j^{-sq}$ 有限当且仅当 $sq>1$（用积分判别），即 $s>1/q$。对 $p=1$，权重只需有界；$s>0$ 时 $j^{-s}\le1$，总有延拓，且范数等于 $1$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解。** 每个 $\varepsilon\in(0,1)$ 都有正测度区间 $(1-\varepsilon,1)$ 使 $t>1-\varepsilon$，所以 $\|h\|_\infty=1$。若 $\|f\|_1=1$，则 $(1-t)|f(t)|$ 在 $\{|f|>0\}$ 上为正，而该集合有正测度，故 $\int(1-t)|f(t)|>0$。因此 $|\int tf|\le\int t|f|<1$。另一方面，$f_n=n\mathbf1_{(1-1/n,1)}$ 的 $L^1$ 范数为一，读数为 $1-1/(2n)$，故可任意接近范数。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解。** 若 $u\in c_0$，序列 $u+a\boldsymbol1$ 的普通极限就是 $a$，故表示中的 $a$ 唯一。极限是线性的，且
$$
|\Lambda_0(u+a\boldsymbol1)|=|a|
=\lim_{j\to\infty}|u_j+a|
\le\|u+a\boldsymbol1\|_\infty.
$$
取 $\boldsymbol1$ 给出等号，所以范数为 $1$。实 Hahn–Banach 定理给出到实 $\ell^\infty$ 的一个保范数延拓 $\Lambda$。若有 $h\in\ell^1$ 表示 $\Lambda$，逐个单位向量 $e_j$ 测试，因 $e_j\in c_0$，得到 $h_j=\Lambda_0(e_j)=0$。于是该权重对 $\boldsymbol1$ 的读数为零，与 $\Lambda(\boldsymbol1)=\Lambda_0(\boldsymbol1)=1$ 矛盾。

</div>


## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1** 事件 $Y=1$ 的概率为 $1/3$，条件下 $X$ 在 $(0,1/3)$ 均匀，条件均值 $1/6$。$Y=0$ 的概率为 $2/3$，此时 $X$ 在 $(1/3,1)$ 均匀，条件均值 $2/3$；区间是否含端点不改变均匀分布。按概率加权得 $(1/3)(1/6)+(2/3)(2/3)=1/2$，与原变量均值一致。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2** 对 Borel 集 $A$，$\delta_y(A)=\mathbf1_A(y)$ 可测，而且对每个 $y$ 是概率。又 $X=Y$，故 $\int_B\delta_y(A)\,\lambda(dy)=\lambda(A\cap B)=\mathbb P(X\in A,Y\in B)$。因此核满足定义。单点事件的概率为零只说明不能用单点的概率比去定义它；条件分布由对全部可测观测集合 $B$ 的积分等式刻画。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3** 对 $0<y<1$，内层积分 $\int_0^y2\,dx=2y$，故 $Y$ 的密度为 $2y\mathbf1_{(0,1)}(y)$。由密度公式，给定 $Y=y$ 时 $X$ 的密度为 $y^{-1}\mathbf1_{(0,y)}(x)$。其均值是 $y/2$，二阶矩 $y^2/3$，所以方差是 $y^2/3-y^2/4=y^2/12$。在 $y=0$ 等零边缘概率处不使用除法。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4** 新核逐个 $y$ 仍是点质量；对固定 $A$ 它是 $\mathbf1_A(y)$ 在可测单点 $1/2$ 处改成 $\mathbf1_A(100)$，因此可测。该单点的 $\lambda$-质量为零，故任意 $B$ 上的积分与原核相同，验证（15.1）。新旧两个版本确实在这个点的概率测度不同；唯一性要求的是在某个共同零集外作为测度一致，不是逐点一致。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5** 若独立，$\mathbb P(X\in A,Y\in B)=\mathbb P_X(A)\lambda(B)$，故常值核 $\kappa(y,A)=\mathbb P_X(A)$ 满足定义。若有某个常值条件核 $\kappa(y,A)=\mu(A)$，取 $B=S$ 先知 $\mu=\mathbb P_X$，再取任意 $B$ 得边缘乘积式，即独立。对任意另一版本，定理 15.2 给一个共同 $\lambda$-零集，在其外所有 Borel 集上的核值均与常值版本一致。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1** 两条件均值均为 $Y$，所以 $\mathbb E X=\mathbb E Z=\mathbb E Y=1/2$。条件独立给 $\mathbb E[XZ\mid Y]=Y^2$，故 $\mathbb E XZ=1/3$ 而协方差为 $1/3-1/4=1/12$。另抽一个与 $Y$ 独立的均匀变量 $U$，取 $X=Z=\mathbf1_{\{U\le Y\}}$。给定 $Y=y$ 的两个边缘都正确，但联合为一的概率为 $y$，不等于 $y^2$ 对 $0<y<1$ 成立，故不是条件独立拼接。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2** 给定 $Y$，两个独立变号分别以概率 $a,b$ 发生；$X,Z$ 不同恰好在只有一个变号时，所以不一致概率 $a(1-b)+(1-a)b$，与 $Y$ 的取值无关。代入 $a=b=1/4$ 得 $3/8$。两端边缘同为公平 Bernoulli；因为可取同值配对，其一阶搬运距离为零，而黏合方案的期望搬运代价是 $3/8$。黏合保住两段原配对，不替第三段做优化。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3** $T$ 在 $(0,1)$ 上均匀。把 $Y$ 密度在两个半轴分别换元 $y=t$ 和 $y=-t$，得到对 $B\subseteq(0,1)$
$$
\mathbb P(Y\in A,T\in B)=\frac12\int_B\big(\mathbf1_A(t)+\mathbf1_A(-t)\big)\,dt.
$$
所以 $Y\mid T=t$ 等权取 $t,-t$。因为 $X\mid Y=y$ 的核为 $\delta_{1+y}$，复合得到等权的 $\delta_{1+t},\delta_{1-t}$，其均值为 $1$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4** 给定 $Y=y$ 时，$X,Z$ 都已固定为 $y$，联合核 $\delta_{(y,y)}=\delta_y\otimes\delta_y$，故条件独立。去掉条件后，$\mathbb P(X=1,Z=1)=\mathbb P(Y=1)=1/2$，而 $\mathbb P(X=1)\mathbb P(Z=1)=1/4$。共享的 $Y$ 在未观测时使两者同走，即便观测到它后两端已无剩余依赖。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5** 对 $\rho$ 的定义取 $Y$ 的事件 $N$，并取 $T$ 的全空间，得 $\int \rho(t,N)\,\mathbb P_T(dt)=\mathbb P_Y(N)=0$。被积函数非负，故 $M=\{t:\rho(t,N)>0\}$ 是同一个 $\mathbb P_T$-零集。对 $t\notin M$，两个被积核在 $N^c$ 对所有 $A$ 同时相同，且 $N$ 不承受 $\rho(t,\cdot)$ 质量。故复合积分对所有 $A$ 同时相等，不需要再按 $A$ 作不可数的例外集合并。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 对 $0<u<1/2$，第一次达到高度 $u$ 的点在斜段上，故 $Q(u)=2u$。在 $1/2\le u<1$ 时，斜段从未达到高度 $1/2$，而 $F(1)=1$，所以 $Q(u)=1$。斜段对应 $Q$ 推前的一份密度 $1/2$，剩余半单位质量都压到 $1$；即 $\mu_F=\tfrac12\lambda|_{[0,1]}+\tfrac12\delta_1$。所以 $(1/2,1]$ 有斜段质量 $1/4$ 与原子 $1/2$，共 $3/4$；$[0,1)$ 不含原子，质量为 $1/2$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 若有这样的测度，随着 $n$ 增大，$(-\infty,1/n]$ 递减到 $(-\infty,0]$。前者每个质量均为 $1$，有限测度的从上连续要求后者质量也是 $1$，与 $F(0)=0$ 矛盾。这一矛盾源自 $0$ 处的右极限，改动 $0$ 以外的单个点无法同时改掉整个右极限和函数值。将 $F(0)$ 改为 $1$ 后，所得正是点质量 $\delta_0$ 的累计函数。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 连续斜段的每段增量为区间长度；当且仅当 $1$ 落在该半开区间里时，再减去 $3$。因此由增量公式与唯一性，$\mu_G=\lambda|_{[0,2]}-3\delta_1$。其中 Lebesgue 部分在 $\{1\}$ 上为零，两部分互相奇异，给出 Jordan 正负分解，所以 $|\mu_G|=\lambda|_{[0,2]}+3\delta_1$。总变差为 $2+3=5$，而 $G(2)=-1$、$G(0)=0$，净增量的绝对值仅为 $1$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 表示式给 $\int h\,d\mu_G=\int_0^2 t^2\,dt-3h(1)=8/3-3=-1/3$。另一项为
$$
\int_0^2 2tG(t)\,dt=\int_0^2 2t^2\,dt-\int_1^2 6t\,dt=16/3-9=-11/3.
$$
相加是 $-4$，等于 $h(2)G(2)-h(0)G(0)=4(-1)-0$。普通导数 $G'$ 几乎处处为 $1$，所以 $\int hG'=8/3$，它漏掉的是跳跃在积分里给出的 $-3h(1)=-3$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 只取端点 $s,t$ 这一分割即得 $|G(t)-G(s)|\le\operatorname{Var}_{[s,t]}G=|\mu_G|((s,t])$。若 $G$ 在这段单调，那么每个分割的增量都同号（可为零），绝对值之和等于净增量的绝对值。反过来，先设 $G(t)-G(s)\ge0$；若存在 $s\le u<v\le t$ 使 $G(v)<G(u)$，则将 $u,v$ 插入分割并去掉重复端点，绝对增量之和等于净增量加两倍所有负增量的绝对值之和，因而严格更大。故等号排除任意下降，$G$ 非降。若净增量非正，对 $-G$ 作同一判断；零净增量时单调只可能是常数。正负增量抵消，正是绝对总量与净量不相等的原因。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** $[G(x)-G(0)]/x=1/\sqrt{x}$ 随 $x\downarrow0$ 无界，所以 $G$ 不是 Lipschitz 函数。但 $f(t)=1/(2\sqrt t)$（$t>0$，在 $0$ 可任意定值）在 $[0,1]$ 可积，且对每个 $x$ 都有 $\int_0^x f(t)dt=\sqrt{x}=G(x)-G(0)$。于是 $f\lambda$ 与 $\mu_G$ 有完全相同的半开区间增量，由唯一性相等。定理 18.4 给出绝对连续性；上述积分就是重建式。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 记 $\sigma_C$ 为 Cantor 分布。三部分的累计增量相加，给 $\mu_G=\lambda|_{[0,1]}+2\sigma_C-3\delta_{3/4}$。后两项分别集中在 Cantor 零集和单点，故它们的和对 $\lambda$ 奇异；两者也互相奇异，因为 $\sigma_C$ 无原子。由定理 18.3，只有第一项影响普通导数：$G'=1$ 几乎处处，故 $\int_0^1G'=1$。但 $G(1)-G(0)=1+2-3=0$；少掉的不是零，而是奇异部分的净质量 $-1$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 绝对连续时重建式给 $G(x)-G(a)=\int_a^x 0\,dt=0$，对包括端点的每个 $x$ 都成立。反例是正文的 $C$：它非降、无原子因而连续，却从 $0$ 走到 $1$。在 Cantor 集的补集上它局部常数，故普通导数为零，而 Cantor 集本身长度为零。被漏掉的是整个奇异无原子的分布 $\sigma_C$，不可能靠在若干点补跳跃找回。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 对 $x\ne0$，原子进入开区间恰当且仅当 $r>|x|$，这时读数为 $1/(2r)$。上确界由 $r$ 从右趋向 $|x|$ 得 $1/(2|x|)$，因为开区间该值不被取到。在 $x=0$，任何 $r>0$ 都包含原子，读数当 $r\downarrow0$ 发散，故 $\mathcal M\sigma(0)=\infty$。对 $\ell>0$，超水平集为 $(-1/(2\ell),1/(2\ell))$，长度为 $1/\ell$。点态极限 (18.2) 对 $x\ne0$ 成立，因为充分小的区间完全避开原子；对 $x=0$ 却不成立。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 积分直接给 $G_n(x)=\min(nx,1)$，所以极限在 $0$ 等于 $0$、在 $(0,1]$ 等于 $1$。每个 $G_n$ 有可积密度，故绝对连续。取 $\varepsilon=1/2$；无论提出什么 $\delta>0$，择 $1/n<\delta$，仅一条 $[0,1/n]$ 上的增量就等于 $1$，反驳共同预算。用代表元 $f_n(t)=n\mathbf1_{(0,1/n)}(t)$，它对每个固定 $t>0$ 终于为零，在 $0$ 也定为零；故积分极限函数得 $0$，而每份原积分都等于 $1$。丢失的质量集中在左端点附近，不能交换极限与积分。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 枚举 $q_j\in[0,1]\cap\mathbb Q$，选开区间 $I_j\ni q_j$，使 $|I_j|<\varepsilon 2^{-j-1}$。取 $K=[0,1]\setminus\bigcup_{j\ge1}I_j$，它在实线中闭且有界，故紧；被删集合长至多 $\sum_j |I_j|<\varepsilon$。$K$ 上全是无理数，所以限制为连续的零函数。在原区间中，有理数和无理数在任一相对邻域中都出现，取值零与一不可能给同一个连续极限。限制到 $K$ 改变了允许的趋近点，并不改写原来区间上的连续性。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 从 $E_n$ 中取紧集 $F_n$，从 $[0,1]\setminus E_n$ 中取紧集 $G_n$，使 $[0,1]\setminus(F_n\cup G_n)$ 的长度小于 $\varepsilon 2^{-n-1}$。这可用内正则性分别做到。令 $K=\bigcap_{n\ge1}(F_n\cup G_n)$，它是紧集，且余量小于 $\varepsilon$。在每个 $F_n\cup G_n$ 中两块都既开又闭，所以每个 $\mathbf1_{E_n}|_K$ 连续。部分和的统一尾误差至多 $\sum_{n>N}2^{-n}=2^{-N}$，故 $f|_K$ 也是连续函数的一致极限。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 取 $g=1$ 在 $[0,1]$ 上；在 $[-\delta,0]$ 上令 $g=1+x/\delta$，在 $[1,1+\delta]$ 上令 $g=1-(x-1)/\delta$，其余取零。误差只在两条坡道上，每条的 $p$ 次幂积分都是 $\int_0^\delta(t/\delta)^p\,dt=\delta/(p+1)$。因此准确的误差为 $(2\delta/(p+1))^{1/p}$。按 (19.1) 只量两条坡道长度，则给出误差 $p$ 次幂至多 $2\delta$；准确积分更小，因为坡道上实际误差不一直等于一。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 对 $0<\delta<1$，有 $\int_0^\delta x^{-2/3}\,dx=3\delta^{1/3}$，所求范数为 $\sqrt3\,\delta^{1/6}$。如取 $0<\delta<1/2$，选择一个连续截断 $\psi_\delta$，在 $[\delta,1-\delta]$ 上为一，在 $[\delta/2,\delta]$ 与 $[1-\delta,1]$ 线性升降，其他地方为零。令 $g_\delta=\psi_\delta f$，它是紧支撑连续函数；误差平方至多 $3\delta^{1/3}+\delta(1-\delta)^{-2/3}\to0$。另一方面，若 $|g|\le M$ 几乎处处，给任意 $B>0$ 都能在一段正长度的近零区间上使 $f>M+B$，从而 $|f-g|>B$ 几乎处处于该区间。故任何本质有界函数都不能给出有限的本质最大误差。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 逐次选 $n_j$ 使 $|\{|f_{n_j}-f|>2^{-j}\}|<2^{-j}$，其中绝对值外的竖线表示长度。坏事件的尾并长度趋零，所以该子列几乎处处收敛。由 Egorov 定理找可测集 $A$，长度损失小于 $\varepsilon/3$，子列在 $A$ 上一致收敛。再选紧集 $K_*\subseteq A$，损失小于 $\varepsilon/3$。把 $f,f_{n_1},f_{n_2},\ldots$ 统一编号为 $g_j$、$j\ge0$，分别用 Lusin 定理找到紧集 $K_j$，使 $g_j|_{K_j}$ 连续且长度损失小于 $\varepsilon 2^{-j-3}$。最后取 $K=K_*\cap\bigcap_{j\ge0}K_j$；长度损失小于 $2\varepsilon/3+\varepsilon/4<\varepsilon$。各函数的限制连续，而一致收敛从 $A$ 保留到它的子集 $K$。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 取 $A=\bigcup_{m\ge1}\bigcap_{j\ge m}A_j$，即最终一直属于 $A_j$ 的点。若 $x$ 不在 $\bigcup_{k\ge n}(A_k\triangle A_{k+1})$ 中，那么它从第 $n$ 项起不再改变成员关系，故 $x\in A$ 当且仅当 $x\in A_n$。因此
$$
\mu(A_n\triangle A)\le\sum_{k\ge n}\mu(A_k\triangle A_{k+1})\le\sum_{k\ge n}2^{-k}=2^{1-n}.
$$
构造无需把最终成员关系未稳定的点另外指定，因为这些点已被每个尾并覆盖，其测度为零。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 对连续 $g$，
$$
\left|n\int_0^{1/n}g(t)\,dt-g(0)\right|
\le\sup_{0\le t\le1/n}|g(t)-g(0)|\longrightarrow0 .
$$
取 $E=\bigcup_{k\ge1}(a_{2k+1},a_{2k}]$ 和 $n_j=1/a_j=2^{2^j}$。当 $j$ 偶且足够大，$(a_{j+1},a_j]$ 整段属于 $E$，故 $\nu_{n_j}(E)\ge1-a_{j+1}/a_j$，而上界为一。若 $j$ 奇，该段完全不属于 $E$（端点不影响积分），于是 $\nu_{n_j}(E)\le a_{j+1}/a_j$。比值 $a_{j+1}/a_j\to0$，两条子列分别趋于一与零。只对连续函数收敛，并不能替换定理里的逐可测集收敛。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 对任意区间 $[a,b]\subseteq[0,1]$，积分为 $[\cos(2\pi na)-\cos(2\pi nb)]/(2\pi n)$，趋于零，所以有限个区间指标的线性组合测试也收敛到零。对任意 $g\in L^\infty([0,1])$，将它视为可积函数，先用上一章的连续函数逼近到任意小 $L^1$ 误差；连续函数在紧区间上一致连续，再用有限区间阶梯函数 $h$ 近似。因此可令 $\|g-h\|_1$ 任意小。由于 $|f_n|\le1$，用 $h$ 替代测试函数的积分误差至多 $\|g-h\|_1$，得到 $\int f_n g\to0$。可是 $|f_n|$ 的 $n$ 个完整周期的积分总和为 $2/\pi$，不趋于零，故不强收敛。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 推论证明中先得 $C=\sup_n\|f_n\|_1<\infty$，并把 (20.2) 应用于 $\nu_n=f_n\mu$。给定 $\varepsilon>0$，取相应的统一 $\delta$。Markov 不等式给 $\mu\{|f_n|>R\}\le C/R$，一旦 $R>C/\delta$，这些集合上的绝对值积分就同时小于 $\varepsilon$。而习题 20.2 中每项 $L^1$ 范数都是一；当 $n>R$，尾集包含整段 $(0,1/n)$，相应的绝对值积分仍为一。仅仅限制总范数没有排除小集合上的集中。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 弱收敛允许对每个可测 $A$ 用 $\mathbf1_A$ 测试，所以 $\nu_n=f_n\mu$ 满足定理 20.2。给定 $\varepsilon>0$，取 $\eta>0$ 足够小，使 $\eta\mu(X)<\varepsilon/3$。再为 (20.2) 以及 $f$ 的积分绝对连续性选同一个 $\delta>0$，使小于 $\delta$ 的集合上的 $\int|f_n|$ 和 $\int|f|$ 分别小于 $\varepsilon/3$。依测度收敛保证充分大的 $n$ 有 $\mu(E_n)<\delta$，其中 $E_n=\{|f_n-f|>\eta\}$。于是
$$
\|f_n-f\|_1
\le\int_{E_n}|f_n|\,d\mu+\int_{E_n}|f|\,d\mu+
    \eta\mu(X)<\varepsilon .
$$
两种收敛各管一件事：依测度让大误差集缩小，弱收敛经 (20.2) 排除了质量集中到这些小集上的情况。

</div>

## 第二十一章

[返回章末习题](21_pettis_measurability_bochner_integral_and_variation.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 两个半区间的积分分别是 $(1/2,0)$ 和 $(-1/2,0)$，其和为零。每点的向量范数为一，因此定理 21.3 给全区间总变差一。将区间按前半、后半分成两块（公共端点任归一边），分割和为两次 $1/2$ 的和，即一，达到这个总变差。若只用整个区间一块，得到的是 $\|0\|=0$，所以确实需要让两个相反方向先分开。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 取 $s_N=\sum_{n=1}^N e_n\mathbf1_{I_n}$。这些简单函数逐点趋近 $f$（端点零集除外），并且 $\int\|f-s_N\|=\sum_{n>N}2^{-n}=2^{-N}$，所以 Bochner 可积。积分是
$$
\lim_{N\to\infty}\sum_{n=1}^N2^{-n}e_n=(2^{-1},2^{-2},\ldots).
$$
其平方范数为 $\sum_{n=1}^\infty4^{-n}=1/3$；另一方面 $\|f\|=1$ 几乎处处，所以 $\int\|f\|=1$。这给了积分范数严格小于范数积分的另一种方式：向量不是反向相消，而是分散在正交方向。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 系数列 $(1/n)$ 属于 $\ell^2$；由 Cauchy–Schwarz，$\sum_{n\ge1}|x_n|/n\le \|x\|_2(\sum_{n\ge1}1/n^2)^{1/2}$，故 $T$ 确有定义且有界线性。先积分得到 $(2^{-n})$，再用 $T$ 得 $\sum_{n\ge1}2^{-n}/n$。反过来，先用 $T$ 则在 $I_n$ 取值 $1/n$，再积分得到同一个级数。将 $\sum_{k\ge0}x^k=(1-x)^{-1}$ 在 $[0,1/2]$ 上逐项积分可知，这个和等于 $-\log(1-1/2)=\log2$。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 对任意连续线性泛函，由 Hilbert 空间表示定理，可写为与某个 $a\in\ell^2([0,1])$ 的内积。$a$ 非零的坐标至多可数：对每个正整数 $n$，绝对值至少 $1/n$ 的坐标只有有限个，否则平方和无界。因此 $t\mapsto\langle e_t,a\rangle$ 在可数集以外为零，是可测的，故 $f$ 弱可测。同时每个 $e_t$ 的范数为一。若 $f$ 强可测，Pettis 判据说几乎处处的 $e_t$ 都落在同一个可分子空间。然而互异 $e_t$ 的距离是 $\sqrt2$，而可分空间中的固定正距离分离集必可数（用可数个小于半个分离距离的球覆盖，每球至多含一个点）。删零集后 Lebesgue 区间依然不可数，因为可数集的测度为零。故 $f$ 不强可测，不是 Bochner 可积函数。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 只在前 $N$ 个区间保留原值并在其余点取零，得到逐点趋近 $f$ 的简单函数列；因此强可测。写 $\ell(x)=\sum_{n\ge1} a_n x_n$，其中 $(a_n)\in\ell^2$。则
$$
\int|\ell(f(t))|\,dt
=\sum_{n=1}^\infty\frac{|a_n|}{n+1}
\le\|(a_n)\|_2\left(\sum_{n=1}^\infty\frac1{(n+1)^2}\right)^{1/2}<\infty.
$$
但 $\|f\|$ 在 $J_n$ 上等于 $n$，故其积分为 $\sum_{n\ge1}1/(n+1)=\infty$。因此每个标量测试都可积不等于向量函数的范数可积。

</div>

## 第二十二章

[返回章末习题](22_hilbert_vector_radon_nikodym_and_l1_counterexample.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 令 $v=(2^{-j})_{j\ge1}\in\ell^2$，则 $h(s)=sv$ 是连续且范数可积的密度，逐坐标积分正给 $m(E)$。$\|v\|=1/\sqrt3$，由变差公式，总变差的密度为 $s/\sqrt3$。全区间上 $\int_0^1s\,ds=1/2$，所以 $m([0,1])=v/2$，其范数为 $1/(2\sqrt3)$。在这个特例中方向恒定且 $s\ge0$，故全区间变差与积分的范数相同。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** $\sum_j j^{-2}<\infty$，所以对每个 $E$ 所定义的坐标列属于 $\ell^2$。对不交的 $E_k$，有限和与并集向量之差的平方范数等于剩余下标上的 $j^{-2}$ 之和；随着剩余集合递减到空，此和趋零，因此范数可数可加。每个单点的 $\mu$ 质量严格正，故唯一的零测集是空集，绝对连续成立。按前 $N$ 个单点与剩余集分割时，变差下界为 $\sum_{j=1}^N1/j$，所以总变差无穷。若 Bochner 密度存在，单点积分强制 $h(j)=2^j e_j/j$，从而范数积分是 $\sum_j 1/j=\infty$，矛盾。这里失败的是有限总变差，不是值域的 Hilbert 结构。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 令 $h(\omega)=m(A_j)/\mu(A_j)$ 当 $\omega\in A_j$，在剩余零集令其为零。以有限多个原子截断得到简单函数，故 $h$ 强可测。其范数积分为
$$
\sum_j\mu(A_j)\left\|\frac{m(A_j)}{\mu(A_j)}\right\|
=\sum_j\|m(A_j)\|\le|m|(\Omega)<\infty.
$$
对可测 $E$，原子的定义说明 $E\cap A_j$ 要么为零测集，要么其补集在原子中为零测集。由绝对连续性，相应的 $m(E\cap A_j)$ 要么为零，要么等于 $m(A_j)$；这恰等于在 $E\cap A_j$ 上积分 $h$ 的值。将它们在范数中加和（余下零集无贡献），得 $m(E)=\int_E h\,d\mu$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 记起初的 $N$ 个区间为 $I_j$，令 $j(s)$ 为含 $s$ 的区间指标。取
$$
f_N(s)(t)=N\,\mathbf1_{I_{j(s)}}(t).
$$
这是以 $L^1$ 为值的简单函数，范数为一。其在集合 $E$ 上积分的值，在 $t\in I_j$ 上恰为 $N\lambda(E\cap I_j)$，这正是 $P_N\mathbf1_E$。将分割加倍，对非分点 $s$，含它的半区间 $J$ 是 $I_{j(s)}$ 的一半。差 $f_{2N}(s)-f_N(s)$ 在 $J$ 上取 $N$、在另一半取 $-N$，故 $L^1$ 范数等于 $N\lambda(I_{j(s)})=1$。对 $s$ 积分仍得一，故这些密度在 $L^1(ds;L^1(dt))$ 不为 Cauchy 列。另一方面，对每个固定连续函数，区间平均随网格细分一致趋于原函数；由连续函数的 $L^1$ 稠密性及 $\|P_N\|\le1$，对每个固定 $L^1$ 向量仍有强收敛。这说明逐个向量上的平滑收敛没有带来所求的 Bochner 密度收敛。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 由有界线性算子与积分交换，$T\circ m$ 的 Bochner 密度是 $Tf$。用变差公式逐集得
$$
|T\circ m|(E)=\int_E\|Tf\|\,d\mu\le\|T\|\int_E\|f\|\,d\mu=\|T\|\,|m|(E).
$$
具体取 $X=\mathbb R^2$ 为欧氏空间、$Y=\mathbb R$、$T(x_1,x_2)=x_1$，取 $f\equiv(0,1)$ 于 Lebesgue 区间。此时 $\|T\|=1$，左侧为零，而右侧对任意正测度 $E$ 等于 $\lambda(E)>0$。这是非零算子消去了密度方向，不是范数估计误差。

</div>
