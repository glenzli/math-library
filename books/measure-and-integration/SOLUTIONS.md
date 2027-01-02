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
即任意偶数子集可测，而可测集中的奇数部分只能为全体奇数或空集。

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
前两个原子的并为 $A$，第一与第三个原子的并为 $B$，四个原子的并为 $X$。由有限可加性，若第一个原子的概率为 $t$，则四个原子的概率依次为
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

任取一列 $A_n\subseteq X$。采用定理 2.9 证明中的不交化构造，令 $D_n=A_n\setminus\bigcup_{k<n}A_k$，其中 $n=1$ 时减去的是空集。各 $D_n$ 两两不交，并和原序列有同一个并集：每个点恰在第一次出现时被保留。由可列可加性以及 $D_n\subseteq A_n$，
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
也由命题 2.7 可测。这个集合等式成立，因为第一项是 $A\cap B$，后一片是 $B\setminus A$。交换 $A$ 和 $B$，仍是同一个 $N$，所以从 $B$ 可测也能推出 $A$ 可测。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 记所求集合为 $L$。一个点属于无穷多个 $A_n$，当且仅当任意尾部指标范围内都存在包含该点的 $A_n$。因此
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

反过来，若 $E$ 不是整对的并，就有某一对 $P_k$ 的一个点在 $E$ 中，另一个点不在。取 $T=P_k$，式 (2.1) 左端为 $1$，右端为 $1+1=2$，因此 $E$ 不可测。特别地，当 $E=\{1\}$ 时，取 $T=P_1$ 得到的正是 $1$ 和 $2$；但取 $T=X$，左端为 $+\infty$，右端为 $1+(+\infty)=+\infty$。仅检验整空间不满足 Carathéodory 判据对任意测试集的要求。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 若 $A$ 可测，取 $M=A$，则 $\mu^*(M\setminus A)=0<\varepsilon$。反过来，对每个 $n\ge 1$，取一个可测集 $M_n\supseteq A$，使 $\mu^*(M_n\setminus A)<1/n$。令 $M=\bigcap_{n=1}^\infty M_n$。定理 2.9 保证可测集族是 $\sigma$ 代数，故由取补和可列并的封闭性，$M$ 可测，且仍包含 $A$。又因为 $M\setminus A\subseteq M_n\setminus A$ 对每个 $n$ 成立，单调性给出
$$
0\le \mu^*(M\setminus A)<1/n\qquad(n\ge 1).
$$
所以 $\mu^*(M\setminus A)=0$。由命题 2.6，$M\setminus A$ 可测；再由命题 2.7 的集合差封闭性，$A=M\setminus(M\setminus A)$ 可测。此处使用的是相对补集的外测度，不需要对两个外测度作差。

改成 $\mu^*(M)\le\mu^*(A)+\varepsilon$ 后，必要性仍成立，但充分性不成立。用练习 2.4 的 $\rho^*$，取 $A=\{1\}$、$M=P_1$。$M$ 可测且包含 $A$，并且 $\rho^*(M)=\rho^*(A)=1$，所以修改后的不等式对每个 $\varepsilon>0$ 都成立。但 $A$ 切开了 $P_1$，不可测。事实上，相对补集 $\{2\}$ 的外测度也是一，并没有因为两个总量相等就变成零。

</div>

<div data-mb-solution="ch02-ex06-answer" data-mb-for="ch02-ex06">

**练习 2.6 解。** 若 $r\ne0$，$T$ 把有界开区间送到有界开区间，长度乘 $|r|$，负的 $r$ 只会交换两端点。把 $A$ 的任一覆盖逐个取像，再对费用取下确界，得 $\lambda^*(T(A))\le |r|\lambda^*(A)$。对 $T(A)$ 用逆映射 $T^{-1}(y)=(y-h)/r$ 作相同估计，得 $\lambda^*(A)\le |r|^{-1}\lambda^*(T(A))$。两条不等式在无穷外测度时也成立，因为两个比例因子均为有限正数。

若 $A$ 可测，对任意测试集 $S\subseteq\mathbb R$，把 $T^{-1}(S)$ 按 $A$ 作可测性分解。取像将两片送到 $S\cap T(A)$ 与 $S\setminus T(A)$，因为 $T$ 是双射。将原 Carathéodory 等式乘 $|r|$，用刚证的外测度等式即得 $T(A)$ 的可测性。反向对 $T^{-1}$ 重复此论证。当 $r=0$，像集为空集或单点 $\{h\}$，外测度均为零。

</div>

<div data-mb-solution="ch02-ex07-answer" data-mb-for="ch02-ex07">

**练习 2.7 解。** 枚举 $[0,1]$ 内的有理数为 $q_j$，$j\ge1$。取以 $q_j$ 为中心且长度 $\varepsilon 2^{-j-1}$ 的开区间 $I_j$，令 $U=\bigcup_j I_j$、$K=[0,1]\setminus U$。$K$ 是闭区间的闭子集，故紧，且不含任何 $q_j$。任意正长度区间含有有理数，故 $K$ 不含这种区间。

由次可加性，$\lambda([0,1]\cap U)\le\lambda(U)\le\sum_j \varepsilon 2^{-j-1}=\varepsilon/2$。$K$ 与 $[0,1]\cap U$ 不交且合起来是 $[0,1]$，所以 $\lambda(K)\ge1-\varepsilon/2>1-\varepsilon$。

</div>

<div data-mb-solution="ch02-ex08-answer" data-mb-for="ch02-ex08">

**练习 2.8 解。** 设 $A$ 是 Borel 集。对任意用有界开区间 $I_j$ 覆盖 $A$ 的可列区间族，有 $\nu(A)\le\sum_j\nu(I_j)=\sum_j\lambda(I_j)$。取下确界得 $\nu(A)\le\lambda^*(A)=\lambda(A)$。

对有界 Borel 集 $A$，取一个有界开区间 $J\supseteq A$。因 $\nu(J)=\lambda(J)<\infty$，可以在 $J$ 内相减，得到
$$
\nu(A)=\nu(J)-\nu(J\setminus A)\ge\lambda(J)-\lambda(J\setminus A)=\lambda(A).
$$
故两种测度在有界 Borel 集上一致。一般的 Borel 集 $A$ 是 $A\cap(-m,m)$ 的递增并，两种测度都从下连续，故在 $A$ 上也一致。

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
若有限值 $f(x)>t$，可取有理数满足 $t<a<f(x)<b$；反之，属于任一这样的开区间即推出 $f(x)>t$。值 $+\infty$ 对应第一项，值 $-\infty$ 不属于右端。因此右端是可测集的可列并，由命题 3.2 得 $f$ 可测。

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

**练习 3.5　解。** 先设 $f$ 可测且 $f(x)\le M$ 对所有 $x\in X$ 成立，其中 $M$ 有限。给定 $\varepsilon>0$，选正整数 $n$，使得 $n>M$ 且 $2^{-n}<\varepsilon$。定理 3.8 所构造的 $s_n$ 是非负简单函数。因为函数值均小于截断高度 $n$，该定理证明中的网格误差估计在每个 $x$ 处均适用，得到 $s_n(x)\le f(x)<s_n(x)+\varepsilon$。

反过来，先用 $\varepsilon=1$ 取一个满足条件的 $s$。它只取有限多个实值，故有有限上界 $C$，于是 $f\le C+1$。再对每个 $n\ge1$ 用 $\varepsilon=1/n$ 取一个非负简单函数 $v_n$。对每个 $x$，
$$
f(x)-1/n\le v_n(x)\le f(x).
$$
所以 $\sup_{n\ge1}v_n(x)=f(x)$：右侧是上界，而任何小于 $f(x)$ 的数在 $1/n$ 小于两者之差时都会被 $v_n(x)$ 超过。这里不要求 $v_n$ 随 $n$ 单调。各 $v_n$ 都非负且可测，故命题 3.6 给出 $f$ 可测。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 三个示性函数涉及的集合都可测。按各点所属的可测集合，得到下列水平集：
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
也可直接使用非负简单函数积分的加法性，无需显式作不交分解。对三个非负简单函数反复使用命题 4.4 的加法公式，再用命题 4.3 的示性函数积分公式，得到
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
这个下界没有有限上限，故积分为 $\infty$。这里 $\lambda(X)=1$，而且 $f$ 在每一点都有限；故有限测度与处处有限的函数值仍不足以保证积分有限。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 任取满足 $u\ge h$ 的非负简单函数 $u$。因为 $h(k)>0$ 对每个 $k$ 都成立，$u$ 的每个取值都是正数。又因为取值只有有限多个，其中有最小值 $a>0$。于是 $a\mathbf{1}_X\le u$，从命题 4.4 的单调性及命题 4.3 的示性函数积分公式得到
$$
\int_X u\,d\nu\ge\int_X a\mathbf{1}_X\,d\nu=a\nu(X)=\infty.
$$
这样的简单函数上界确实存在，例如常值函数 $1$。但它们的积分全是 $\infty$，所以上方下确界为 $\infty$。例题 4.8 所算出的下方上确界却是 $1$。因此，哪怕 $h$ 有界，两种定义也可能给出不同结果。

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
故每个 $B_m$ 都是零测集，$\{u>0\}=\bigcup_m B_m$ 也是零测集。反过来，若 $\{u>0\}$ 零测，则每个不超过 $u$ 的非负简单函数，其正值水平集都在这个零测集内，积分为零。对这些积分取上确界，得到 $\int u\,d\mu=0$。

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

固定 $x\in A$。每个尾部都含有任意大的偶数 $k$，这些项满足 $f_k(x)=1/k$。所有项都非负，因此尾部下确界为 $0$。对 $x\in B$，改取奇数项，同样得到下确界为 $0$。所以每个 $g_n$ 都是零函数，虽然不存在一项 $f_k$ 在任何点取零值。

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

在每个点，将各项平移同一个有限数 $h(x)$，会给每个尾部的下确界加上这个数。因此 $\liminf_n(u_n+h)=u+h$，特别地，$u+h\ge0$。对非负可测函数列 $u_n+h$ 用定理 6.1.1，得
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

若有非负可积函数 $H$ 几乎处处支配每个 $v_n$，则可取所有支配不等式的共同可测零测例外集。由于 $D_n$ 两两不交，其余点上有 $H\ge\sum_{n=1}^m v_n$，对每个正整数 $m$ 都成立。由引理 6.3.2、非负积分单调性和第五章的非负加法，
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

每个 $u_k$ 都可积，因为 $\int|u_k|$ 是所给收敛非负级数的项。由命题 6.2.2，$\int P_m=\sum_{k=1}^m\int u_k$，令 $m\to\infty$ 即得积分公式。同一命题还给出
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
第一式利用了两个计数测度分别为 $2,3$ 的集合，后一式用到了长度分别为 $3/2,1$ 的区间。矩形重叠处两项相加。积空间积分为 $4\cdot(3/2)+3\cdot1=9$。

将被积函数增加 $\mathbf1_{\{1\}\times Y}$ 后，固定 $x=1$ 时增加的截面在 $Y$ 上恒为 $1$，其计数积分为 $\infty$；在其他 $x$ 处增加的截面为零。因此只有 $U_s(1)$ 变为 $\infty$。固定任一 $j$ 时，增加的截面是 $\mathbf1_{\{1\}}$，其长度积分为零，故 $V_s$ 处处不变。由定理 7.2，增加的矩形测度是 $0\cdot\infty=0$，所以积空间积分仍为 $9$。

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
故每个集合 $\{u_E\ge1/n\}$ 都是零测集，其可数并 $\{u_E>0\}$ 也是零测集。反之，若 $u_E=0$ 几乎处处，由引理 6.3.2 在相应可测零测集上将其置零，积分不变，因而积分为零。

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
对这个非负上界用 Tonelli 公式 (8.1)，先在长度为 $1$ 的 $y$ 区间积分，得到它的积积分为 $\int_0^\infty e^{-x}\,dx=1$。这里从有限区间取极限用的是非负函数的单调收敛。因此 $f$ 绝对可积，可以用定理 8.4 换序。对每个 $y\in(0,1)$，$\int_0^\infty e^{-(1+y)x}\,dx=1/(1+y)$，所以所求积分为
$$
\int_0^1\frac{1-2y}{1+y}\,dy
=\int_0^1\left(\frac{3}{1+y}-2\right)dy
=3\log 2-2 .
$$

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 充要条件是：至少一个因子几乎处处为零，或者两个因子都绝对可积。

事实上，$a(x)b(y)$ 积可测。令 $A=\int_X|a|\,d\mu$、$B=\int_Y|b|\,d\nu$。由 Tonelli 公式 (8.1)，只需考察 $x\mapsto\int_Y |a(x)b(y)|\,d\nu(y)$ 的积分。若 $B=0$，则 $b=0$ 在 $Y$ 上几乎处处成立，每条这样的内积分都是零。若 $A=0$，则对几乎所有 $x$ 有 $a(x)=0$，内积分也几乎处处为零，即使 $B=+\infty$。这两种情形下积积分都为零，不必把零与无穷相乘。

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

**练习 8.4 解。** 对每个 $k\ge1$，在行、列编号都属于 $\{2k-1,2k\}$ 的方块内，按两个指标的顺序定义矩阵值
$$
\begin{pmatrix}
1&-1\\
-1&1
\end{pmatrix},
$$
其余位置填零。单点是可测矩形，整个积空间可数，所以任意子集都积可测，所构造的函数也积可测。

每行、每列都恰有一个 $1$ 和一个 $-1$，所以每次内积分都为零，两种迭代积分也都为零。另一方面，对 $f^+$ 和 $f^-$ 来说，每行的积分都等于 $1$。计数测度是 $\sigma$ 有限的，对这两个非负函数用 Tonelli 公式 (8.1)，其积积分都是 $\sum_{n=1}^\infty 1=+\infty$。因此 $f$ 不满足定理 8.4 的绝对可积条件。两个迭代结果恰好相同，并没有为 $f$ 定义一个有符号的积积分。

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

对每个固定的 $x$，只要从纵坐标中删去 $\{x\}$ 就避开了 $\Delta_x$。定理 9.3 允许纵坐标的例外集依赖于 $x$；它没有断言存在一个对所有 $x\in A$ 均成立的全测度集 $B$。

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

**练习 10.1 解。** 由推论 10.7，$\nu=f\mu$，且 $\int_X f\,\mathrm d\mu=\nu(X)<\infty$。因为 $f\mathbf1_{\{f\le M\}}$ 随 $M$ 增大递增到 $f$ 几乎处处（$f$ 几乎处处有限），单调收敛给出 $\int_{\{f>M\}} f\,\mathrm d\mu\to0$。给定 $\varepsilon>0$，选 $M\ge1$ 使截尾积分小于 $\varepsilon/2$，并取 $\delta=\varepsilon/(2M)$。若 $\mu(A)<\delta$，则
$$
\nu(A)=\int_A f\,\mathrm d\mu
\le M\mu(A)+\int_{\{f>M\}} f\,\mathrm d\mu<\varepsilon.
$$
这里只要求 $\nu$ 是有限测度，不要求 $\mu(X)$ 有限。

反例取 $\mu$ 为 $[0,\infty)$ 上的长度测度。令 $f(t)=n$ 当 $t\in[n,n+1)$、$n\ge1$，且令 $f=0$ 在 $[0,1)$ 上。则 $\nu=f\mu\ll\mu$。每段 $[n,n+1)$ 都有有限的 $\nu$ 测度，这些区间及 $[0,1)$ 覆盖全空间，故 $\nu$ 与 $\mu$ 都 $\sigma$ 有限，而 $\nu(X)=\sum_{n\ge1}n=\infty$。取 $A_n=[n,n+1/n)$，则 $\mu(A_n)=1/n\to0$，但 $\nu(A_n)=1$。所以一致的小集控制可能失效。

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

**练习 10.3 解。** 令 $\gamma=\mu\otimes\alpha$，$\theta$ 为以 $f(x)g(y)$ 对 $\gamma$ 加权的测度。两个因子函数各自可测，经坐标投影拉回积空间后，乘积仍为非负可测函数。对可测矩形 $A\times B$，由第七章的 Tonelli 定理，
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
最后一个等式即使 $f(t)=\infty$ 也成立：在该单点上用有限截断值逼近，积分就等于相应截断高度，再由单调收敛取极限。故 $f$ 必处处为零，与 $\nu([0,1])=1$ 矛盾。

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

<div data-mb-solution="ch10-ex06-answer" data-mb-for="ch10-ex06">

**练习 10.6 解。** 取 $P=\{0\}\cup(1/2,1]$、$N=(0,1/2]$。在 $P$ 的可测子集上，连续密度取非负值（点 $0$ 的长度为零），并且可能有正原子。在 $N$ 上，连续密度非正，并且可能有负原子。因此 $P,N$ 给出 Hahn 分割。由定理 10.11，
$$
\kappa^+=(2t-1)^+\lambda+2\delta_0,
\qquad
\kappa^-=(1-2t)^+\lambda+3\delta_{1/2}.
$$
两个连续部分各有质量 $1/4$。例如 $\int_{1/2}^1(2t-1)\,\mathrm dt=1/4$，另一个积分用 $t\mapsto1-t$ 得相同值。因此 $|\kappa|([0,1])=2+3+1/4+1/4=11/2$。

相对于 $\lambda$ 无密度，因为 $\{0\}$ 长度为零，而 $\kappa(\{0\})=2$。相对于 $\mu$ 的密度在 $0,1/2$ 以外等于 $2t-1$，在 $0$ 等于 $2/1$，在 $1/2$ 等于 $-3/2$。对每个可测集用 $\mu$ 积分时，连续项仍为原来的长度积分，两个单点分别给出所需的原子贡献。密度的 $L^1(\mu)$ 范数由连续绝对值积分 $1/2$ 和两个原子的绝对贡献 $2,3$ 相加，恰为 $11/2$。

</div>

<div data-mb-solution="ch10-ex07-answer" data-mb-for="ch10-ex07">

**练习 10.7 解。** 全空间的有符号测度等于交错调和级数的第 $n$ 个部分和。因 $1/j$ 递减到零，交错级数收敛。奇数原子为正，偶数原子为负，按奇偶分割达到总变差，因此 $|\kappa_n|(\mathbb N)=\sum_{j=1}^n1/j\to\infty$。

对每个固定 $j$，单点质量最终稳定在 $(-1)^{j+1}/j$。若有限有符号测度 $\kappa$ 具有这些单点质量，对奇数集合 $A=\bigsqcup_{k\ge1}\{2k-1\}$ 用可列可加性，应有 $\kappa(A)=\sum_{k\ge1}(2k-1)^{-1}$。这串正项的和发散，因为 $(2k-1)^{-1}\ge(2k)^{-1}$。它与 $\kappa(A)$ 为有限实数矛盾。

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

**练习 11.2 解。** Hölder 给出右端不超过 $M=\|f\|_\infty$。若 $M=0$，等式成立。否则任取 $0<a<M$，由引理 11.2，$E=\{|f|>a\}$ 的测度为正。由于 $\mu$ $\sigma$ 有限，存在有限测度的可测集列 $(X_n)$ 覆盖 $X$。若每个 $E\cap X_n$ 都为零集，则其并 $E$ 也为零集，所以存在 $B=E\cap X_n$ 使 $0<\mu(B)<\infty$。取
$$
g=\frac{\overline f}{|f|\,\mu(B)}\quad\text{在 }B\text{ 上},\qquad g=0\quad\text{在 }B\text{ 外}.
$$
则 $\|g\|_1=1$，且 $\int_X fg\,\mathrm d\mu=\mu(B)^{-1}\int_B |f|\,\mathrm d\mu\ge a$。令 $a$ 从下方趋向 $M$，得到所求等式。

对 $f(t)=t$，由靠近 $1$ 的正长度区间可知 $\|f\|_\infty=1$。但 $0<t<1$，故对非零的 $g\in L^1$，$\int_0^1(1-t)|g(t)|\,\mathrm dt>0$。因此
$$
\left|\int_0^1 t g(t)\,\mathrm dt\right|\le\int_0^1 t|g(t)|\,\mathrm dt<\|g\|_1.
$$
零函数也不能取到上界 $1$，因此右端上确界不取到。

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

正整数的计数测度只有有限集才有有限测度。因此条件就是：对每个 $\varepsilon>0$，满足 $|f(n)|>\varepsilon$ 的指标只有有限多个。对有界数列，这等价于 $f(n)\to0$。所以在上确界范数中，有限支撑数列的闭包是趋零数列，严格包含于有界数列空间。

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
因此 $d(f,f_{n_k})\le\sum_{j\ge k}2^{-j}\to0$；由 $|f|^p\le |f-f_{n_k}|^p+|f_{n_k}|^p$，可知 $f$ 仍属于所给空间。再用度量三角不等式和原列的 Cauchy 性可推出 $d(f,f_n)\to0$。所以度量完备，而原拟范数不满足三角不等式。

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
超阈值集合的尾部并的测度至多为 $\sum_{k\ge m}2^{-k}$，故它们的尾部并之交为零集。在这个可测零集之外，相邻差最终逐点不超过 $2^{-k}$，因此 $(f_{n_k})$ 在每一点是标量 Cauchy 列。取逐点极限并在零集上补零，得到可测的有限值函数 $f$。由推论 12.5，$f_{n_k}\xrightarrow{\mu} f$，因而 $d(f_{n_k},f)\to0$。再用原列的 $d$-Cauchy 性与三角不等式，得到 $d(f_n,f)\to0$，即度量完备。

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

当 $a<b$ 时，给定 $\varepsilon>0$，先选 $N$ 使 $n\ge N$ 时整个绝对值积分已小于 $\varepsilon$。然后取 $M$ 至少等于前 $N-1$ 项的全部函数的最大值，这些项的截尾积分都为零。对剩下的项，截尾积分不超过整个绝对值积分，故其上确界至多为 $\varepsilon$；这证明一致可积。

若 $a\ge b$，因 $b>0$，峰高 $n^a$ 趋于无穷。给任何 $M$，取 $n$ 使 $n^a>M$，则在整个支撑区间上都超过阈值，截尾积分为 $n^{a-b}\ge1$。由 (12.1)，这列函数不一致可积。所以一致可积与 $L^1$ 收敛在此都恰对应 $a<b$；临界情形 $a=b$ 虽有统一 $L^1$ 界，却不一致可积。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解。** 由命题 12.7，$\mathcal U,\mathcal V$ 的 $L^1$ 范数分别有共同上界 $C,D$。于是 $\|a u+b v\|_1\le C+D$。给定 $\varepsilon>0$，先为两个函数族各选一个 $\delta$，保证小集上的绝对值积分的上确界各小于 $\varepsilon/2$，再取两者中较小的 $\delta$。由于 $|a u+b v|\le|u|+|v|$，在这样的集合上，新族的积分上确界小于 $\varepsilon$。用命题 12.7 得一致可积。

令 $\overline{\mathcal U}$ 为 $\mathcal U$ 的 $L^1$ 范数闭包。对每个 $w\in\overline{\mathcal U}$，可取 $u_n\in\mathcal U$ 使 $u_n\to w$ 按范数成立，故 $\|w\|_1\le C$。给定 $\varepsilon>0$，选 $\delta>0$，使 $\mu(A)<\delta$ 时 $\sup_{u\in\mathcal U}\int_A|u|<\varepsilon/3$。对任意 $w\in\overline{\mathcal U}$，可选 $u\in\mathcal U$ 使 $\|w-u\|_1<\varepsilon/3$，于是
$$
\int_A |w|\,\mathrm d\mu\le\|w-u\|_1+\int_A|u|\,\mathrm d\mu<2\varepsilon/3.
$$
尽管近似函数 $u$ 可随 $w$ 改变，但 $\delta$ 不变，所以上确界仍然小于 $\varepsilon$。再用命题 12.7，即得闭包一致可积。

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

**解 13.1。** 在 $0$ 处，$\psi_n$ 和 $\mathbf1_{\{0\}}$ 都为 $1$，所以原子在误差的 $p$ 次积分中贡献为零。在 $(0,1]$，误差只有 $\psi_n$，且它在 $1/n$ 以外为零，故
$$
\|\psi_n-\mathbf1_{\{0\}}\|_{L^p(\mu)}^p
=\int_0^{1/n}(1-nx)^p\,dx=\frac{1}{n(p+1)}.
$$
所求范数为 $[n(p+1)]^{-1/p}$。若连续函数 $h$ 必须满足 $h(0)=0$，则误差在原点原子上的贡献为 $1$，故 $\|h-\mathbf1_{\{0\}}\|_{L^p(\mu)}\ge1$；取 $h=0$ 达到等号。单点是否有积分贡献须根据指定的测度 $\mu$ 判断，而非仅根据 Lebesgue 测度。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解 13.2。** 级数绝对收敛，因为 $|f(1/j)|\le\|f\|_\infty$ 且 $\sum_{j\ge1}2^{-j}=1$。有限非负测度 $\mu=\sum_{j\ge1}2^{-j}\delta_{1/j}$ 给出所述积分（可逐项用非负积分的单调收敛，再处理实值 $f$ 的正负部）。它就是由定理 13.6 唯一决定的表示测度。

由于每个 $1/j$ 都不是 $0$，$\mu(\{0\})=0$。而 $1/j\in[0,1/n]$ 当且仅当 $j\ge n$，故
$$
\mu([0,1/n])=\sum_{j=n}^\infty 2^{-j}=2^{1-n}.
$$
每个 $1/j$ 都有正的点质量；任一个包含 $0$ 的相对开邻域又一定包含某个 $[0,1/n]$，因而有正质量。除这些点外，其他点都可以选与闭集 $\{0\}\cup\{1/j:j\ge1\}$ 不交的邻域，质量为零。因此测度支撑为该闭集；$0$ 在支撑中，却不是原子。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解 13.3。** 对 $f\ge0$，$0\le A(f)\le\|L\|\|f\|_\infty$，正齐次性来自候选函数的缩放。若 $f,g\ge0$，将 $0\le h\le f$ 与 $0\le k\le g$ 的候选相加，得到 $A(f+g)\ge A(f)+A(g)$。反过来，任取 $0\le w\le f+g$，令 $h=\min(w,f)$、$k=w-h$。这两个函数连续，且 $0\le h\le f$、$0\le k\le g$，故 $L(w)\le A(f)+A(g)$。取上确界得等号。

若实连续函数 $v$ 表示为 $v=f-g$，其中 $f,g\ge0$，令 $\widetilde A(v)=A(f)-A(g)$。如果也有 $v=f'-g'$，则 $f+g'=f'+g$，由可加性知两个取值相同。每个 $v$ 都有这种表示（取其正负部）。相加两个这样的表示、或对它们作数乘，即可得 $\widetilde A$ 线性；负数倍时只需交换正负两项。对非负 $f$，$\widetilde A(f)=A(f)\ge0$，又因为 $f$ 本身是 $A(f)$ 的候选函数，$\widetilde A(f)-L(f)\ge0$。所以 $\widetilde A$、$\widetilde A-L$ 均是正线性泛函。

分别用定理 13.6，取相应的有限非负 Borel 测度 $\mu_1,\mu_2$；则 $L$ 由 $\sigma=\mu_1-\mu_2$ 表示。若另有 $\nu_1-\nu_2$ 给出相同积分泛函，把两式重排，$\mu_1+\nu_2$ 与 $\nu_1+\mu_2$ 给出相同的正泛函，由唯一性，它们相等，故两种测度差相同。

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
先选 $g$ 逼近，再令 $k,\ell$ 充分大，知积分对每个 $f$ 都有极限。将其记为 $L(f)$，它是正线性泛函，且常函数 $1$ 的泛函值为 $1$。定理 13.6 给出有限非负 Borel 表示测度，质量 $L(1)=1$，所以它是所求的概率测度。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解 13.5。** 用有限个以 $x_i\in K$ 为心、半径为 $\delta$ 的开球 $B_i$ 覆盖 $K$。对有限覆盖作不交化，令 $E_i=B_i\setminus\bigcup_{j<i}B_j$。这些集合为 Borel 集，互不相交，其并为 $K$。取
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
对每个 $\delta>0$ 都成立。即使关于所有连续测试函数的积分收敛，也没有全变差收敛。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解。** 在 $L^1$ 上，范数为 $\|h\|_\infty=2$；取 $f=2\mathbf1_{(0,1/2)}$，则 $\|f\|_1=1$ 且 $\int fh=4(1/2)=2$。在 $L^2$ 上，
$$
\|h\|_2=\sqrt{4/2+1/2}=\sqrt{5/2}.
$$
取 $f=h/\|h\|_2$，它的 $L^2$ 范数为一，积分值为 $\|h\|_2$。两个范数上界都来自定理 14.2，给出的测试函数分别达到上界。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解。** 有 $\|h\|_2=(\int_0^1 t^2\,\mathrm dt)^{1/2}=1/\sqrt3$。由定理 14.2，这也是泛函范数。选 $f=\sqrt3\,t\,e^{-2\pi i t}$，使 $fh=\sqrt3\,t^2$ 且 $\|f\|_2=1$，故积分值为 $1/\sqrt3$。若用 $h/\|h\|_2$，乘积中相位变为 $e^{4\pi it}$，不是同一个相位；积分模严格小于 $\int|fh|$。若三角不等式取等，乘一个单位复数把积分转为非负实数后，非负函数 $|fh|-\operatorname{Re}(e^{i\theta}fh)$ 的积分必为零，迫使该相位几乎处处恒定，这里并非如此。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解。** 若延拓存在，定理 14.2 的密度在 $j$ 处必须等于 $\Lambda(e_j)=j^{-s}$，其中 $e_j$ 是第 $j$ 个单位向量。反之，若该序列属于 $\ell^q$，定理直接给出一个延拓；有限支撑序列在 $\ell^p$ 中稠密，故延拓唯一。对 $1<p<\infty$，$\sum_{j\ge1} j^{-sq}$ 有限当且仅当 $sq>1$（用积分判别），即 $s>1/q$。对 $p=1$，权重只需有界；$s>0$ 时 $j^{-s}\le1$，总有延拓，且范数等于 $1$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解。** 每个 $\varepsilon\in(0,1)$ 都有正测度区间 $(1-\varepsilon,1)$ 使 $t>1-\varepsilon$，所以 $\|h\|_\infty=1$。若 $\|f\|_1=1$，则 $(1-t)|f(t)|$ 在 $\{|f|>0\}$ 上为正，而该集合有正测度，故 $\int(1-t)|f(t)|>0$。因此 $|\int tf|\le\int t|f|<1$。另一方面，$f_n=n\mathbf1_{(1-1/n,1)}$ 的 $L^1$ 范数为一，积分值为 $1-1/(2n)$，故可任意接近范数。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解。** 若 $u\in c_0$，序列 $u+a\boldsymbol1$ 的普通极限就是 $a$，故表示中的 $a$ 唯一。极限是线性的，且
$$
|\Lambda_0(u+a\boldsymbol1)|=|a|
=\lim_{j\to\infty}|u_j+a|
\le\|u+a\boldsymbol1\|_\infty.
$$
取 $\boldsymbol1$ 给出等号，所以范数为 $1$。实 Hahn–Banach 定理给出到实 $\ell^\infty$ 的一个保范数延拓 $\Lambda$。若有 $h\in\ell^1$ 表示 $\Lambda$，逐个单位向量 $e_j$ 测试，因 $e_j\in c_0$，得到 $h_j=\Lambda_0(e_j)=0$。于是该权重在 $\boldsymbol1$ 的读数为零，与 $\Lambda(\boldsymbol1)=\Lambda_0(\boldsymbol1)=1$ 矛盾。

</div>


## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1** 事件 $Y=1$ 的概率为 $1/3$，条件下 $X$ 在 $(0,1/3)$ 均匀，条件均值 $1/6$。$Y=0$ 的概率为 $2/3$，此时 $X$ 在 $(1/3,1)$ 均匀，条件均值 $2/3$；区间是否含端点不改变均匀分布。由全期望公式得 $(1/3)(1/6)+(2/3)(2/3)=1/2$，与原变量均值一致。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2** 对 Borel 集 $A$，$\delta_y(A)=\mathbf1_A(y)$ 可测，而且对每个 $y$ 是概率。又 $X=Y$，故 $\int_B\delta_y(A)\,\lambda(dy)=\lambda(A\cap B)=\mathbb P(X\in A,Y\in B)$。因此核满足定义。单点事件的概率为零只说明不能用该单点的条件概率比定义条件律；条件分布由对全部可测观测集合 $B$ 的积分等式刻画。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3** 对 $0<y<1$，内层积分 $\int_0^y2\,dx=2y$，故 $Y$ 的密度为 $2y\mathbf1_{(0,1)}(y)$。由密度公式，给定 $Y=y$ 时 $X$ 的密度为 $y^{-1}\mathbf1_{(0,y)}(x)$。其均值是 $y/2$，二阶矩 $y^2/3$，所以方差是 $y^2/3-y^2/4=y^2/12$。在 $y=0$ 等边缘密度为零的点，商形式不适用；这里所有单点观测概率均为零，但在 $0<y<1$ 的正边缘密度处仍可使用该密度公式。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4** 新核在每个 $y$ 仍是点质量；对固定 $A$ 它是 $\mathbf1_A(y)$ 在可测单点 $1/2$ 处改成 $\mathbf1_A(100)$，因此可测。该单点的 $\lambda$-质量为零，故任意 $B$ 上的积分与原核相同，验证（15.1）。新旧两个版本确实在这个点的概率测度不同；唯一性要求的是在某个共同零集外作为测度一致，不是逐点一致。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5** 若独立，$\mathbb P(X\in A,Y\in B)=\mathbb P_X(A)\lambda(B)$，故常值核 $\kappa(y,A)=\mathbb P_X(A)$ 满足定义。若有某个常值条件核 $\kappa(y,A)=\mu(A)$，取 $B=S$ 先知 $\mu=\mathbb P_X$，再取任意 $B$ 得边缘乘积式，即独立。对任意另一版本，定理 15.2 给一个共同 $\lambda$-零集，在其外所有 Borel 集上的核值均与常值版本一致。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1** 两条件均值均为 $Y$，所以 $\mathbb E X=\mathbb E Z=\mathbb E Y=1/2$。条件独立给 $\mathbb E[XZ\mid Y]=Y^2$，故 $\mathbb E XZ=1/3$ 而协方差为 $1/3-1/4=1/12$。另取一个与 $Y$ 独立的均匀变量 $U$，取 $X=Z=\mathbf1_{\{U\le Y\}}$。给定 $Y=y$ 的两个边缘都正确，但联合为一的概率为 $y$，不等于 $y^2$ 对 $0<y<1$ 成立，故不是条件独立拼接。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2** 给定 $Y$，两个独立变号分别以概率 $a,b$ 发生；$X,Z$ 不同恰好在只有一个变号时，所以不一致概率 $a(1-b)+(1-a)b$，与 $Y$ 的取值无关。代入 $a=b=1/4$ 得 $3/8$。两端边缘同为公平 Bernoulli；因为可取同值配对，其一阶搬运距离为零，而黏合方案的期望搬运代价是 $3/8$。黏合保持两个指定耦合，不保证端点之间的耦合最优。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3** $T$ 在 $(0,1)$ 上均匀。在 $Y$ 的密度积分中分别对正、负半轴换元 $y=t$ 和 $y=-t$，得到对 $B\subseteq(0,1)$
$$
\mathbb P(Y\in A,T\in B)=\frac12\int_B\big(\mathbf1_A(t)+\mathbf1_A(-t)\big)\,dt.
$$
所以 $Y\mid T=t$ 等权取 $t,-t$。因为 $X\mid Y=y$ 的核为 $\delta_{1+y}$，复合得到等权的 $\delta_{1+t},\delta_{1-t}$，其均值为 $1$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4** 给定 $Y=y$ 时，$X,Z$ 都已固定为 $y$，联合核 $\delta_{(y,y)}=\delta_y\otimes\delta_y$，故条件独立。去掉条件后，$\mathbb P(X=1,Z=1)=\mathbb P(Y=1)=1/2$，而 $\mathbb P(X=1)\mathbb P(Z=1)=1/4$。这说明共同变量 $Y$ 可以造成无条件依赖，即使在给定它之后两变量条件独立。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5** 对 $\rho$ 的定义取 $Y$ 的事件 $N$，并取 $T$ 的全空间，得 $\int \rho(t,N)\,\mathbb P_T(dt)=\mathbb P_Y(N)=0$。被积函数非负，故 $M=\{t:\rho(t,N)>0\}$ 是同一个 $\mathbb P_T$-零集。对 $t\notin M$，两个被积核在 $N^c$ 对所有 $A$ 同时相同，且 $N$ 不具有 $\rho(t,\cdot)$ 质量。故复合积分对所有 $A$ 同时相等，不需要再按 $A$ 作不可数的例外集合并。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 对 $0<u<1/2$，首次达到阈值 $u$ 的点在斜段上，故 $Q(u)=2u$。在 $1/2\le u<1$ 时，斜段从未达到高度 $1/2$，而 $F(1)=1$，所以 $Q(u)=1$。斜段对应 $Q$ 推前的一份密度 $1/2$，剩余半单位质量都压到 $1$；即 $\mu_F=\tfrac12\lambda|_{[0,1]}+\tfrac12\delta_1$。所以 $(1/2,1]$ 有斜段质量 $1/4$ 与原子 $1/2$，共 $3/4$；$[0,1)$ 不含原子，质量为 $1/2$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 若有这样的测度，随着 $n$ 增大，$(-\infty,1/n]$ 递减到 $(-\infty,0]$。前者每个质量均为 $1$，有限测度的从上连续要求后者质量也是 $1$，与 $F(0)=0$ 矛盾。这一矛盾源自 $0$ 处的右极限，改动 $0$ 以外的单点不能改变该点的右极限与函数值不相等这一事实。将 $F(0)$ 改为 $1$ 后，所得正是点质量 $\delta_0$ 的累计函数。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 连续部分在每个区间上的增量为区间长度；当且仅当 $1$ 落在该半开区间里时，再减去 $3$。因此由增量公式与唯一性，$\mu_G=\lambda|_{[0,2]}-3\delta_1$。其中 Lebesgue 部分在 $\{1\}$ 上为零，两部分互相奇异，给出 Jordan 正负分解，所以 $|\mu_G|=\lambda|_{[0,2]}+3\delta_1$。总变差为 $2+3=5$，而 $G(2)=-1$、$G(0)=0$，净增量的绝对值仅为 $1$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 表示式给 $\int h\,d\mu_G=\int_0^2 t^2\,dt-3h(1)=8/3-3=-1/3$。另一项为
$$
\int_0^2 2tG(t)\,dt=\int_0^2 2t^2\,dt-\int_1^2 6t\,dt=16/3-9=-11/3.
$$
相加是 $-4$，等于 $h(2)G(2)-h(0)G(0)=4(-1)-0$。普通导数 $G'$ 几乎处处为 $1$，所以 $\int hG'=8/3$，该积分忽略了跳跃所对应的项 $-3h(1)=-3$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 只取端点 $s,t$ 这一分割即得 $|G(t)-G(s)|\le\operatorname{Var}_{[s,t]}G=|\mu_G|((s,t])$。若 $G$ 在这段单调，那么每个分割的增量都同号（可为零），绝对值之和等于净增量的绝对值。反过来，先设 $G(t)-G(s)\ge0$；若存在 $s\le u<v\le t$ 使 $G(v)<G(u)$，则将 $u,v$ 插入分割并去掉重复端点，绝对增量之和等于净增量加两倍所有负增量的绝对值之和，因而严格更大。故等号排除任意下降，$G$ 非降。若净增量非正，对 $-G$ 作同一判断；零净增量时单调只可能是常数。分割中正负增量同时非零时，绝对增量和严格大于净增量的绝对值。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** $[G(x)-G(0)]/x=1/\sqrt{x}$ 随 $x\downarrow0$ 无界，所以 $G$ 不是 Lipschitz 函数。但 $f(t)=1/(2\sqrt t)$（$t>0$，在 $0$ 可任意定值）在 $[0,1]$ 可积，且对每个 $x$ 都有 $\int_0^x f(t)dt=\sqrt{x}=G(x)-G(0)$。于是 $f\lambda$ 与 $\mu_G$ 有完全相同的半开区间增量，由唯一性相等。定理 18.4 给出绝对连续性；上述积分就是重建式。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 记 $\sigma_C$ 为 Cantor 分布。三部分的累计增量相加，给 $\mu_G=\lambda|_{[0,1]}+2\sigma_C-3\delta_{3/4}$。后两项分别集中在 Cantor 零集和单点，故它们的和对 $\lambda$ 奇异；两者也互相奇异，因为 $\sigma_C$ 无原子。由定理 18.3，只有第一项影响普通导数：$G'=1$ 几乎处处，故 $\int_0^1G'=1$。但 $G(1)-G(0)=1+2-3=0$；二者之差为奇异部分的净质量 $-1$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 绝对连续时重建式给 $G(x)-G(a)=\int_a^x 0\,dt=0$，对包括端点的每个 $x$ 都成立。反例是正文的 $C$：它非降、无原子因而连续，却从 $0$ 走到 $1$。在 Cantor 集的补集上它局部常数，故普通导数为零，而 Cantor 集本身长度为零。普通导数未恢复的是奇异无原子分布 $\sigma_C$，不可能靠在若干点补跳跃找回。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 对 $x\ne0$，原子进入开区间恰当且仅当 $r>|x|$，此时区间平均为 $1/(2r)$。上确界由 $r$ 从右趋向 $|x|$ 得 $1/(2|x|)$，因为开区间该值不被取到。在 $x=0$，任何 $r>0$ 都包含原子，读数当 $r\downarrow0$ 发散，故 $\mathcal M\sigma(0)=\infty$。对 $\ell>0$，超水平集为 $(-1/(2\ell),1/(2\ell))$，长度为 $1/\ell$。点态极限 (18.2) 对 $x\ne0$ 成立，因为充分小的区间完全避开原子；对 $x=0$ 却不成立。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 积分直接给 $G_n(x)=\min(nx,1)$，所以极限在 $0$ 等于 $0$、在 $(0,1]$ 等于 $1$。每个 $G_n$ 有可积密度，故绝对连续。取 $\varepsilon=1/2$；无论提出什么 $\delta>0$，择 $1/n<\delta$，仅一条 $[0,1/n]$ 上的增量就等于 $1$，这与统一的绝对连续性条件矛盾。用代表元 $f_n(t)=n\mathbf1_{(0,1/n)}(t)$，它对每个固定 $t>0$ 终于为零，在 $0$ 也定为零；故积分极限函数得 $0$，而每份原积分都等于 $1$。丢失的质量集中在左端点附近，不能交换极限与积分。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 枚举 $q_j\in[0,1]\cap\mathbb Q$，选开区间 $I_j\ni q_j$，使 $|I_j|<\varepsilon 2^{-j-1}$。取 $K=[0,1]\setminus\bigcup_{j\ge1}I_j$，它在实线中闭且有界，故紧；补集的长度至多 $\sum_j |I_j|<\varepsilon$。$K$ 上全是无理数，所以限制为连续的零函数。在原区间中，有理数和无理数在任一相对邻域中都出现，取值零与一不可能给同一个连续极限。限制到 $K$ 改变了允许的趋近点，并不改写原来区间上的连续性。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 从 $E_n$ 中取紧集 $F_n$，从 $[0,1]\setminus E_n$ 中取紧集 $G_n$，使 $[0,1]\setminus(F_n\cup G_n)$ 的长度小于 $\varepsilon 2^{-n-1}$。这可用内正则性分别做到。令 $K=\bigcap_{n\ge1}(F_n\cup G_n)$，它是紧集，且补集的长度小于 $\varepsilon$。在每个 $F_n\cup G_n$ 中两块都既开又闭，所以每个 $\mathbf1_{E_n}|_K$ 连续。部分和的统一尾误差至多 $\sum_{n>N}2^{-n}=2^{-N}$，故 $f|_K$ 也是连续函数的一致极限。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 令 $g=1$ 于 $[0,1]$；在 $[-\delta,0]$ 上令 $g=1+x/\delta$，在 $[1,1+\delta]$ 上令 $g=1-(x-1)/\delta$，其余取零。误差只在两侧的线性过渡区间上非零，在各过渡区间上误差的 $p$ 次幂积分均为 $\int_0^\delta(t/\delta)^p\,dt=\delta/(p+1)$。故精确误差为 $(2\delta/(p+1))^{1/p}$。相比之下，式 (19.1) 仅依据测度给出误差 $p$ 次幂的上界 $2\delta$；精确积分还计入误差在过渡区间上的线性变化。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 对 $0<\delta<1$，有 $\int_0^\delta x^{-2/3}\,dx=3\delta^{1/3}$，所求范数为 $\sqrt3\,\delta^{1/6}$。如取 $0<\delta<1/2$，选择一个连续截断 $\psi_\delta$，在 $[\delta,1-\delta]$ 上为一，在 $[\delta/2,\delta]$ 与 $[1-\delta,1]$ 线性升降，其他地方为零。令 $g_\delta=\psi_\delta f$，它是紧支撑连续函数；误差平方至多 $3\delta^{1/3}+\delta(1-\delta)^{-2/3}\to0$。另一方面，若 $|g|\le M$ 几乎处处，给任意 $B>0$ 都能在一个邻近零点且长度为正的区间上使 $f>M+B$，从而 $|f-g|>B$ 几乎处处于该区间。故任何本质有界函数都不能给出有限的本质最大误差。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 逐次选 $n_j$ 使 $|\{|f_{n_j}-f|>2^{-j}\}|<2^{-j}$，其中绝对值外的竖线表示长度。误差事件的尾并测度趋于零，所以该子列几乎处处收敛。由 Egorov 定理找可测集 $A$，长度损失小于 $\varepsilon/3$，子列在 $A$ 上一致收敛。再选紧集 $K_*\subseteq A$，损失小于 $\varepsilon/3$。把 $f,f_{n_1},f_{n_2},\ldots$ 统一编号为 $g_j$、$j\ge0$，分别用 Lusin 定理找到紧集 $K_j$，使 $g_j|_{K_j}$ 连续且长度损失小于 $\varepsilon 2^{-j-3}$。最后取 $K=K_*\cap\bigcap_{j\ge0}K_j$；长度损失小于 $2\varepsilon/3+\varepsilon/4<\varepsilon$。各函数的限制连续，而一致收敛从 $A$ 保留到它的子集 $K$。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 取 $A=\bigcup_{m\ge1}\bigcap_{j\ge m}A_j$，即最终一直属于 $A_j$ 的点。若 $x$ 不在 $\bigcup_{k\ge n}(A_k\triangle A_{k+1})$ 中，那么它从第 $n$ 项起保持集合成员关系不变，故 $x\in A$ 当且仅当 $x\in A_n$。因此
$$
\mu(A_n\triangle A)\le\sum_{k\ge n}\mu(A_k\triangle A_{k+1})\le\sum_{k\ge n}2^{-k}=2^{1-n}.
$$
无须另外规定集合成员关系不稳定的点的归属，因为这些点已被每个尾并覆盖，其测度为零。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 对连续 $g$，
$$
\left|n\int_0^{1/n}g(t)\,dt-g(0)\right|
\le\sup_{0\le t\le1/n}|g(t)-g(0)|\longrightarrow0 .
$$
取 $E=\bigcup_{k\ge1}(a_{2k+1},a_{2k}]$ 和 $n_j=1/a_j=2^{2^j}$。当 $j$ 偶且足够大，$(a_{j+1},a_j]$ 整段属于 $E$，故 $\nu_{n_j}(E)\ge1-a_{j+1}/a_j$，而上界为一。若 $j$ 奇，该段完全不属于 $E$（端点不影响积分），于是 $\nu_{n_j}(E)\le a_{j+1}/a_j$。比值 $a_{j+1}/a_j\to0$，两条子列分别趋于一与零。因此关于连续测试函数的积分收敛不能替代逐可测集收敛的假设。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 对任意区间 $[a,b]\subseteq[0,1]$，积分为 $[\cos(2\pi na)-\cos(2\pi nb)]/(2\pi n)$，趋于零，所以有限个区间指标的线性组合测试也收敛到零。对任意 $g\in L^\infty([0,1])$，将它视为可积函数，先用上一章的连续函数逼近到任意小 $L^1$ 误差；连续函数在紧区间上一致连续，再用有限区间阶梯函数 $h$ 近似。因此可令 $\|g-h\|_1$ 任意小。由于 $|f_n|\le1$，用 $h$ 替代测试函数的积分误差至多 $\|g-h\|_1$，得到 $\int f_n g\to0$。另一方面，$|f_n|$ 在 $n$ 个完整周期上的积分为 $2/\pi$，不趋于零，故不强收敛。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 由推论 20.3 的一致有界估计（复值时分实部和虚部）有 $C=\sup_n\|f_n\|_1<\infty$，且 (20.2) 给 $\int_E|f_n|\,d\mu$ 一致绝对连续估计。给定 $\varepsilon>0$，取相应的统一 $\delta$。Markov 不等式给 $\mu\{|f_n|>R\}\le C/R$，一旦 $R>C/\delta$，这些集合上的绝对值积分就同时小于 $\varepsilon$。而习题 20.2 中每项 $L^1$ 范数都是一；当 $n>R$，尾集包含整段 $(0,1/n)$，相应的绝对值积分仍为一。仅仅限制总范数没有排除小集合上的集中。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 弱收敛允许对每个可测 $A$ 用 $\mathbf1_A$ 测试，所以定理 20.2（复值时用于实部和虚部）给 $\int_E|f_n|\,d\mu$ 一致绝对连续估计。给定 $\varepsilon>0$，取 $\eta>0$ 足够小，使 $\eta\mu(X)<\varepsilon/3$。再为 (20.2) 以及 $f$ 的积分绝对连续性选同一个 $\delta>0$，使小于 $\delta$ 的集合上的 $\int|f_n|$ 和 $\int|f|$ 分别小于 $\varepsilon/3$。依测度收敛保证充分大的 $n$ 有 $\mu(E_n)<\delta$，其中 $E_n=\{|f_n-f|>\eta\}$。于是
$$
\|f_n-f\|_1
\le\int_{E_n}|f_n|\,d\mu+\int_{E_n}|f|\,d\mu+
    \eta\mu(X)<\varepsilon .
$$
依测度收敛保证误差超过给定阈值的集合的测度趋于零，而弱收敛结合 (20.2) 保证这些集合上的绝对值积分一致趋于零。

</div>

## 第二十一章

[返回章末习题](21_pettis_measurability_bochner_integral_and_variation.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 两个半区间的积分分别是 $(1/2,0)$ 和 $(-1/2,0)$，其和为零。每点的向量范数为一，因此定理 21.3 给全区间总变差一。将区间按前半、后半分成两块（公共端点任归一边），分割和为两次 $1/2$ 的和，即一，达到这个总变差。若只用整个区间一块，得到的是 $\|0\|=0$，故只取全区间作为一个分割项不能达到总变差。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 取 $s_N=\sum_{n=1}^N e_n\mathbf1_{I_n}$。这些简单函数逐点收敛于 $f$（端点零集除外），并且 $\int\|f-s_N\|=\sum_{n>N}2^{-n}=2^{-N}$，所以 Bochner 可积。积分是
$$
\lim_{N\to\infty}\sum_{n=1}^N2^{-n}e_n=(2^{-1},2^{-2},\ldots).
$$
其平方范数为 $\sum_{n=1}^\infty4^{-n}=1/3$；另一方面 $\|f\|=1$ 几乎处处，所以 $\int\|f\|=1$。该例表明，即使向量函数的非零值分别位于互相正交的方向，积分的范数仍可严格小于范数的积分。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 系数列 $(1/n)$ 属于 $\ell^2$；由 Cauchy–Schwarz，$\sum_{n\ge1}|x_n|/n\le \|x\|_2(\sum_{n\ge1}1/n^2)^{1/2}$，故 $T$ 确有定义且有界线性。先积分得到 $(2^{-n})$，再作用 $T$ 得到 $\sum_{n\ge1}2^{-n}/n$。反过来，先用 $T$ 则在 $I_n$ 取值 $1/n$，再积分得到同一个级数。将 $\sum_{k\ge0}x^k=(1-x)^{-1}$ 在 $[0,1/2]$ 上逐项积分可知，这个和等于 $-\log(1-1/2)=\log2$。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 对任意连续线性泛函，由 Hilbert 空间表示定理，可写为与某个 $a\in\ell^2([0,1])$ 的内积。$a$ 非零的坐标至多可数：对每个正整数 $n$，绝对值至少 $1/n$ 的坐标只有有限个，否则平方和无界。因此 $t\mapsto\langle e_t,a\rangle$ 在可数集以外为零，是可测的，故 $f$ 弱可测。同时每个 $e_t$ 的范数为一。若 $f$ 强可测，由 Pettis 可测性判据可知几乎处处的 $e_t$ 都落在同一个可分子空间。然而互异 $e_t$ 的距离是 $\sqrt2$，而可分空间中的固定正距离分离集必可数（用可数个小于半个分离距离的球覆盖，每球至多含一个点）。删零集后 Lebesgue 区间依然不可数，因为可数集的测度为零。故 $f$ 不强可测，不是 Bochner 可积函数。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 在前 $N$ 个区间保留函数值，其余取零，得到逐点趋近 $f$ 的简单函数列；因此强可测。写 $\ell(x)=\sum_{n\ge1} a_n x_n$，其中 $(a_n)\in\ell^2$。则
$$
\int|\ell(f(t))|\,dt
=\sum_{n=1}^\infty\frac{|a_n|}{n+1}
\le\|(a_n)\|_2\left(\sum_{n=1}^\infty\frac1{(n+1)^2}\right)^{1/2}<\infty.
$$
但 $\|f\|$ 在 $J_n$ 上等于 $n$，故其积分为 $\sum_{n\ge1}1/(n+1)=\infty$。因此各连续线性泛函作用所得标量函数可积，仍不能推出向量函数的范数可积性。

</div>

## 第二十二章

[返回章末习题](22_hilbert_vector_radon_nikodym_and_l1_counterexample.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 令 $v=(2^{-j})_{j\ge1}\in\ell^2$，则 $h(s)=sv$ 是连续且范数可积的密度，逐坐标积分即得 $m(E)$。$\|v\|=1/\sqrt3$，由变差公式，总变差的密度为 $s/\sqrt3$。全区间上 $\int_0^1s\,ds=1/2$，所以 $m([0,1])=v/2$，其范数为 $1/(2\sqrt3)$。在这个特例中方向恒定且 $s\ge0$，故全区间变差与积分的范数相同。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** $\sum_j j^{-2}<\infty$，所以对每个 $E$ 所定义的坐标列属于 $\ell^2$。对不交的 $E_k$，有限和与并集向量之差的平方范数等于剩余下标上的 $j^{-2}$ 之和；随着剩余集合递减到空，此和趋零，因此范数可数可加。每个单点的 $\mu$ 测度严格为正，故唯一的零测集是空集，绝对连续成立。按前 $N$ 个单点与剩余集分割时，变差下界为 $\sum_{j=1}^N1/j$，所以总变差无穷。若 Bochner 密度存在，单点积分强制 $h(j)=2^j e_j/j$，从而范数积分是 $\sum_j 1/j=\infty$，矛盾。这里失败的是有限总变差，不是值域的 Hilbert 结构。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 有限测度空间中两两不交的正测度原子至多可数：每个正阈值以上的原子仅有限个。令 $h(\omega)=m(A_j)/\mu(A_j)$ 当 $\omega\in A_j$，在剩余零集令其为零。以有限个原子为支撑截断得到简单函数，故 $h$ 强可测。其范数积分为
$$
\sum_j\mu(A_j)\left\|\frac{m(A_j)}{\mu(A_j)}\right\|
=\sum_j\|m(A_j)\|\le|m|(\Omega)<\infty.
$$
对可测 $E$，原子的定义说明 $E\cap A_j$ 要么为零测集，要么其补集在原子中为零测集。由绝对连续性，相应的 $m(E\cap A_j)$ 要么为零，要么等于 $m(A_j)$；这恰等于在 $E\cap A_j$ 上积分 $h$ 的值。利用范数意义下的可数可加性求和（余下零集无贡献），得 $m(E)=\int_E h\,d\mu$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 记原分割中的 $N$ 个区间为 $I_j$，令 $j(s)$ 为含 $s$ 的区间指标。取
$$
f_N(s)(t)=N\,\mathbf1_{I_{j(s)}}(t).
$$
这是以 $L^1$ 为值的简单函数，范数为一。其在集合 $E$ 上积分的值，在 $t\in I_j$ 上恰为 $N\lambda(E\cap I_j)$，这正是 $P_N\mathbf1_E$。将分割加倍，对非分点 $s$，含它的半区间 $J$ 是 $I_{j(s)}$ 的一半。差 $f_{2N}(s)-f_N(s)$ 在 $J$ 上取 $N$、在另一半取 $-N$，故 $L^1$ 范数等于 $N\lambda(I_{j(s)})=1$。对 $s$ 积分仍得一，故这些密度在 $L^1(ds;L^1(dt))$ 不为 Cauchy 列。另一方面，对每个固定连续函数，区间平均随网格细分一致趋于原函数；由连续函数的 $L^1$ 稠密性及 $\|P_N\|\le1$，对每个固定 $L^1$ 向量仍有强收敛。因此算子列在各固定向量上的强收敛并不蕴含相应 Bochner 密度列的范数收敛。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 由有界线性算子与积分交换，$T\circ m$ 的 Bochner 密度是 $Tf$。由变差公式，对每个可测集有
$$
|T\circ m|(E)=\int_E\|Tf\|\,d\mu\le\|T\|\int_E\|f\|\,d\mu=\|T\|\,|m|(E).
$$
具体取 $X=\mathbb R^2$ 为欧氏空间、$Y=\mathbb R$、$T(x_1,x_2)=x_1$，取 $f\equiv(0,1)$ 于 Lebesgue 区间。此时 $\|T\|=1$，左侧为零，而右侧对任意正测度 $E$ 等于 $\lambda(E)>0$。非零算子在此将所有密度值映为零，因而变差估计为严格不等式。

</div>

## 第二十三章

[返回章末习题](23_dunford_pettis_weak_compactness_and_uniform_integrability.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解 23.1。** 该函数族由统一的 $L^2$ 范数上界知一致可积，故相对弱紧。它也弱闭。非负性等价于每个 $\int_E f\ge0$：若负集合确有正测度，则其中有一个 $\{f<-1/k\}$ 的测度为正，并在这集合上给负积分。积分总量条件是用有界测试 $1$ 得到的闭条件。二次能量有表示
$$
\int f^2\,\mathrm d\mu
=\sup_{g\in L^\infty(\mu)}\int (2fg-g^2)\,\mathrm d\mu .
$$
任意 $g$ 给的值不超过左边，因为 $2fg-g^2=f^2-(f-g)^2$。取 $g=\max(-R,\min(f,R))$，右式的被积函数非负且逐点单调上升至 $f^2$，故这些测试值趋于左边，即使该上确界为无穷也成立；不要求有一个有界测试取得上确界。右侧每个仿射泛函均为弱连续泛函，所以 $\int f^2\le M$ 是弱闭条件。三个约束的交是弱闭的相对弱紧集，因而弱紧。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解 23.2。** 若 $g$ 在第 $m$ 层每个二进子区间上恒定，$n>m$ 时，该层的每个区间内恰有一半细分区间取正值，另一半取负值，所以 $\int gr_n=0$。一般 $g\in L^\infty(0,1)$ 先在 $L^1$ 中用连续函数逼近，再把连续函数用二进阶梯函数一致逼近；前一步可由本书第十九章的稠密性获得。记这样的阶梯逼近为 $g_m$，则 $|\int(g-g_m)r_n|\le\|g-g_m\|_1$，故 $\int gr_n\to0$。但 $\|r_n\|_1=1$，不能强收敛到零。$|r_n|\le1$ 给一致可积，与弱相对紧、已有弱极限完全相符；该判据未声称强收敛。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解 23.3。** 各 $Jf_n$ 的范数等于 $1$。闭弱星单位球紧，所有尾闭包构成递减的非空紧集族，故有共同点。给定 $0<\delta<1$，只要 $n>1/\delta$ 就有 $Jf_n(\mathbf1_{(0,\delta)})=1$；由测试连续，$T(\mathbf1_{(0,\delta)})=1$。于是 $\nu(E)=T(\mathbf1_E)$ 由线性性可知有限可加，且在所有 $(0,1/m)$ 上为 $1$。这些集合向下递减到空集；有限非负测度若可列可加，必须有从上连续性。这里 $T$ 的非负性也由对任意非负测试取尾闭包得到。因此 $\nu$ 不是可列可加的，也不可能由 $L^1$ 密度表示。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解 23.4。** 相对弱紧给 $L^1$ 有界和共同的小集估计。尾集 $E_N=\{j>N\}$ 有 $\mu(E_N)=2^{-N}$，所以给定 $\varepsilon>0$，可取 $N$ 使 $\sup_f\sum_{j>N}2^{-j}|f(j)|<\varepsilon$。前 $N$ 坐标组成有限维中的有界集，故在加权 $\ell^1$ 范数下全有界。先将超出范围的坐标截断为零，再用该有限维集合的 $\varepsilon$ 网逼近，得到原函数族的有限 $2\varepsilon$ 网。它在完备 $L^1$ 内全有界，故范数闭包紧。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解 23.5。** 有限凸组合保留统一的 $L^1$ 上界和各小测度集上的统一积分上界，皆由三角不等式。对固定 $E$，
$$
\int_E |f|\,\mathrm d\mu
=\sup_{\substack{g\in L^\infty,\ |g|\le1\\g=0\ {\rm a.e.\ on}\ E^c}}\int fg\,\mathrm d\mu .
$$
一边由三角不等式，另一边取 $g=\mathbf1_E\operatorname{sgn}(f)$。右边是一族弱连续线性泛函的上确界，故其下水平集弱闭；取 $E=X$ 也给范数上界的弱闭性。所以原有各积分上界在取弱闭凸包后仍然成立。小集判据得一致可积，再用 Dunford–Pettis 得相对弱紧；它本身弱闭，故实际弱紧。

</div>

## 第二十四章

[返回章末习题](24_superlinear_gauges_and_strict_convex_strong_convergence.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解 24.1。** 在 $(0,1)$ 令 $f(t)=1/[t(\log(1/t))^2]$ 当 $0<t<e^{-2}$，其他地方取零。令 $u=\log(1/t)$，则 $\int f=\int_2^\infty u^{-2}\,\mathrm du=1/2$，所以其单元素族一致可积（截尾积分由支配收敛趋零）。若 $p>1$，
$$
\int f^p=\int_2^\infty e^{(p-1)u}u^{-2p}\,\mathrm du=\infty,
$$
因为被积函数随 $u\to\infty$ 趋于无穷。这说明一致可积性所需的超线性控制函数不必为幂函数。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解 24.2。** 在 $f>R>0$ 的集合上，$\log(1+f)\ge\log(1+R)$，故
$$
\sup_f\int_{\{f>R\}} f\,\mathrm d\mu
\le \frac{C}{\log(1+R)}\longrightarrow0 .
$$
截尾判据与第二十三章给一致可积及相对弱紧。对尖峰 $n\mathbf1_{(0,1/n)}$，因该函数在其支撑区间上恒定，积分恰为 $\log(1+n)$，无统一上界；同一个族的尖峰尾积分对任意截尾高度也能保持为一。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解 24.3。** 去掉平方积分可能无穷的有限项后，$(f_n)$ 的 $L^2$ 范数有界；$f\in L^2$。取 $g_R=\max(-R,\min(f,R))$，有 $g_R\in L^\infty$，且 $g_R\to f$ 于 $L^2$。固定 $R$ 时 $\int (f_n-f)g_R\to0$。剩余部分由 Cauchy–Schwarz 控制为
$$
\left|\int (f_n-f)(f-g_R)\right|
\le(\|f_n\|_2+\|f\|_2)\|f-g_R\|_2 ,
$$
该上界随 $R\to\infty$ 一致趋于零。先取 $n$ 极限再取 $R$，得 $\int f_nf\to\int f^2$。展开 $\|f_n-f\|_2^2=\int f_n^2+\int f^2-2\int f_nf$，各项给出零极限。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解 24.4。** 取 $f_n=1+\tfrac12 r_n$，它取值在 $[1/2,3/2]$ 内。由 $r_n\rightharpoonup0$，$f_n\rightharpoonup1$。因每个 $r_n$ 积分为零且 $f_n$ 非负，$\int|f_n|=1=\int|1|$。但是 $\|f_n-1\|_1=\tfrac12\int|r_n|=1/2$，不趋零。这里所选能量 $G(t)=|t|$ 在 $[1/2,3/2]$ 是仿射的，缺少严格凸性；相应的凸性中点差为零。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解 24.5。** 在 $[-R,R]$，函数 $H(t)=e^t-\tfrac12 e^{-R}t^2$ 的二阶导数为 $e^t-e^{-R}\ge0$，因此凸。对 $H$ 作中点不等式并移项，得
$$
\frac{e^u+e^v}2-e^{(u+v)/2}
\ge\frac{e^{-R}}2\left(\frac{u^2+v^2}2-\frac{(u+v)^2}4\right)
=\frac{e^{-R}}8(u-v)^2.
$$
在 $|f_n|,|f|\le R$ 且 $|f_n-f|\ge\varepsilon$ 的集合上，$D_n$ 至少为 $e^{-R}\varepsilon^2/8$。结合两个尾集的 Markov 估计，
$$
\mu(|f_n-f|\ge\varepsilon)\le
\frac{\|f_n\|_1+\|f\|_1}{R}
+\frac{8e^R}{\varepsilon^2}\int D_n\,\mathrm d\mu .
$$
先固定 $R$，利用中点差的积分趋于零，再令 $R\to\infty$；弱收敛提供范数的共同上界。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** $P_h f=\tfrac12\mathbf1_{[0,2)}$。在 $[0,2)$ 上误差模恒为 $1/2$（忽略端点），故平方积分为 $1/2$。平移两个单位区间的对称差长度为 $2\min\{|y|,1\}$，即 $\|\tau_y f-f\|_2^2$；(25.1) 的第一上界为 $\tfrac12\int_{-2}^2 2\min\{|y|,1\}\,dy=3$，大于 $1/2$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 这些函数是同一单位区间指示函数的平移，范数均为一，且平移差的 $p$ 次方固定为 $2\min\{|y|,1\}$，故一致连续。任意 $R$ 可取 $k>R$，使全部非零函数值位于球外，尾部范数最大值仍是一。若 $k\ne j$，两支撑不交（可忽略端点），所以距离为 $2^{1/p}$，无 Cauchy 子列。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 处于 $[0,1-y_k)$ 的点平移后仍在支撑内，并且格编号恰增一，所以两值相反、差模为二。在 $[-y_k,0)$ 与 $[1-y_k,1)$ 两段则恰有一个值非零、差模为一。故 $\|\tau_{y_k}f_k-f_k\|_p^p=2^p(1-y_k)+2y_k\to2^p$，与 $y_k\to0$ 一起证明一致平移连续性不成立。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 任意度量空间的单元素集都是紧的。但这里对每个 $0<|y|<1$，两个支撑的对称差有正长度，差函数在其上取模一，故 $\|\tau_y f-f\|_\infty=1$。有限 $p$ 时，小测度集上的有界变化对应的积分范数趋零，而本质上确界范数不具有这一性质。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 换元 $z=kx$ 给 $\|f_k\|_p=\|\psi\|_p$，支撑落在 $B(0,1/k)$，所以统一紧支撑。取 $y=3e_1/k$ 后两个支撑不交，平移差的范数为 $2^{1/p}\|\psi\|_p$。平移向量趋零而平移差的范数不趋零，一致平移连续失败，因而不能相对紧。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 每段 $[jh,(j+1)h]$ 的平均是 $(j+\tfrac12)h$，其误差平方积分为 $h^3/12$，求和得 $h^2/12$。时间平移差恒等于 $\rho$ 于长度 $1-\rho$ 的区间，其 $L^2$ 范数平方为 $\rho^2(1-\rho)$，故 (26.5) 给
$$
 \frac{2}{h}\int_0^h\rho^2(1-\rho)\,d\rho
     =\frac{2h^2}{3}-\frac{h^3}{2}\ge\frac{h^2}{12}
 \quad(0<h\le1).
$$

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 逐项乘以 $j$、$1$、$j^{-1}$，分别将 $X,B,Y$ 等距映到整个 $\ell^2$，故三者均完备。嵌入连续且单射，因为 $\|x\|_Y\le\|x\|_B\le\|x\|_X$。在 $X$ 单位球上，$B$ 中尾和满足 $\sum_{j>N}x_j^2\le(N+1)^{-2}\sum_{j>N}j^2x_j^2\le (N+1)^{-2}$；前有限个坐标的投影为有限维有界集，结合有限网和一致尾部估计可得紧嵌入。并且
$$
 \|x\|_B^2=\sum (j x_j)(j^{-1}x_j)\le\|x\|_X\|x\|_Y,
 \qquad
 \sqrt{ab}\le\epsilon a+\frac{b}{4\epsilon}.
$$
第二个不等式由配方得到，所以可取 $C_\epsilon=1/(4\epsilon)$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 在 $Y$ 中写时间差为 $\int_0^\rho v(t+s)\,ds$，对 $L^p(0,T-\rho;Y)$ 用 Minkowski；每个被平移限制的 $v$ 的范数都不超过 $K_p$，结果至多 $\rho K_p$。$p>1$ 时 $\rho=o(\rho^{1/p})$，所以时间导数的 $L^p$ 一致上界给更快的衰减。$p=1$ 时两者阶相同。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 换元 $s=k(t-1/2)$ 得 $\|u'_k\|_1=\|\psi'\|_1$、$\|u_k\|_p=k^{-1/p}\|\psi\|_p$；支撑总在区间内部。对几乎处处的 $t$，$u_k(t)$ 最终为零；若某子列有 $L^\infty$ 强极限，它也在 $L^1$ 收敛到同一个极限，因此极限只能为零。但 $\|u_k\|_\infty=\|\psi\|_\infty>0$，矛盾。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** 常值函数在 $L^p(X)$ 中的范数都为 $T^{1/p}$，时间差及导数都为零，满足两种时间条件。但不同标准基之间的距离为 $\sqrt2$，所以轨道的 $L^p(B)$ 距离恒为 $\sqrt2\,T^{1/p}$，没有 Cauchy 子列。缺的是 $X\hookrightarrow B$ 的紧性：$\ell^2$ 恒等嵌入不紧。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** 对每个 $0<x<1$，$x^j\to0$，故依测度也趋于零。由 Dirac 判据，核为常值 $\delta_0$。若扩展到闭区间，$x=1$ 处原序列恒为一，但单点的 Lebesgue 测度为零；所有弱星测试积分不变，因此几乎处处的核仍由 $\delta_0$ 表示。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 固定 $\psi\in C([0,1])$ 与 $\Phi\in C(S^1)$。将每个网格单元 $[k/j,(k+1)/j]$ 上的 $\psi$ 换成 $\psi(k/j)$，总误差至多 $\|\Phi\|_\infty$ 乘 $\psi$ 在 $1/j$ 尺度的一致连续模量。由变量代换 $t=jx-k$，在每个格子上 $\Phi(u_j)$ 的平均恰为
$$
      \int_0^1\Phi(\cos(2\pi t),\sin(2\pi t))\,dt,
$$
即圆周均匀概率测度的积分值。对格子求和并取极限，再由连续测试在 $L^1$ 的稠密性推广，得到该常值核。圆周均匀分布重心为零，故 $u_j$ 弱趋零；同时 $|u_j|^2\equiv1$，其弱极限为一。核不是点质量，所以不依测度收敛。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** 写 $u(x)=\langle\nu_x,z\rangle$。由重心定义展开平方项得
$$
 \langle\nu_x,|z-u(x)|^2\rangle
               =\langle\nu_x,|z|^2\rangle-|u(x)|^2\ge0 .
$$
题设的积分等式说明这个非负函数积分为零，故几乎处处为零。在这样的 $x$ 处，概率对 $\{z:|z-u(x)|\ge\epsilon\}$ 的质量至多为零方差除以 $\epsilon^2$，所以该概率测度集中于单点 $u(x)$，即为 Dirac。由命题 27.2，序列强收敛，且在每个有限 $L^r$ 中均如此。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** 记第 $k$ 个格子为 $I_{k,j}$。按定义 $\int_{I_{k,j}}u_j=\int_{I_{k,j}}p$。对 $\psi\in C([0,1])$，在每个单元内从测试函数中减去该单元的任意固定点处取值，便有
$$
 \left|\int_0^1 \psi(u_j-p)\right|
  \le \sum_k \operatorname{osc}_{I_{k,j}}\psi
                         \int_{I_{k,j}}|u_j-p|
  \le \max_k\operatorname{osc}_{I_{k,j}}\psi\longrightarrow0.
$$
两函数都在 $[0,1]$ 内，故可利用稠密性将连续测试推广至 $L^1$ 测试。由于 $u_j$ 只取零和一，$\Phi(u_j)=\Phi(0)+(\Phi(1)-\Phi(0))u_j$，其弱星极限于是 $(1-p)\Phi(0)+p\Phi(1)$，即所求核。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 记三个单点的概率质量为 $a_-,a_0,a_+$。重心 $m_1=a_+-a_-$；例如 $\delta_0$ 与 $(\delta_{-1}+\delta_1)/2$ 重心都为零。二阶矩 $m_2=a_++a_-$，配合总质量一得到
$$
                  a_+=\frac{m_2+m_1}{2},\quad
                  a_-=\frac{m_2-m_1}{2},\quad a_0=1-m_2 .
$$
所以若整个序列的一、二阶矩函数均具有确定的弱星极限，则任何产生核的子列的这两个矩都必须相同，因而核只能有一个。也可注意到这个三点集上的任意连续读数都可用次数至多二的多项式精确插值，所以已知这两个矩和常数一便能直接验证全部读数。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1** $|u_j|^q=j^{q/p}$ 只在长度 $1/j$ 的区间上非零，所以积分是 $j^{q/p-1}$，当 $q<p$ 时趋于零。对 $q=p$，积分恒为一且集中在同一列越来越小的支撑集上，故不一致可积。核为 $\delta_0$ 时，有界连续读数及次临界读数的极限为 $\Phi(0)$；这里 $\Phi(z)=|z|^q$，其 $\Phi(0)=0$。对于缺乏一致可积性的 $p$ 阶临界能量，不能用同一论证确定极限。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2** 集中序列的支撑测度为 $j\cdot j^{-2}=j^{-1}$，故序列依测度趋于零；Young 核为 $\delta_0$。对 $\psi\in C([0,1])$，
$$
 \int_0^1 \psi |u_j|^p\,dx
  = j\sum_{k=0}^{j-1}\int_{k/j}^{k/j+1/j^2}\psi(x)\,dx .
$$
在每个子区间以常值代替测试函数，取值为 $\psi(k/j)$，误差总和至多为 $\psi$ 在尺度 $1/j^2$ 的连续模量。主项为 $j^{-1}\sum_k\psi(k/j)$，趋于 $\int_0^1\psi(x)\,dx$。所以 $\mu=dx$、$m_p=0$、$\kappa=dx$。每项的质量都在小集合中，但这些集合均匀散布，极限缺陷因而完全可以绝对连续。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3** 令 $I_j=(1/2,1/2+1/j)$。$u_j$ 与 $v_j$ 只在 $I_j$ 上不同，所以对有界连续 $\Phi$，相应的积分配对之差的绝对值至多 $2\|\Phi\|_\infty\int_{I_j}|\psi|$ 对任意 $\psi\in L^1$ 成立。此量趋零，故 Young 核仍是 $(1-\theta)\delta_0+\theta\delta_1$。在 $I_j$ 上将 $a=j^{1/p}$ 代入平均值定理，
$$
        |(a+v_j)^p-a^p-v_j^p|
                   \le p(a+1)^{p-1}+1 .
$$
乘以 $|I_j|=1/j$ 可知总误差为 $O(j^{-1/p})$，在所有固定有界测试下消失。因 $v_j^p=v_j$，振荡序列对应的能量弱星趋于 $\theta\,dx$，尖峰能量趋于 $\delta_{1/2}$。故 $\mu=\theta\,dx+\delta_{1/2}$，核矩 $m_p=\theta$，缺陷就是 $\delta_{1/2}$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4** 每个 $C_c((0,1))$ 测试都在零点附近为零，所以从某个 $j$ 开始，其积分恒为零。若测度只在开区间里比较，极限就是零。对 $\psi\in C([0,1])$，$j\int_0^{1/j}\psi\,dx\to\psi(0)$，能量极限是闭包边界上的 $\delta_0$。在闭包上选取测试函数可保留集中于边界的能量质量；特别是常数一的测试仍能读出总能量恒为一。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5** 用 $\psi\equiv1$ 测试 (28.3)，得 $\mu(\overline\Omega)=\lim_j\int_\Omega |u_j|^p$；由 $\kappa=\mu-m_p\,dx$ 减去 $\int_\Omega m_p$，即得公式。对正文 27.3 的固定比例条纹 $v_j$，序列一致有界且能量是 $v_j$，故无能量缺陷。可是核为 $(1-\theta)\delta_0+\theta\delta_1$，不是 Dirac；弱极限只能是 $\theta$，而
$$
     \int_0^1 |v_j-\theta|^p
                =\theta(1-\theta)^p+(1-\theta)\theta^p>0
$$
对每个 $j$ 不变，所以没有强 $L^p$ 收敛。该例的强收敛失效源于振荡而非能量集中。

</div>

## 第二十九章

[返回本章](29_orlicz_modular_and_luxemburg_norm.md)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** 令 $q=p/(p-1)$。最大化 $st-t^p/p$ 得 $t=s^{1/(p-1)}$，故 $\Psi(s)=s^q/q$。而 $\rho_\Phi(f/r)=\|f\|_p^p/(p r^p)$，所以 $\|f\|_\Phi=p^{-1/p}\|f\|_p$。由于 $\Phi(2t)=2^p\Phi(t)$，倍增条件成立，核心与全空间相同；也可直接看到，乘固定常数不改变 $p$ 次幂的可积性。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 对 $t>0$，$N$ 函数严格递增（由 $\Phi(t)/t$ 单调不减及严格正性可知），所以逆函数定义良好。因 $\rho_\Phi(1_A/r)=\mu(A)\Phi(1/r)$，使模量等于一的尺度为
$$
                       \|1_A\|_\Phi=\frac1{\Phi^{-1}(1/\mu(A))}.
$$
当 $\mu(A)\to0$，逆函数的自变量趋于无穷，函数值亦趋于无穷，因此指标函数范数趋零。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** (29.2) 给 $\rho_\Phi(f_j/M)\le1$。在超水平集 $|f_j|>R$ 上，$t=|f_j|/M>R/M$，所以
$$
             t\le \frac{R/M}{\Phi(R/M)}\Phi(t),\qquad
             \int_{\{|f_j|>R\}}|f_j|\,d\mu
                      \le \frac{R}{\Phi(R/M)} .
$$
右边随 $R\to\infty$ 趋零。对小集合 $A$，再将积分分成 $|f_j|\le R$ 时的 $R\mu(A)$ 和上述尾项；先选 $R$，再使 $\mu(A)$ 小，得到一致可积。$L^1$ 范数的统一有界性也可从定理 29.1 直接推出。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 直接计算可验证两端的增长率条件，且 $\Phi(0)=0$、正半轴严格为正。对 $t>0$，
$$
 \Phi''(t)=p(p-1)t^{p-2}(1+\log(1+t))
              +\frac{2p t^{p-1}}{1+t}-\frac{t^p}{(1+t)^2}\ge0.
$$
后两项之和的非负性由 $2p(1+t)-t>0$ 得出，故函数在正半轴上凸；在原点右连续，因此在整个闭半轴上仍凸。再由
$1+\log(1+2t)\le1+\log2+\log(1+t)\le(1+\log2)(1+\log(1+t))$，可取 $A=2^p(1+\log2)$。这个界对所有非负 $t$ 都成立。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** $L^1$ 范数直接等于一，而由指标函数公式和齐次性，
$$
                 \|f_j\|_\Phi=\frac{j}{\Phi^{-1}(j)}
                             =\frac{\Phi(t_j)}{t_j},
                          \qquad t_j=\Phi^{-1}(j).
$$
$t_j\to\infty$，故由超线性可知右侧趋于无穷。该函数族的积分范数并未增大，但其积分集中在测度趋于零的集合上，因而任一固定超线性增长函数所诱导的 Luxemburg 范数均趋于无穷。

</div>

## 第三十章

[返回本章](30_orlicz_heart_integral_duals_and_singular_parts.md)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 考虑最大化 $st-e^t+t+1$，导数为 $s+1-e^t$，严格递减，在 $t=\log(1+s)$ 为零；$s=0$ 时最优点为端点 $t=0$。代入得到 $\Psi(s)=(1+s)\log(1+s)-s$。所以 $st=\Phi(t)+\Psi(s)$ 恰在 $s=e^t-1$ 时成立。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 由于 $\Psi'(s)=\log(1+s)$ 且 $\Psi(0)=0$，
$$
       \Psi(2s)=2\int_0^s\log(1+2t)\,dt
                       \le4\int_0^s\log(1+t)\,dt=4\Psi(s).
$$
中间用 $1+2t\le(1+t)^2$。因此互补增长函数 $\Psi$ 满足倍增条件，$E^\Psi=L^\Psi$。该结论并不意味着原增长函数 $\Phi$ 满足倍增条件，两边的稠密性可以不同。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 对 $r>1$，计算各项积分得
$$
            \rho_\Phi(f_0/r)=\frac{1}{1-1/r}-\frac1r-1
                                         =\frac1{r(r-1)} .
$$
若 $r\le1$ 则模量无穷大。以模量等于一求正根，得 $\|f_0\|_\Phi=(1+\sqrt5)/2$。截断差的模量是刚才的值乘 $e^{-M}$，故
$$
                     \|(f_0-M)_+\|_\Phi=
                           \frac{1+\sqrt{1+4e^{-M}}}{2}\longrightarrow1 .
$$
该极限给出距离上界一，而任意有界函数的减法均不改变模量有限的临界尺度一，故得到反向估计。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 所有 $\min(f_0,M)$ 都有界，因而在核心中，延拓的读数为零；在 $f_0$ 的读数为一。截断逐点单调趋于 $f_0$，但该泛函不是对一个可数可加密度的非负积分，截断列也不在 Luxemburg 范数下收敛。单调收敛定理针对测度积分，并不保证任意连续线性泛函保持逐点单调极限。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 若 $\|f\|_\Phi\le1$，由 (29.2) 和 Jensen 不等式，
$\Phi(\int|f|\,d\mu)\le\int\Phi(|f|)\,d\mu\le1$，故
$|\Lambda(f)|\le\int|f|\,d\mu\le\Phi^{-1}(1)$。常数函数 $f=\Phi^{-1}(1)$ 有模量一，且属于核心，在两空间的单位球上同时取等。所以两个泛函范数都等于 $\Phi^{-1}(1)$。这也表明广义 Hölder 不等式的常数二仅给出一般估计，并非每个具体泛函范数的精确值。

</div>

## 第三十一章

[返回本章](31_decreasing_rearrangement_and_lorentz_spaces.md)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 因为分布使用严格超水平集，得到
$$
 d_f(a)=\begin{cases}
 4,&0\le a<2,\\
 1,&2\le a<4,\\
 0,&a\ge4.
 \end{cases}
$$
按重排的广义反函数定义，
$$
 f^*(t)=\begin{cases}
 4,&0<t<1,\\
 2,&1\le t<4,\\
 0,&t\ge4.
 \end{cases}
$$
按两个非零取值集合分别积分，$\int |f|^2=4^2\cdot1+2^2\cdot3=28$。重排积分同样是 $\int_0^1 16\,dt+\int_1^4 4\,dt=16+12=28$。若用层饼公式，则 $\int_0^2 8a\,da+\int_2^4 2a\,da=16+12=28$，三种计算一致。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** 初始两个函数支撑不相交，所以 $fg=0$ 几乎处处，左端积分为零。重排后 $f^*=\mathbf1_{(0,1)}$、$g^*=2\mathbf1_{(0,1)}$（端点的取值无关积分），所以
$$
 \int_0^\infty f^*(t)g^*(t)\,dt=2.
$$
将 $g$ 的支撑改为与 $f$ 的支撑重合后，它的分布函数与重排都不改变，但原乘积积分也成为二，于是重排不等式取等。由此可见，等测函数可以具有相同的分布与重排，却因为原来的相对空间位置不同而有不一样的乘积积分。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 两个原子的权重记为 $w_1,w_2\in[0,1]$，则权重积分约束为 $2w_1+w_2\le t$；目标积分为 $6w_1+w_2$。其重排为前三个测度单位上的台阶函数：$(0,2)$ 上值三，$(2,3)$ 上值一。因而根据定理 31.3，
$$
 F_f(1)=3,\qquad F_f(5/2)=6+\frac12=\frac{13}{2}.
$$
这两个值分别由 $(w_1,w_2)=(1/2,0)$ 与 $(1,1/2)$ 达到。若权重只允许取零或一，预算 $t=1$ 时只能取第二个原子，其积分为一；预算 $t=5/2$ 时不能同时取两个原子，最大是单取第一个原子，积分为六。因此允许非整数权重后，可用权重积分表示原子的部分测度，而不受原子整取限制。它使最大积分公式同时适用于含原子的测度空间。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 示性函数的递减重排在 $(0,m)$ 上为一，之外为零。所以当 $q<\infty$，
$$
 (\|\mathbf1_E\|_{p,q}^*)^q
 =\int_0^m t^{q/p}\frac{dt}{t}
 =\frac{p}{q}m^{q/p},
 \qquad
 \|\mathbf1_E\|_{p,q}^*=(p/q)^{1/q}m^{1/p}.
$$
当 $q=\infty$，上确界为 $\sup_{0<t<m}t^{1/p}=m^{1/p}$。当 $q=p$ 时有限 $q$ 的系数为一，所以 $\|\mathbf1_E\|_{p,p}^*=m^{1/p}=\|\mathbf1_E\|_p$。在其他有限 $q$ 下，此归一化因子一般不为一。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 这里选择截断位置 $x_0=e^{-1-2p\gamma}=e^{-3}$，函数在非零区间上递减且其重排与原函数一致。于是
$$
 t^{1/2}f^*(t)=\bigl(\log(1/t)\bigr)^{-1/2}\quad(0<t<x_0),
$$
在其余位置为零。换元 $s=\log(1/t)$，则有限 $q$ 时的 Lorentz 积分为
$$
 \int_3^\infty s^{-q/2}\,ds.
$$
它在 $q/2>1$（即 $q>2$）时有限，$q=2$ 时对数发散，$q<2$ 时同样发散。而 $q=\infty$ 时只需取上确界 $3^{-1/2}$，显然有限。所以属于全部 $L^{2,q}$（$2<q\le\infty$），不属于 $L^{2,q}$（$1\le q\le2$）。特别 $L^{2,2}=L^2$，故该函数不平方可积。

</div>

## 第三十二章

[返回本章](32_k_functional_and_real_interpolation_of_lorentz_spaces.md)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** 若 $0<t\le1$，则
$$
 f^{**}(t)=\frac1t\int_0^t s^{-1/p}\,ds
 =p't^{-1/p}.
$$
若 $t\ge1$，则 $F_f(t)=\int_0^1 s^{-1/p}\,ds=p'$，故 $f^{**}(t)=p'/t$。因此
$$
 t^{1/p}f^{**}(t)=
 \begin{cases}
 p',&0<t\le1,\\
 p' t^{1/p-1},&t\ge1.
 \end{cases}
$$
由于 $1/p-1<0$，其上确界为 $p'$。递减重排的相应上确界为一，所以 $\|f\|_{p,\infty}^{**}=p'\|f\|_{p,\infty}^*$。这给出弱空间中等价范数常数的取等例，说明该普适上界中的 $p'$ 是锐常数。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** 根据前一章得到的重排，累积重排积分为
$$
 K(t,f)=F_f(t)=
 \begin{cases}
 4t,&0<t\le1,\\
 4+2(t-1),&1<t\le4,\\
 10,&t>4.
 \end{cases}
$$
故 $K(1/2,f)=2$、$K(2,f)=6$、$K(5,f)=10$。第一种情况可用截断阈值四，即把全部函数放到有界部分，代价 $(1/2)\cdot4=2$。第二种分解取阈值二：值四的集合上可积分部分为二，积分为二；有界部分的范数为二，其代价为 $2\cdot2=4$；合起来为六。最后一种取阈值零，全部放在积分部分，此时总代价为全部积分十。三者均达到最小切分代价。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 若 $m=0$，两个量均为零；若 $m=\infty$，两个重排在正半轴上恒为一，两个量皆为无穷。设 $0<m<\infty$，此时平均重排取值为一（$t\le m$），而 $t>m$ 时为 $m/t$。因此当 $q<\infty$，
$$
 \begin{aligned}
 (\|\mathbf1_E\|_{p,q}^{**})^q
 &=\int_0^m t^{q/p}\,\frac{dt}{t}
       +m^q\int_m^\infty t^{-q/p'}\,\frac{dt}{t}\\
 &=\frac pq m^{q/p}+\frac{p'}q m^{q/p}
 =\frac{p+p'}q m^{q/p}.
 \end{aligned}
$$
故 $\|\mathbf1_E\|_{p,q}^{**}=((p+p')/q)^{1/q}m^{1/p}$，而前章递减重排量为 $(p/q)^{1/q}m^{1/p}$。若 $q=\infty$，两种表达式在 $t=m$ 附近取得同一上确界 $m^{1/p}$。当有限 $q=p$ 时，平均重排范数是 $(1+p'/p)^{1/p}m^{1/p}=(p')^{1/p}m^{1/p}$，一般不等于 $L^p$ 范数，但与其等价。二者定义的是同一函数空间上的等价范数。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 主指数 $p=3$ 给 $1-\theta=1/3$，所以 $\theta=2/3$。端点算子界的实插值组合为
$$
 M_0^{1-\theta}M_1^\theta
   =2^{1/3}8^{2/3}=4\sqrt[3]2.
$$
因此对 $1\le q\le\infty$ 均有 $\|Tf\|_{3,q}^{**}\le4\sqrt[3]2\,\|f\|_{3,q}^{**}$。而 $p'=3/2$，将平均重排范数换成前章重排量后，可直接得到充分界 $\|Tf\|_{3,q}^*\le6\sqrt[3]2\,\|f\|_{3,q}^*$。所得充分上界未必是具体算子的锐常数，但仅由给定的两个端点界即可推出。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** $f$ 本身在 $(0,1)$ 上递减且非负，此后为零；它与自身的重排相同。定理 32.3 给
$$
 K(s,f)=\begin{cases}
 s^{1-\gamma}/(1-\gamma),&0<s\le1,\\
 1/(1-\gamma),&s\ge1.
 \end{cases}
$$
当 $\theta=1-\gamma$ 时，$s^{-\theta}K(s,f)$ 在 $(0,1)$ 上为正的常数 $1/(1-\gamma)$，而在 $s\ge1$ 时以 $s^{-(1-\gamma)}$ 衰减。因此有限 $q$ 的积分在零附近含常数乘 $\int_0^1 ds/s$，因此发散；$q=\infty$ 时整个上确界为 $1/(1-\gamma)$，有限。对应 Lorentz 主指数为 $1/p=1-\theta=\gamma$，故 $t^{1/p}f^*(t)=1$ 在 $(0,1)$ 上成立，不是任何有限 $q$ 的 $L^q(dt/t)$ 函数，却是有界函数。这与实插值所得结论一致。

</div>

## 第三十三章

[返回本章](33_lorentz_holder_products_and_endpoint_pairings.md)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 该函数已经递减，其重排在 $(0,1)$ 上就是 $t^{-1/3}$，所以 $\|f\|_{3,\infty}^*=1$。当 $0<m\le1$，
$$
 \int_0^m |f(x)|^2\,dx
 =\int_0^m x^{-2/3}\,dx=3m^{1/3},
 \qquad
 \int_0^m |f(x)|\,dx
 =\frac32m^{2/3}.
$$
定理 33.1 在 $p=3,r=2$ 时的系数为 $3/(3-2)=3$，在 $r=1$ 时为 $3/(3-1)=3/2$。代入弱范数一与集合长度 $m$，恰得这两个精确积分。故相应的两个局部积分界均达到等号。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** 从重排定义，$\|x^{-1/2}\|_{2,\infty}^*=1$。单位区间上的常数函数 $g=1$ 有 $\|g\|_{2,1}^*=\int_0^1 t^{1/2}\,dt/t=2$。故定理 33.3 给
$$
 \int_0^1 |fg|\,dx\le1\cdot2=2.
$$
直接积分 $\int_0^1 x^{-1/2}dx=2$，恰达到该界。普通 Hölder 的 $L^2$ 条件不能用于这一例子，因为 $\int_0^1 |f|^2dx=\int_0^1dx/x=\infty$。另一方面，弱 $L^2$ 与 $L^{2,1}$ 的端点配对仍然给出了有限且精确的乘积积分。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 这里 $p'=2$、$\gamma=3/4$ 给 $t_0=e^{-1-2(2)(3/4)}=e^{-4}$。故
$$
 \|g\|_2^2=\int_0^{e^{-4}} t^{-1}(\log(1/t))^{-3/2}dt
 =\int_4^\infty s^{-3/2}ds=1 .
$$
然而
$$
 \int_0^1f(t)g(t)\,dt=\int_4^\infty s^{-3/4}ds=\infty.
$$
又由于 $g$ 递减并截断，$L^{2,1}$ 的量恰是
$$
 \|g\|_{2,1}^*=\int_0^{e^{-4}}(\log(1/t))^{-3/4}\frac{dt}{t}
               =\int_4^\infty s^{-3/4}ds=\infty.
$$
所以 $g\in L^2$ 而不在 $L^{2,1}$ 中；该构造说明普通共轭 Lebesgue 空间条件不足，并与定理 33.3 的较强端点条件一致。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 有 $1/r=1/4+1/6=5/12$，所以 $r=12/5>1$。又 $1/q=1/2+1/\infty=1/2$，故 $q=2$。使估计常数最小的重排参数比例分别为 $r/p_1=(12/5)/4=3/5$ 和 $r/p_2=(12/5)/6=2/5$。因此乘积属于 $L^{12/5,2}$，且
$$
 \|fg\|_{12/5,2}^*
 \le (5/3)^{1/4}(5/2)^{1/6}
             \|f\|_{4,2}^*\|g\|_{6,\infty}^* .
$$
常数来自按这两个比例分别选取两个因子的重排参数，并使用 $dt/t$ 上的一次 Hölder 控制。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 取 $p=3$，共轭指数 $p'=3/2$，所以集合假设恰是 $N_3(f)\le7$。由命题 33.2，
$$
 \|f\|_{3,\infty}^*\le N_3(f)\le7.
$$
故 $f$ 确实属于弱 $L^3$。对于测度为二的集合，使用定理 33.1 取 $r=2$，
$$
 \int_E |f|^2\,d\mu
 \le\frac{3}{3-2}\cdot7^2\cdot2^{1-2/3}
 =147\sqrt[3]2 .
$$
这里利用的是原先只控制了一次局部积分的假设，由集合测试量的等价性及弱范数估计推出局部平方积分控制。不要求整个无限测度空间上的平方积分也有限。

</div>

## 第三十四章

[返回本章](34_marcinkiewicz_weak_type_interpolation_and_endpoint.md)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** 在 $\{|f|>a\}$ 上有 $|f|^2\le a^{-1}|f|^3$，因此
$$
 \|f\mathbf1_{\{|f|>a\}}\|_2^2
 \le a^{-1}\|f\|_3^3,\qquad
 \|f\mathbf1_{\{|f|>a\}}\|_2
 \le a^{-1/2}\|f\|_3^{3/2}.
$$
而在 $\{|f|\le a\}$ 上有 $|f|^4\le a|f|^3$，故
$$
 \|f\mathbf1_{\{|f|\le a\}}\|_4^4\le a\|f\|_3^3,\qquad
 \|f\mathbf1_{\{|f|\le a\}}\|_4
 \le a^{1/4}\|f\|_3^{3/4}.
$$
因为 $f$ 的三次矩有限，两个截断所得的函数均分别属于要求的两端空间。这给出了弱型插值证明中高值部分与低值部分分别适用不同指数估计的直接依据。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 解指数关系
$$
 \frac13=\frac{1-\theta}{2}+\frac{\theta}{6}
$$
得到 $\theta=1/2$。阈值比例
$$
 b=\left(\frac{M_0^{p_0}}{M_1^{p_1}}\right)^{1/(p_1-p_0)}
   =\left(\frac{2^2}{8^6}\right)^{1/4}=\frac1{16}.
$$
中间常数因子为
$$
 C_{2,3,6}=2[3(1/(3-2)+1/(6-3))]^{1/3}
          =2\sqrt[3]4.
$$
端点上界组合 $M_0^{1-\theta}M_1^\theta=\sqrt2\sqrt8=4$，故定理给 $\|Tf\|_3\le8\sqrt[3]4\,\|f\|_3$。因此对每个积分水平 $\lambda$ 取高低分解阈值 $\lambda/16$；若端点常数差异较大，该比例的作用就是平衡两个端点估计的贡献。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** 全部四点的平均为 $(0+4+0+0)/4=1$，所以第零层平均为 $(1,1,1,1)$。第一层的两个单元平均分别为二与零，对应向量 $(2,2,0,0)$。极大平均即为 $(2,2,1,1)$。在水平 $\lambda=3/2$ 上，严格超过该水平的只有前两点，各概率 $1/4$，故超水平集测度为 $1/2$。原函数的 $L^1$ 范数为四点绝对值的平均，即一；弱型估计给
$$
 \mu\{M_1 f>3/2\}\le\frac23 .
$$
实际测度 $1/2$ 确实不超过这个界。首次超过阈值的分割单元由前两个点组成，且该单元上平均为二，大于指定水平。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** 将 $p_0=1,p=2,M_0=3,M_\infty=2$ 代入定理 34.2，
$$
 \|Tf\|_2\le2\sqrt{\frac{2}{2-1}}\,
                     3^{1/2}2^{1/2}\|f\|_2
 =4\sqrt3\,\|f\|_2.
$$
证明中对每个目标水平 $\lambda>0$，使用截断阈值 $\lambda/(2M_\infty)=\lambda/4$。低值部分的 $L^\infty$ 范数不超过 $\lambda/4$，经算子后最多为二倍，故 $|Tf_1|\le\lambda/2$，因此原超水平集的测度可由高值截断的弱一型估计控制。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 积分的三角不等式与齐次性给次线性。由于 $Tf(x)\le\|f\|_1/x$，有 $\mu\{Tf>\lambda\}\le\min(1,\|f\|_1/\lambda)$，故弱 $(1,1)$ 常数为一。若 $f$ 有界，每个平均都不超过 $\|f\|_\infty$，故强 $(\infty,\infty)$ 常数也为一；在这个有限测度空间上 $L^1+L^\infty=L^1$，两个端点确实是同一算子。

对 $0<a<1$ 取 $f_a=\mathbf1_{(0,a)}$。其一次积分范数为 $a$；输出在 $0<x\le a$ 时为一，在 $a<x<1$ 时为 $a/x$。所以
$$
 \frac{\|Tf_a\|_1}{\|f_a\|_1}
 =\frac{a+\int_a^1 (a/x)\,dx}{a}
 =1+\log(1/a)\longrightarrow\infty .
$$
故即使两个端点条件均满足，强型插值结论一般仍不能推广至 $p=1$。

</div>

## 第三十五章

[返回本章](35_symmetric_decreasing_rearrangement_and_polya_szego.md)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 原帐篷的两段导数绝对值为 $h/a,h/b$，所对应的区间长度分别为 $a,b$ 的区间，故
$$
 E_p=h^p(a^{1-p}+b^{1-p}).
$$
其正水平长度为 $(a+b)(1-t/h)$（$0<t<h$），故重排是
$$
 f^\#(x)=h(1-2|x|/(a+b))_+ .
$$
它的两侧斜率绝对值均为 $2h/(a+b)$，支撑长度为 $a+b$，所以
$$
 E_p^\#=2^p h^p(a+b)^{1-p}.
$$
当 $p>1$ 时，$x^{1-p}$ 在正半轴上严格凸。Jensen 不等式给 $a^{1-p}+b^{1-p}\ge2((a+b)/2)^{1-p}$，且等号仅在 $a=b$ 成立。若 $p=1$，二者都是 $2h$，即原函数与对称重排的总变差均由一次从零上升至 $h$ 和下降至零组成。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 单个帐篷在水平 $0<t<1$ 的超水平长度为 $2(1-t)$，两者支撑不交，总长度为 $4(1-t)$，所以
$$
 f^\#(x)=(1-|x|/2)_+ .
$$
原函数的四段长为一的仿射线段斜率绝对值均为一，能量为四。重排后长度为四，斜率绝对值为 $1/2$，故
$$
 \frac{E_p^\#}{E_p}=\frac{4(1/2)^p}{4}=2^{-p}.
$$
与水平穿越公式一致：原来 $N(t)=4,D(t)=4$，重排后斜率为 $2/D=1/2$。对 $p>1$，这一例的能量降低严格；其原因是每个正则水平的穿越数减少，而函数的取值分布不变。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** 两函数的支撑不相交，平方距离直接等于各自平方范数相加，即
$$
 \|f-g\|_2^2=1^2\cdot2+3^2\cdot1=11 .
$$
重排后 $f^\#=\mathbf1_{(-1,1)}$，$g^\#=3\mathbf1_{(-1/2,1/2)}$。在中间长度为一的区间上差值是 $-2$，其余长为一的外层区间上差值是一，故
$$
 \|f^\#-g^\#\|_2^2=4\cdot1+1\cdot1=5.
$$
两者的平方范数仍为二及九，平方距离的变化由内积的变化所致：原来内积为零，重排后内积为三。这与平方距离恒等式和定理 35.1 均相符。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** 对 $0\le t<2$，上升区间的穿越点为 $t/2$，下降区间为 $5-t/2$，故 $d_f(t)=5-t$。对 $t\ge2$，严格超水平集为空，$d_f(t)=0$。从左极限三跳到零，正是平台的长度。对称重排是
$$
 f^\#(x)=
 \begin{cases}
 2,& |x|\le3/2,\\
 5-2|x|,&3/2<|x|<5/2,\\
 0,& |x|\ge5/2 .
 \end{cases}
$$
原函数和重排均有两段长为一、斜率绝对值二的非水平线段，因此两者的平方梯度能量均为八。在水平集斜率公式中 $D(t)=1$ 对 $0<t<2$ 成立，能量亦为 $\int_0^2 4\,dt=8$。最高平台在空间中对应一段恒值区间，导数为零，并没有额外的梯度代价。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 代入推论 35.5 的 $L=9,p=3$，得到
$$
 C=\frac{9^{2/3}}2 .
$$
取 $f(x)=3(1-2|x|/9)_+$，其支撑长度九且最大值三。除折点外斜率绝对值为 $2/3$，能量为
$$
 \|f'\|_3^3=9(2/3)^3=8/3,\qquad
 C\|f'\|_3
 =\frac{9^{2/3}}2(8/3)^{1/3}=3.
$$
因此该函数使不等式达到等号，任意更小常数均不能成立，故所得常数为最小普适常数。

</div>

## 第三十六章

[返回本章](36_one_dimensional_talenti_comparison_for_dirichlet_problems.md)

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 累计曲线 $F(x)=2x$。若 $c=4$，则 $c-F(x)=4-2x$ 关于 $x=2$ 奇对称，取带符号平方根后仍关于该点奇对称，积分为零。严格递增性保证这是唯一通量常数。积分得
$$
 u(x)=\frac{8-|4-2x|^{3/2}}3,
 \qquad
 u'(x)=\operatorname{sgn}(4-2x)|4-2x|^{1/2}.
$$
两端 $|4-2x|$ 都等于四，所以函数值为零。通量 $|u'|u'=4-2x$ 的导数为 $-2$，满足方程。$u$ 在 $x=2$ 达到最大值 $8/3$；其导数在该点连续归零，且通量连续，满足弱方程的接合条件。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 由于载荷已经对称，其递减重排为 $3\mathbf1_{(0,2)}$，从而 $H(s)=3\min(s,2)$（$0\le s\le4$）。令 $r=|x|$，由命题 36.2，
$$
 v(x)=\begin{cases}
 \frac92-\frac32r^2,&0\le r\le1,\\
 3(2-r),&1\le r\le2 .
 \end{cases}
$$
在 $r=1$ 处两式值均为三，关于 $r$ 的导数均为 $-3$；通量连续，因此接合点处不产生额外的集中载荷。两端值为零，最大值为 $9/2$。也可以由 $v(0)=\int_0^1 3r\,dr+\int_1^2 3\,dr$ 直接得到同一最大值。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 累计载荷 $F(x)=\min(x,2)$。在线性情形 $\Psi(y)=y$，通量条件给
$$
 4c=\int_0^4F(x)\,dx=2+4=6,
 \qquad c=3/2 .
$$
因此 $u'(x)=3/2-x$ 对 $0<x<2$，而 $u'(x)=-1/2$ 对 $2<x<4$。积分得
$$
 u(x)=\begin{cases}
 3x/2-x^2/2,&0\le x\le2,\\
 2-x/2,&2\le x\le4 .
 \end{cases}
$$
两段在二处值均为一且导数相同，端点归零。原解最大值点 $x=3/2$，最大值为 $9/8$。中心重排载荷为 $\mathbf1_{(-1,1)}$，其累计质量 $H(2r)=2\min(r,1)$。中心解最大值
$$
 v(0)=\int_0^1 r\,dr+\int_1^2 1\,dr=\frac32>\frac98 .
$$
该严格不等式表明本例中中心重排载荷对应解的最大值严格大于原解。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 指数 $k=1/(p-1)=1/2$，总质量锐界为
$$
 \frac L2(A/2)^k=3\sqrt4=6 .
$$
当 $\epsilon=1/2$ 时，载荷高度 $A/(2\epsilon)=8$，累计量在中心径向变量 $r\le1/2$ 时为 $H(2r)=16r$、其余为八。由公式
$$
 v_\epsilon(0)=2\left(\frac{1/2}{1+1/2}+3-\frac12\right)
 =\frac{17}3 .
$$
这小于六；让 $\epsilon\downarrow0$ 可使峰值越来越接近六。因这些函数本身满足原来的非负 $L^1$ 载荷条件，该锐性是在普通可积函数类中成立的，不必将点质量本身视作可积载荷。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 写 $R=L/2$。由对称解公式和 $p=2$，
$$
 v(x)=\int_{|x|}^R\int_0^r f^\#(t)\,dt\,dr.
$$
Tonelli 定理两次交换非负积分次序得到
$$
 \begin{aligned}
 \int_{-R}^{R}v(x)\,dx
 &=2\int_0^R\int_x^R\int_0^r f^\#(t)\,dt\,dr\,dx\\
 &=2\int_0^R r\int_0^r f^\#(t)\,dt\,dr\\
 &=\int_0^R(R^2-t^2)f^\#(t)\,dt .
 \end{aligned}
$$
该式即为题设所需的积分公式。对于高度 $h$、半宽 $a$ 的块状载荷，积分为
$$
 h\int_0^a(R^2-t^2)\,dt
 =h\left(\frac{L^2a}{4}-\frac{a^3}{3}\right).
$$
由推论 36.4 在 $q=1$ 的情形，该数也是任何具有相同载荷分布的原 Dirichlet 解积分的上界。原载荷本已关于中心对称非增时，积分比较达到等号。

</div>

## 第三十七章

[返回本章](37_convolution_rearrangement_and_oneil_inequality.md)

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** 卷积等于区间 $[0,2]\cap[x-1,x]$ 的长度。因此
$$
 h(x)=\begin{cases}
 x,&0\le x\le1,\\1,&1\le x\le2,\\3-x,&2\le x\le3,\\0,&\text{其他}.
 \end{cases}
$$
对 $0<u<1$，水平 $u$ 的严格超水平集为 $(u,3-u)$，测度为 $3-2u$，而 $u\ge1$ 时测度为零。反演分布函数得
$$
 h^*(t)=\begin{cases}
 1,&0<t\le1,\\(3-t)/2,&1<t<3,\\0,&t\ge3.
 \end{cases}
$$
重排函数的最大值等值区间长度为 1，与原卷积的最大值等值集测度相等。积分得总质量为 2，与 $|A||B|=2$ 一致。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 最小值为 $\min(15,3t,5t)=\min(15,3t)$，即在 $t\le5$ 时为 $3t$，在 $t>5$ 时为 15。由分解式逐区间验证：当 $t\le3$，第一项为 $t^2$，第二项为 $t(3-t)$，和为 $3t$；当 $3<t\le5$，第一项为 $3t$，尾项为零；当 $t>5$，第一项为 15，尾项为零。故两个表达式在各区间上相等。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** 由函数有界性及支撑测度的条件可得 $f^*(s)\le F1_{(0,a)}(s)$、$g^*(s)\le G1_{(0,b)}(s)$，故
$$
 t f^{**}(t)g^{**}(t)+\int_t^\infty f^*g^*
 \le FG\left[\frac{\min(a,t)\min(b,t)}t+(\min(a,b)-t)_+\right].
$$
利用 (37.3)，方括号等于 $\min(ab,ta,tb)/t$，也就是 $\min(a,b,ab/t)$。于是得到所需界，其中前两项由交集测度的上界给出，后一项由卷积总积分的上界给出。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** 对 $r=4$，有 $r/(r-1)=4/3$。推论 37.3 给
$$
 h^*(t)\le \frac43\cdot2\cdot3\,t^{-1/4}=8t^{-1/4}.
$$
乘以 $t^{1/4}$ 并取上确界，得弱 $L^4$ 准范数不超过 8。该幂律上界不足以推出普通 $L^4$ 可积性，因为不能据此保证积分 $\int(h^*(t))^4\,dt$ 收敛。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** 由 Tonelli，$h\in L^1$ 且 $\|h\|_1=\|f\|_1\|g\|_1$，因此 $t h^{**}(t)=\int_0^t h^*(s)\,ds$ 单调趋于此值。右侧第一项乘以 $t$ 后是 $(\int_0^t f^*)(\int_0^t g^*)$，也趋向同一乘积。尾项由 $g^*$ 非增及 $t g^*(t)\le\|g\|_1$ 给出
$$
 0\le t\int_t^\infty f^*(s)g^*(s)\,ds\le\|g\|_1\int_t^\infty f^*(s)\,ds\longrightarrow0 .
$$
因此两侧的极限相同。但例 37.4 在 $t=1$ 时 $h^{**}(1)=3/4$，而右端为 1，故有限尺度上未必取等。

</div>

## 第三十八章

[返回本章](38_riesz_potentials_and_sharp_lorentz_endpoints.md)

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** 核所属弱 Lebesgue 空间的指数为 $r=3/(3-1)=3/2$。输出满足
$$
 1/s=1/p-\alpha/d=2/3-1/3=1/3,
$$
故 $s=3$。推论 38.2 给 $\|I_1 f\|_{3,2}\le C\|f\|_{3/2,2}$。第二指数仍为 2，目标空间一般严格小于普通 $L^3$；由固定第一指数时的连续嵌入 $L^{3,2}\subset L^{3,3}=L^3$ 嵌入，但 Lorentz 估计更精细。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** $r=3$，所以 $r'=3/2$；$p=6/5<3/2$ 满足定理的假设且 $p'=6$。输出满足
$$
 \frac1s=\frac56+\frac13-1=\frac16,
$$
所以 $s=6$。估计中的常数可取 $M(r'p'+s)=5((3/2)\cdot6+6)=75$，因此对所有 $1\le q\le\infty$ 有 $\||f|*|g|\|_{6,q}\le75\|f\|_{6/5,q}$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 此时核为 $|x-y|^{-1}$。当 $|x|\ge2$ 且 $|y|<1$ 时，$|x-y|\le(3/2)|x|$，故 $I_1f(x)\ge(2\pi/3)|x|^{-1}$。于是
$$
 \int_{|x|\ge2}|I_1f(x)|^2dx
 \ge2\pi(2\pi/3)^2\int_2^\infty \frac{dr}{r}=\infty.
$$
故位势不属于 $L^2$。然而命题 38.3 给 $r=2,r'=2$，$\|f\|_1=\pi$，所以 $\|I_1f\|_{2,\infty}\le2\pi^{3/2}$，弱型估计仍成立。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** 高端指数为 $p=3$。Lorentz 准范数在原点附近的积分等价于常数乘
$$
 \int^\infty u^{-\beta q}\,du.
$$
当 $q=2$ 时 $\beta q=3/2>1$，故属于 $L^{3,2}$；当 $q=1$ 时 $\beta q=3/4\le1$，故不属于 $L^{3,1}$。当 $|x|$ 足够小时，位势由以下积分的正常数倍给出下界： $\int_{2|x|}^{r_0}dr/(r(\log(e/r))^{3/4})$。换元后该积分趋于无穷，故对任意阈值，可取原点的一个充分小邻域，使位势在其中几乎处处超过该阈值，因此位势本质无界。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 定义 $I_\alpha^{(\varepsilon)}f(x)=\int_{|x-y|\ge\varepsilon}|x-y|^{\alpha-d}f(y)\,dy$。由非负性有 $0\le I_\alpha^{(\varepsilon)}f\le I_\alpha f$，由 (38.2) 得到与截断半径无关的一致上界；当 $\varepsilon\downarrow0$，由单调收敛定理，对每个 $x$ 给极限 $I_\alpha f(x)$，因为截断仅遗漏单点 $y=x$ 的极限值，该点在 Lebesgue 测度下为零测集。

但是不能在 $L^{p,1}$ 单位球上得到截断误差的一致收敛到零。取 $p=d/\alpha$，
$$
 f_\varepsilon(y)=C\varepsilon^{-\alpha}1_{B(0,\varepsilon/2)}(y),
 \quad C=\frac{2^\alpha}{p\omega_d^{1/p}}.
$$
其 Lorentz 范数为
$$
 \int_0^{\omega_d(\varepsilon/2)^d}C\varepsilon^{-\alpha}t^{1/p}\frac{dt}{t}
 =C\varepsilon^{-\alpha}p(\omega_d(\varepsilon/2)^d)^{1/p}=1.
$$
对于 $|x|<\varepsilon/4$，支撑集包含于 $|x-y|<3\varepsilon/4$，截断去除的积分至少为
$$
 C\varepsilon^{-\alpha}(3\varepsilon/4)^{\alpha-d}
 \omega_d(\varepsilon/2)^d
 = C(3/4)^{\alpha-d}\omega_d\,2^{-d}>0.
$$
该常数与 $\varepsilon$ 无关，且下界在正测度球上成立。因此本质上确界范数下的截断误差不关于单位球一致趋于零。逐函数收敛不能推出算子范数收敛。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 令 $h=2^{-n}$。在每个二进区间 $[kh,(k+1)h)$ 上，平均为
$$
 E_nf=\frac1h\int_{kh}^{(k+1)h}x\,dx=(k+\tfrac12)h.
$$
单个区间上的误差积分为 $\int_{-h/2}^{h/2}|u|\,du=h^2/4$。区间总数为 $1/h$，于是 $\|E_nf-f\|_1=h/4=2^{-n-2}$。同时逐点误差处处不超过 $h/2$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** 各层仅在含 $1/3$ 的半开区间上比值为 $2^n$，其余格为零。若阈值恰为 $2^m$，首次严格超过阈值发生在 $m+1$ 层，故超水平集正是 $I_{m+1}(1/3)$，质量为 $2^{-m-1}$。若取 $2^m\le t<2^{m+1}$，仍是同一个首次超过阈值的二进区间，其质量为 $2^{-m-1}$。令 $t$ 从下方趋于 $2^{m+1}$，则
$$
 t\mu\{M_d\sigma>t\}\longrightarrow1=\sigma(X).
$$
因此常数 1 为最优统一常数。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 令
$$
 f(x)=\begin{cases}2,&x=1/2,\\3,&x\ne1/2.\end{cases}
$$
该函数关于 $\mu$ 的积分诱导测度 $\nu$，所以 $f=d\nu/d\mu$。含 $1/2$ 的二进区间的测度分别是 $\mu(I)=1+h$ 与 $\nu(I)=2+3h$，比值趋于 2。对其他点，从某一层起所在区间不含该原子，比值恒为 3。故在本例中极限处处存在。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 在每个正测度分割单元上用凸函数 $|t|^p$ 的 Jensen 不等式，得
$$
 |E_nf|^p\le E_n|f|^p,\qquad \|E_nf\|_p\le\|f\|_p .
$$
引理 39.2 的集合对称差逼近也适用于 $L^p$：指标函数的误差范数为对称差测度的 $1/p$ 次方，结合简单函数即可得阶梯函数在 $L^p$ 中稠密。用在固定层区间上分段常值的函数 $g$ 逼近 $f$，并对充分大的 $n$使用 $E_ng=g$，得误差不超过 $2\|f-g\|_p$，故收敛。

反例取长度测度上的 $f=\mathbf1_{[0,1/3)}$。在含 $1/3$ 的二进区间内，每层左侧所占比例为 $1/3$ 或 $2/3$，因为 $2^n/3$ 的小数部分在二者之间交替。该区间上平均值便是上述比例，而两侧的原函数仍分别为 1 和 0，且两侧长度均正。故每层 $\|E_nf-f\|_\infty\ge2/3$，不收敛于零。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 取 $\mu=\delta_0$、$\nu=\delta_{3/4}$。从第一层起，唯一的 $\mu$ 正测度分割单元都在左半区，不包含 $3/4$，所以比值为零。关于 $\mu$ 几乎处处只需考察 $x=0$，而 $\nu$ 相对于 $\mu$ 为奇异测度，其绝对连续部分密度确为零，符合定理 39.4。零层 $I_0=X$ 同时包含两个原子，比值为 1；只要 $\mu(X)>0$ 与 $\nu(X)>0$，就不可能使零层比值为零。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** 在零层，两测度的总质量均为 1，比值为 1，故 $D_0=0$。第一层起，每个二进区间均包含于某个常密度半区，所以 $q_n=f$。于是对所有 $n\ge1$，
$$
 D_n=\frac34\log\frac32+\frac14\log\frac12 .
$$
这严格大于零，因为密度不恒为一，且 $\Phi$ 严格凸；该值也正是密度的相对熵，故自第一层起分割相对熵保持不变。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** 第 $n$ 层包含点质量的区间的长度为 $2^{-n}$，概率质量为一，其余区间的概率质量为零。因此
$$
 q_n=2^n\mathbf1_{I_n(1/3)},\qquad D_n=\log 2^n=n\log2 .
$$
任给 $M$，选 $2^n>M$，就有 $\int_{\{q_n>M\}}q_n\,d\mu=1$，尾积分不能一致趋于零，故不一致可积。然而，除 $1/3$ 外，每个点最终都在该二进区间之外，故几乎处处极限为零。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 第一层概率质量为 $(3/4,1/4)$，所以
$$
 D_1=\frac34\log\frac32+\frac14\log\frac12 .
$$
第二层以 $1/4$ 为参考质量，四个比值为 $2,1,1/2,1/2$，因此
$$
 D_2=\frac12\log2+\frac14\log1+\frac14\log\frac12
     =\frac14\log2.
$$
第一层到第二层时，左侧原区间的条件概率为 $(2/3,1/3)$，右侧原区间的条件概率为 $(1/2,1/2)$；参考测度在两个原区间上的条件概率也均为 $(1/2,1/2)$。故条件熵增量为
$$
 \frac34\left(\frac23\log\frac43+\frac13\log\frac23\right).
$$
利用对数运算法则可验证 $D_2-D_1$ 恰为该值，非负。零层到第一层的增量就是 $D_1$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** 由 $\log u\le u-1$ 对一切 $u>0$ 成立，取 $u=t^{p-1}$，得到
$$
 t\log t\le\frac{t^p-t}{p-1}.
$$
在 $t=0$ 按连续延拓的约定该式仍成立。密度积分为一，故
$$
 D_n\le\int_X\Phi(f)\,d\mu
 =\int_X f\log f\,d\mu
 \le\frac{\|f\|_p^p-1}{p-1}<\infty .
$$
第一个不等式由各分割单元上的 Jensen 不等式给出；右端非负，因为概率密度的 $L^p$ 范数不小于 1。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** 包含点 $1/3$ 的区间总质量为 $2^{-n-1}+1/2$，其余每个区间的质量为 $2^{-n-1}$。所以
$$
 q_n=\frac12+2^{n-1}\mathbf1_{I_n(1/3)}.
$$
几乎处处极限为 $1/2$，所确定的绝对连续部分总质量为一半。分割相对熵为
$$
 \begin{aligned}
 D_n={}&(\tfrac12+2^{-n-1})\log(\tfrac12+2^{n-1})\\
       &+(\tfrac12-2^{-n-1})\log\tfrac12 .
 \end{aligned}
$$
第一项的对数写为 $(n-1)\log2+\log(1+2^{-n})$；除以 $n$ 后其系数趋于 $1/2$，第二项除以 $n$ 趋于零。因此
$$
 \lim_{n\to\infty}\frac{D_n}{n}=\frac12\log2 .
$$
与纯点质量情形相比，分割相对熵的渐近线性增长率恰为其一半。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** 当 $x<1$ 时输出为零；对 $1\le x\le R$，有 $Hf_R(x)=2(x^{-1/2}-x^{-1})$；对 $x>R$，有 $Hf_R(x)=2(\sqrt R-1)x^{-1}$。所以
$$
 \begin{aligned}
 \|Hf_R\|_2^2
 &=4\int_1^R(x^{-1}-2x^{-3/2}+x^{-2})\,dx
   +4(\sqrt R-1)^2\int_R^\infty x^{-2}\,dx\\
 &=4\bigl(\log R-2+2R^{-1/2}\bigr).
 \end{aligned}
$$
又 $\|f_R\|_2^2=\log R$，从而范数比趋于 $2$，从而验证了定理 41.1 的精确常数。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** $Hf=1$ 在 $(0,1]$ 上，$Hf=1/x$ 在 $(1,\infty)$ 上。故
$$
 \|f\|_{3,1}^3=\int_0^1 x\,dx=\tfrac12,\qquad
 \|Hf\|_{3,1}^3=\tfrac12+\int_1^\infty x^{-2}\,dx=\tfrac32.
$$
范数比是 $3^{1/3}$，比定理 41.1 的精确算子范数 $3/(3-1-1)=3$ 小。因此该输入的范数比严格小于算子范数。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 当 $x>2$，积分区间已包含输入的支撑，故 $Hf(x)=1/x$。于是
$$
 \int_2^R |Hf(x)|^2 x\,dx=\int_2^R\frac{dx}{x}=\log(R/2).
$$
随着 $R\to\infty$，这个量无界，但输入的加权平方范数始终是 $\int_1^2x\,dx=3/2$。有限区间上的输出积分虽有限，但不存在与 $R$ 无关的统一上界。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** 该函数在原点邻域恒为零，故权重 $x^{-2}$ 在原点不可积并不影响该函数属于加权 $L^2$。直接积分得 $\|f\|_{2,-2}^2=\int_1^\infty x^{-2}\,dx=1$。对 $x<1$，平均为零；对 $x\ge1$，$Hf(x)=1-1/x$。用 $u=1/x$ 换元给
$$
 \|Hf\|_{2,-2}^2=\int_1^\infty(1-1/x)^2x^{-2}\,dx
 =\int_0^1(1-u)^2\,du=\tfrac13.
$$
输出范数与输入范数之比为 $1/\sqrt3$，其平方 $1/3$ 小于最优常数 $2/3$ 的平方 $4/9$，故未达到算子范数。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 记 $M=b-a$。平均在 $x\le a$ 处为零，在 $a<x\le b$ 处为 $1-a/x$，在 $x>b$ 处为 $M/x$。最大值是 $M/b$。若 $\lambda\ge M/b$，超水平集为空。若 $0<\lambda<M/b$，分别在单调递增区间和单调递减区间求解不等式，超水平集是 $(a/(1-\lambda),M/\lambda)$，所以
$$
 \lambda\,|\{Hf>\lambda\}|=M-\frac{a\lambda}{1-\lambda}.
$$
上确界为 $M=\|f\|_1$，在 $\lambda\downarrow0$ 时趋于该值；因 $a>0$，任意正阈值所对应的乘积都严格小于 $M$，故上确界不取到。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1** 无权情形有 $\beta=0$，当 $p=2$ 时 $\gamma=1/2$。尺度测度为 $\delta_1+3\delta_2+2\delta_{1/2}$，非负。由定理 42.1，
$$
 \|A\|=1+3\cdot 2^{-1/2}+2\cdot(1/2)^{-1/2}
      =1+\frac7{\sqrt2}.
$$
利用缩放和三角不等式能得到这个上界，而定理中的在对数坐标中的长区间指标函数给出趋于该上界的范数比，所以上界是锐的。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2** 令 $\gamma=(\beta+1)/p$，正核的加权尺度质量为
$$
 \int_1^\infty t^{-\gamma-\delta}\frac{dt}{t}.
$$
当 $\delta+\gamma>0$ 时，此积分等于 $1/(\delta+\gamma)$，由定理 42.1 这就是范数。当 $\delta+\gamma=0$ 时为对数发散；指数和为负时则为幂次发散，两种情形均无界。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3** 由定理 42.1，所求范数是 $\int_\eta^1t^{-\gamma}\,dt/t$。若 $\beta=-1$，有 $\gamma=0$，得到 $\log(1/\eta)$；若 $\beta\ne-1$，则得到 $(\eta^{-\gamma}-1)/\gamma$。由 $\eta^{-\gamma}=\exp(-\gamma\log\eta)=1-\gamma\log\eta+o(\gamma)$，第二个常数在 $\beta\to-1$（$\gamma\to0$）时趋于 $-\log\eta$，即第一个常数。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4** 这里的对数核为 $\delta_0-\delta_1$，对应乘子 $m(\xi)=1-e^{i\xi}$。由三角不等式 $|m|\le2$，而 $\xi=\pi$ 时 $|m(\pi)|=2$，故式（42.3）给范数恰为 $2$。总变差也等于 $2$，因此符号核的算子范数未必严格小于总变差；本例中各项在某一频率上的相位相同，使上界取等。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5** 令 $\tau=\log(1/\eta)$、$g=Uf$，此时 $\gamma=0$。在对数坐标下，$A_\eta$ 成为长度为 $\tau$ 的平移平均。由 Minkowski 不等式，
$$
 \|UA_\eta f-g\|_p
 \le \frac1\tau\int_{-\tau}^0 \|g(\,\cdot+u)-g\|_p\,du\longrightarrow0.
$$
平移算子的强连续性可以先对紧支撑连续函数用一致连续性和有界支撑得到，再由这类函数在 $L^p$ 的稠密性及平移等距性推广。这证明了对每个固定输入的范数收敛。

若 $p=2$，该平均的频域乘子为
$$
 m_\tau(\xi)=\frac{1-e^{-i\xi\tau}}{i\xi\tau}\quad(\xi\ne0),
 \qquad m_\tau(0)=1.
$$
在 $\xi=2\pi/\tau$ 处 $m_\tau(\xi)=0$，故乘子 $m_\tau-1$ 的模的上确界至少为 $1$。由式（42.3），$\|A_\eta-I\|\ge1$ 对每个 $0<\eta<1$ 成立，所以不是算子范数收敛。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

对单点闭集有 $\mu_n(\{0\})=0$、$\mu(\{0\})=1$，所以 $\limsup_n\mu_n(\{0\})\le\mu(\{0\})$，而反向不等式不成立。对开集 $(0,\infty)$ 有 $\mu_n((0,\infty))=1$、$\mu((0,\infty))=0$，所以 $\liminf_n\mu_n((0,\infty))\ge\mu((0,\infty))$，反向不等式同样不成立。两例均因极限测度的原子位于相应集合的边界。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

对有界连续 $f$，
$$
 \left|\int f\,d\mu_n-f(0)\right|
    \le\sup_{|x|\le1/n}|f(x)-f(0)|\to0.
$$
故弱极限是 $\delta_0$。每个 $\mu_n$ 在零点的分布函数值为 $1/2$，而 $\delta_0$ 的分布函数在零点取 $1$。这是极限分布函数唯一的间断点，不属于条件 4 所要求的连续点；对每个固定非零 $x$，支撑区间最终完全位于该点的一侧，分布函数值相应地趋于 $0$ 或 $1$。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

$\int f\,d\mu_n=n^{-1}\sum_{j=1}^n f(j/n)$，这是 $[0,1]$ 上有界连续函数的右端 Riemann 和，趋于 $\int_0^1 f(x)dx$。另一方面，对 $0\le x\le1$，有 $F_n(x)=\lfloor nx\rfloor/n\to x$；当 $x<0$ 或 $x>1$ 时分布函数已分别为 $0,1$。极限均匀分布的分布函数处处连续，故由分布函数连续点判据也得到弱收敛。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

积分误差为 $n^{-2}|f(n)-f(0)|\le2\|f\|_\infty/n^2$，故满足弱收敛定义。然而二阶矩为 $n^{-2}n^2=1$，而 $\delta_0$ 的二阶矩为零。由于 $x^2$ 无界，弱收敛的定义不保证其积分收敛。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

两个原子位置分别趋于 $0$ 与 $2$，所以弱极限为 $\mu=\tfrac12\delta_0+\tfrac12\delta_2$。在 $[0,2]$ 上，第一个原子始终位于区间内；第二个在偶数 $n$ 时大于 $2$，在奇数 $n$ 时位于区间内，该区间的测度在 $1/2$ 与 $1$ 之间交替。其边界 $\{0,2\}$ 的极限质量是 $1$。而 $[1,3]$ 对足够大的 $n$ 只含第二个原子，故质量趋于 $1/2$；边界 $\{1,3\}$ 在极限测度下为零，故符合连续集判据。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

固定 $x$ 后，当 $n>x$ 有 $F_n(x)=0$，因此逐点极限是恒零函数。它在正无穷的极限不是 $1$，不可能是概率分布函数。对任意固定 $R$，只要 $n>R$ 就在 $[-R,R]$ 外具有全部概率质量；任意子列同样不一致紧，所以由弱收敛序列必须一致紧，不可能有弱收敛到概率测度的子列。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

所有测度均支撑于 $[-1,1]$，故一致紧。偶下标使第一个原子在 $1$，奇下标在 $-1$，第二个原子的位置均趋于原点。因此两个子列的弱极限分别为 $\tfrac12\delta_1+\tfrac12\delta_0$ 与 $\tfrac12\delta_{-1}+\tfrac12\delta_0$。二者不同，例如取有界连续函数 $f(x)=\max(-1,\min(1,x))$ 的子列积分极限分别为 $1/2$ 与 $-1/2$，故原列没有弱极限。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

因为 $|x|^p>R^p$ 当 $|x|>R$，有 $\mu_n(|x|>R)\le M/R^p$，右侧对所有 $n$ 一致趋于零，故一致紧。若子列弱收敛，固定 $L>0$，函数 $f_L(x)=\min(|x|^p,L)$ 有界且连续，故 $\int f_L\,d\mu=\lim_j\int f_L\,d\mu_{n_j}\le M$。再令 $L\uparrow\infty$ 用单调收敛，得 $\int |x|^p d\mu\le M$。此结论只给出极限矩的上界，不保证矩收敛。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

测试函数同时满足 $|f(a)-f(b)|\le|a-b|$ 与 $|f(a)-f(b)|\le2$。令 $s=(a+b)/2$，取
$$
                 f(x)=\max(-1,\min(1,x-s)).
$$
它值域包含于 $[-1,1]$，且为 $1$-Lipschitz。在 $a,b$ 处截断前的两个函数值关于原点对称，截断后的差的模恰为 $\min(2,|a-b|)$。故该上界即为所求距离，$a=b$ 时也给零。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

对每个测试函数，积分差为 $(f(n)-f(0))/n$，所以由第 4 题，
$$
 d_{\rm BL}(\nu_n,\delta_0)=\frac{\min(2,n)}{n}\longrightarrow0.
$$
无穷远处原子的质量 $1/n$ 趋于零，故有界测试的积分误差趋于零。然而一阶矩以无界函数 $x$ 为被积函数，原子位置 $n$ 使该质量贡献保持为常数，所以 $\int x\,d\nu_n=1$，不随弱收敛趋向零。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

分布函数在 $-1$ 处从 0 跳至 $1/4$，在 $2$ 处跳至 1。因此 $Q_\mu(u)=-1$ 当 $0<u\le1/4$，其余 $Q_\mu(u)=2$。特别地，$u=1/4$ 取 $-1$，这是式（45.1）采用非严格阈值定义的结果。由式（45.4），到 $\delta_0$ 的成本为 $\tfrac14\cdot1+\tfrac34\cdot2=7/4$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

两个原子的权重均收敛，所以弱极限为 $(\delta_0+\delta_1)/2$。对每个 $n$，零点的累计质量 $1/2-1/n$ 严格小于 $1/2$，故 $Q_{\mu_n}(1/2)=1$；极限的累计质量恰为 $1/2$，所以 $Q_\mu(1/2)=0$。极限分位函数在该分位水平处右侧发生跳跃，故定理的连续点假设不满足。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

在 $0\le t<1$，两个分布函数分别是 $1-p,1-q$；在其他地方二者相同。故分布函数的积分公式给出 $W_1=|p-q|$。取共同的均匀随机变量 $U$，取 $X=\mathbf1_{\{U>1-p\}}$、$Y=\mathbf1_{\{U>1-q\}}$。两个事件具有包含关系，两随机变量取值不同的概率正是两事件概率差的绝对值 $|p-q|$，而这两个取值不同时绝对距离为 1。因此这组耦合达到最优值。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

共同分位耦合具有两种取值：$0$ 与 $1$ 配对，$2$ 与 $3$ 配对，二者各以一半概率出现，故成本为 $1$，由式（45.4）即最优值。交叉配对耦合的成本为 $\tfrac12|0-3|+\tfrac12|2-1|=2$。两个耦合具有相同的边缘分布，但代价不同。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

均匀测度的分位函数是 $u$。对于 $\mu_n$，在每个 $( (j-1)/n,j/n]$ 上其分位函数为 $j/n$。因而
$$
  W_1=\sum_{j=1}^n\int_{(j-1)/n}^{j/n}(j/n-u)\,du
     =n\cdot\frac1{2n^2}=\frac1{2n}.
$$
分割端点的函数取值不影响积分。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

分位函数在 $0<u\le1-n^{-p}$ 等于 $0$，其余等于 $n$。因此 $p$ 次方的积分是 $n^p n^{-p}=1$，其 $L^p$ 范数等于 1。由式（45.4），到 $\delta_0$ 的 $W_1$ 是 $n\,n^{-p}=n^{1-p}$。$p=1$ 时它保持为 1，$p>1$ 时它趋零，但在后一情况下 $p$ 阶分位范数仍不趋于零。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

在第 $j$ 个分位区间，两分位差是 $j/n-u$。故
$$
 \int_0^1|Q_{\mu_n}(u)-u|^pdu
     =n\int_0^{1/n}v^p\,dv=\frac{1}{(p+1)n^p}.
$$
当 $p=1$ 时即为 $1/(2n)$，与上一章的最优绝对距离输运成本一致。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

固定 $L>0$，$\min(|x|^{p+\eta},L)$ 为有界连续函数，故其在 $\mu$ 下的积分不超过 $M$。令 $L\to\infty$ 并用单调收敛，得 $\int |x|^{p+\eta}d\mu\le M$。对序列和极限的 $p$ 阶矩都可使用定理，因为更高矩有限。且第 $n$ 项在 $R$ 外的 $p$ 阶尾矩至多为 $M R^{-\eta}$，所以式（46.2）成立、$p$ 阶矩收敛，再由定理 46.1 得共同分位的 $L^p$ 收敛。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

令 $\chi_R$ 为题中的截断函数，并取 $0\le\chi_R\le1$。则 $f\chi_R$ 有界连续，固定 $R$ 时相应积分由弱收敛而收敛。当 $R\ge1$，截断余项 $|f|(1-\chi_R)$ 至多为 $2C|x|^p\mathbf1_{\{|x|>R\}}$。对 $\mu_n$，其积分由式（46.2）随 $R$ 一致趋于零；对 $\mu$，由其 $p$ 阶矩有限亦趋零。故先令 $n\to\infty$ 再令 $R\to\infty$ 就得到所需的积分收敛。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

由定理 46.1，$p$ 阶矩收敛与弱收敛合起来给 $\|Q_{\mu_n}-Q_\mu\|_p\to0$。在单位质量区间上由 Hölder 不等式得 $\|\cdot\|_q\le\|\cdot\|_p$，故分位函数也在 $L^q$ 收敛，再用 Minkowski 比较范数得 $q$ 阶矩趋于极限。反例取第 1 题的 $\mu_n$：它弱收敛到 $\delta_0$，且 $q$ 阶矩为 $n^{q-p}\to0$，但 $p$ 阶矩恒为 1。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

在成功结果上的概率差是 $u-v$，在失败结果上是 $v-u$。整个空间和空集的差为零，故 $d_{\rm TV}=|u-v|$，例如取事件 $\{1\}$ 达到绝对差。若 $u\ne v$，取 $g(1)=\operatorname{sgn}(u-v)$ 与 $g(0)=-g(1)$，则期望差是 $2|u-v|$；任何 $|g|\le1$ 的绝对期望差均不超过该数。若 $u=v$，任一这样的 $g$ 均达到上界。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

两个概率密度在各自支撑区间上均为 1。公共子测度的总质量等于两区间交集的长度 $(1-|t|)_+$，故 $d_{\rm TV}=1-(1-|t|)_+=\min(1,|t|)$。当 $|t|\ge1$ 时两分布相互奇异，全变差为其最大值 1。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

任意有界连续函数 $g$ 满足 $\int g\,d\delta_{1/n}=g(1/n)\to g(0)=\int g\,d\delta_0$，这就是弱收敛。取事件 $\{0\}$，两测度对该事件的概率分别为 0 和 1，故全变差为 1。区别在于事件指示函数 $\mathbf1_{\{0\}}$ 在原点不连续，不属于弱收敛定义中的测试函数类。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

在 $[0,1]$ 上减少的概率质量为 $1/n$，在 $[n,n+1]$ 上增加的概率质量也为 $1/n$；故 $\|f_n-f\|_1=2/n$ 且全变差是 $1/n$。但极限分布的均值为 $1/2$，而混合分布的均值为

$$
(1-1/n)\frac12+\frac1n\left(n+\frac12\right)=\frac32 .
$$

远离原点的分量具有 $1/n$ 的质量，位置却为 $n$ 的量级，其均值贡献不趋于零。全变差的测试函数上界只适用于有界函数，不能直接代入 $x$。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

以相等概率选择两个分支。第一个分支在 $[1/2,1]$ 上取均匀随机变量 $Z$，令 $X=Y=Z$；第二个分支在 $[0,1/2]$ 和 $[1,3/2]$ 上分别取均匀随机变量 $X,Y$。两个边缘分别是相应的两个相邻半长度区间上均匀分布的等权混合，所以所需边缘成立。仅第一个分支中的两随机变量几乎必然相等，概率为 $1/2$。另一方面，事件 $[0,1/2)$ 在两边的概率分别为 $1/2$ 与零，故任何耦合都必须至少以概率 $1/2$ 不相等；故上述耦合达到上界。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

此时全变差为 $|h|$。相对熵等于 $g_{1/2}(1/2+h)$，在 $h=0$ 处的函数值和一阶导数均为零，二阶导数为 4。这个关于 $h$ 的函数为偶函数，在 $|h|<1/2$ 光滑，故

$$
D(P\|Q)=2h^2+O(h^4).
$$

因此 $D/d_{\rm TV}^2\to2$；故任意较大的普适常数均不能成立，只需取充分小的非零 $h$ 即可构成反例。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

两分布在每个原子处概率差的绝对值为 $1/2$，所以全变差等于 $1/2$；亲和度 $\rho=\sqrt{1\cdot(1/2)}+\sqrt{0\cdot(1/2)}=1/\sqrt2$，故 $H^2=1-1/\sqrt2$。相对熵只需对 $P$ 所支撑的原点积分，得到 $\log(1/(1/2))=\log2$。这里 $-2\log\rho=\log2$ 等于相对熵，因为 Jensen 不等式中 $Z$ 在 $P$ 下为常量。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

先在乘积控制测度下，由各坐标平方根密度的乘积表示，由 Tonelli 得到乘积亲和度 $\rho^n$。全变差至少为 $H^2$，故下界是 $1-\rho^n$。另一方面，令 $v=d_{\rm TV}(P,Q)$，对每个坐标使用相等概率 $1-v$ 的最大耦合，并让这些耦合彼此独立。由独立性，全部坐标相等的概率为 $(1-v)^n$；乘积测度的全变差不超过该耦合向量的不相等概率。于是

$$
1-\rho^n\le d_{\rm TV}(P^{\otimes n},Q^{\otimes n})\le1-(1-v)^n .
$$

不同的概率测度满足 $H^2>0$，即 $\rho<1$。下界趋于 1，且全变差不超过 1，故极限为 1。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

记分割单元为 $A_i$。相对熵有限保证 $P\ll Q$，因此 $Q(A_i)=0$ 的分割单元的 $P$ 测度亦为零，可略去。设 $t=dP/dQ$；在其余分割单元上，用条件概率测度 $Q(\,\cdot\mid A_i)$ 对严格凸函数 $s\mapsto s\log s$ 应用 Jensen。在该分割单元上 $t$ 的均值为 $P(A_i)/Q(A_i)$；乘以 $Q(A_i)$ 并求和得到

$$
D(P\|Q)\ge\sum_{i:Q(A_i)>0} P(A_i)\log\frac{P(A_i)}{Q(A_i)}.
$$

右边是分割编号所诱导的两个离散分布的相对熵。每个 Jensen 差都非负，严格凸性说明等号成立当且仅当 $t$ 在每个 $Q$ 正测度分割单元上为 $Q$ 几乎处处的常量。若该分割单元的 $P$ 测度为零，则该常量为零。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

全变差为 $|n^{-1}-e^{-n}|\to0$。因 $H^2\le d_{\rm TV}$，Hellinger 距离也趋零。相对熵的非零原子处的贡献为

$$
\frac1n\log\frac{1/n}{e^{-n}}=1-\frac{\log n}{n}\longrightarrow1 .
$$

零点的贡献为 $(1-1/n)\log[(1-1/n)/(1-e^{-n})]$，分子和分母均趋于 1，故该项趋于零。相对熵趋于 1。由此可见，全变差及 Hellinger 距离趋于零，均不足以保证相对熵趋于零。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

在 $0<y<1$，递增段与递减段各有一个不同原像，故 $N_f(y)=2$。最大值的唯一原像是中点，水平值0有两个原像，即区间两端点，值域外没有原像。值域两端点处的重数不影响积分，故变差为 $\int_0^1 2\,dy=2$，等于两个单调区间上的变差之和。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

四个单调区间在内部产生一个原像的水平值范围分别为 $(0,3),(1,3),(1,2),(-1,2)$。所以 $(-1,0),(0,1),(1,2),(2,3)$ 内的重数依次为 $1,2,4,2$，其余非分界水平值为零。重数积分为 $1+2+4+2=9$，直接计算四段绝对增量之和是 $3+2+1+3=9$。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

高度 $a_j$ 趋零，故在任一正水平值处，仅有有限个三角折线段可能具有原像。去掉可数个峰值，$N_f(y)=2\sum_j\mathbf1_{(0,a_j)}(y)$，而水平值0的无穷多个原像不影响积分。由单调收敛，

$$
V(f)=2\sum_{j\ge1}a_j.
$$

所以 $a_j=1/j$ 时变差无穷，$a_j=1/j^2$ 时变差有限。水平集重数有限不蕴含重数函数可积。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

在 $[0,1/4]$ 上由 $-1$ 线性递增至0，在 $[1/4,3/4]$ 上恒为0，在 $[3/4,1]$ 上由0线性递增至1。这是非减连续函数，总变差为2，且水平值0有无穷多个原像。反例取 $f=0$ 于 $[0,1/2)$、$f=1$ 于 $[1/2,1]$；总变差为1，但只有水平值0与1具有原像，重数函数的积分为零。跳跃跨越的水平值集合为 $(0,1)$。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

水平值1仅在 $x=1/3$ 取到，实际重数为1。二等分格点形如 $j/2^n$，没有一个等于 $1/3$；所有网格点的函数值均严格小于1，所以异号小段数在每层网格上都是零。该水平值为局部极大值，属于证明中排除的可数集合。单个水平值的重数差不改变 Lebesgue 积分。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

当 $0<y<1$，两个原像为 $\sqrt y,-\sqrt y$，权重各为 $1+y$。因此带权面积公式给出

$$
\int_0^1 2(1+y)\,dy=3.
$$

在带符号的积分中，两原像的导数符号相反而权相同，每个水平值处的带符号权重之和为零；亦可直接验证 $g(x)f'(x)=2x(1+x^2)$ 是奇函数。因此带符号的积分为零。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

导数存在且为零的点集是 Borel（见 50.4 的有理差商刻画），在该集合上 $\int |f'|\,dx=0$，无论该点集本身的 Lebesgue 测度如何，面积公式都给该点集的纤维重数几乎处处为零。不可微点由于绝对连续而组成零测集，可包含在一个 Borel 零测集内，其 $|f'|$ 积分也为零。在两种情形，像与 $B$ 的交集等于纤维重数非零的水平值集合，其余水平值包含于零测的 $B^c$；所以这些像都具有零外测度。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

Cantor 函数连续非减，两端分别取0和1，所以有界变差且值域为 $[0,1]$。它在 Cantor 集补集的每个开区间上为常值。若某个 $y\in[0,1]$ 在补集中的一点取到，则该点所在开区间的端点属于 Cantor 集，按连续性也取到同一个 $y$；因此 Cantor 集的像仍为整个 $[0,1]$。Cantor 集本身零测，而其像具有长度1，违反 Lusin (N) 性质，故此函数不绝对连续。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

在 $[0,\pi]$ 上，每个 $0<y<c$ 有两个原像，分别位于两个单调区间，都满足集合限制；其他正水平值若大于 $c$ 则无贡献。将指标权函数代入面积公式得到 $\int_0^c 2\,dy=2c$。因被积函数使用绝对导数，两段不发生符号抵消。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

水平值位于 $(-1,0)$ 时仅由递减段和最后一个递增段穿越，故有向重数为0、无向重数为2。在 $(0,1)$ 时三段都穿过，符号为 $+,-,+$，故有向重数为1、无向重数为3。在 $(1,2)$ 时第一个递增段和递减段各穿越一次，故有向重数为0、无向重数为2。三个水平值区间的长度均为1，故有向重数积分为1、无向重数积分为7。前者等于两端高度差 $1-0$，后者等于三个绝对增量之和 $2+3+2$。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

$f=g$ 的唯一跳点为 $c$，$df=dg=\delta_c$；左极限值为0，右连续值为1。两项均取左极限时得到零测度，均取右连续值时得到 $2\delta_c$，而对称平均值均为 $1/2$，两项合起来恰为 $\delta_c$。实际乘积 $fg=f$，其测度为 $\delta_c$；所以左值公式缺少一个共同跳项 $\Delta f(c)\Delta g(c)\delta_c=\delta_c$，右值公式则多计了该项。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

在跳点之外，乘积的密度为 $2f+g$。分三段得到 $4x$（$x<1$）、$4x+5$（$1<x<3/2$）、$4x+4$（$x>3/2$）。在 $x=1$，跳前的乘积为 $1\cdot2$，跳后的为 $3\cdot3$，差为7；拆成左极限项和共同跳项就是 $1\cdot1+2\cdot2+2\cdot1=7$。在 $x=3/2$，$f=7/2$ 连续，$g$ 跳幅为−1，故原子质量为 $-7/2$。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

$dg=\delta_s$，而在 $s$ 左侧 $f$ 等于1，所以 $f_-\,dg=\delta_s$。$df=\delta_r$，而 $g(r-)=0$，故 $g_-\,df=0$。两测度的原子位于不同点，$\Delta f\,\Delta g=0$ 处处成立。实际乘积在 $s$ 处由0跳至1，所以 $d(fg)=\delta_s$ 与求和一致。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

只有包含 $1/3$ 的子区间上的 $g$ 增量为1，其余区间增量为0。$1/3$ 在该区间内的相对位置是 $\{2^n/3\}$，随 $n$ 的奇偶在 $1/3$ 和 $2/3$ 之间交替。当相对位置为 $1/3$，区间中点在跳点之后，被积函数值为1；当为 $2/3$，被积函数值为0。因此和不收敛。左端点均位于跳点以前，函数值为0；右端点均位于跳点以后，函数值为1。两种端点和各自收敛。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

在两项均取左极限的乘积公式中令 $g=f$，得

$$
d(f^2)=2 f_-\,df+\sum_x(\Delta f(x))^2\delta_x.
$$

计算测度在 $(s,t]$ 上的值并移项，即得所求公式。本例中 $f(0)=f(1)=0$，唯一跳点的跳幅为 $-1$，故积分为 $-1/2$。也可直接计算：$\int_0^1 f_-(x)\,dx=\int_0^1x\,dx-\int_{1/2}^1 1\,dx=0$，而 $df$ 的原子 $-\delta_{1/2}$ 对积分贡献 $-f(1/2-)=-1/2$。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

原测度的非原子部分为 $dx$，跳点处 $f(1-)=1,f(1)=3$，故

$$
d(e^f)=e^{x+2\mathbf1_{[1,2]}(x)}\,dx+(e^3-e)\delta_1 .
$$

若以跳前的导数乘以跳幅，原子会被错误地得到 $2e$；若取跳后的导数，则错误地得到 $2e^3$。实际原子质量位于二者之间，等于跨跃的函数值区间上的积分 $\int_1^3 e^u\,du=e^3-e$。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

$C$ 连续，所以 $dC$ 没有原子。代 $\Phi(u)=u^2$ 得 $d(C^2)=2C\,dC$；其在 $(0,1]$ 上的测度值等于 $C(1)^2-C(0)^2=1$。Cantor 集的补集有全 Lebesgue 测度，$C$ 在补集的每个连通区间上恒定，所以普通导数在几乎处处为零。把 $dC$ 替换成 $C'(x)\,dx$ 会遗漏全部奇异连续部分，从而错误地得到积分0。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

该函数仅有一次从1到3的跳跃，非原子部分为零。复合立方函数后，跳幅变为 $3^3-1^3=26$，故 $d(\Phi(f))=26\delta_{1/2}$。割线斜率为 $(27-1)/(3-1)=13$，再乘原子质量 $3-1=2$ 即得26；该割线斜率不同于立方函数在两个端点的导数3和27。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

由于函数的值域具有正下界，两个复合外函数都在一个覆盖值域闭包的紧区间上光滑。用链式法则，

$$
\begin{aligned}
d(\log f)&=f^{-1}df^c+\sum_x\log\bigl(f(x)/f(x-)\bigr)\delta_x,\\
d(1/f)&=-f^{-2}df^c+\sum_x\bigl(1/f(x)-1/f(x-)\bigr)\delta_x.
\end{aligned}
$$

在 $\Delta f(x)\ne0$ 的点，第二个公式的跳幅可化为 $-\Delta f(x)/[f(x)f(x-)]$，因此对应乘数是 $-1/[f(x)f(x-)]$，不是任一单边平方的倒数。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

若 $\Phi(v)\ne\Phi(u)$，两个割线斜率的乘积是

$$
\frac{\Psi(\Phi(v))-\Psi(\Phi(u))}{\Phi(v)-\Phi(u)}
\frac{\Phi(v)-\Phi(u)}{v-u}
=\frac{(\Psi\circ\Phi)(v)-(\Psi\circ\Phi)(u)}{v-u}.
$$

再乘原始跳幅 $v-u$ 即得所需增量。若 $\Phi(v)=\Phi(u)$，第一次复合后原子质量为零，因此第二步的原子质量为零，不需要定义分母为零的中间割线斜率；直接复合所得的两端函数值亦相等，故跳幅仍为零。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

当 $x\downarrow0$ 时 $x/2\to0$，所以网径不存在统一正下界。若首区间的标签 $t>0$，则它的邻域是 $(t/2,3t/2)$，不含首区间左端点 $0$。可先用 $[0,1/8]$，标签为0；剩下的 $[1/8,1]$ 平分为 $28$ 段，各长 $1/32$ 并用中点标签。其余标签的网径至少 $1/16$，每段在其标签的邻域内；第一个区间也满足网径条件。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

将可能非零的不同标签记为 $t_j$。选择 $\delta(t_j)=\varepsilon 2^{-j-2}/(1+|f(t_j)|)$，其他点任选正网径。对任一细分，以 $t_j$ 为标签的所有区间位于长 $2\delta(t_j)$ 的邻域内，且内部不相交，因此这些子区间对积分和的绝对贡献之和不超过 $2|f(t_j)|\delta(t_j)\le \varepsilon 2^{-j-1}$。对 $j$ 求和小于 $\varepsilon$，即得 HK 可积性及积分为零。该估计逐项控制各异常标签的贡献，无须假设 $\sup|f|$ 有限。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

记 $I_f,I_g$ 为积分，取使各自的和误差小于 $\varepsilon$ 的网径，对两网径取逐点最小值，再选取符合该网径的细分 $P$。每段长度非负且 $f(t_j)\le g(t_j)$，所以 $S(f,P)\le S(g,P)$。于是 $I_f<S(f,P)+\varepsilon\le S(g,P)+\varepsilon<I_g+2\varepsilon$。令 $\varepsilon\downarrow0$ 即得。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

对 $[a,c]$ 上的限制，将 $f(c)$ 改成 $A$ 仅改变一个点的函数值；差函数的 HK 积分为零，所以左段积分是 $A(c-a)$。同理右段积分是 $B(b-c)$。由 53.3，在 $c$ 处使用区间可加性，整段积分为 $A(c-a)+B(b-c)$，不依赖指定的 $f(c)$。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

固定 $x>0$ 后，当 $n>1/x$，$f_n(x)=0$；在 $x=0$ 时一直为零。因此逐点极限为零，积分为零。但每个 $f_n$ 都是常值乘区间指示函数，有限点上的函数值修改不影响其积分，故 $\int_0^1 f_n\,d_{\mathrm{HK}}x=n\cdot(1/n)=1$。各积分恒为1，而逐点极限的积分为0。因此交换极限与积分须增加相应的收敛控制条件。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

$F$ 连续且在 $(0,1)$ 上可微，$F'(x)=1/(2\sqrt x)$。原点处无有限导数，但不必将无穷斜率作为被积函数值，54.1 允许在该点指定任意有限值，积分是 $F(1)-F(0)=1$。Lebesgue 积分可由非负截断积分的极限得到 $\lim_{d\downarrow0}\int_d^1 dx/(2\sqrt x)=\lim_{d\downarrow0}(1-\sqrt d)=1$，或者直接用非负单调收敛。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

零点差商满足 $|F(x)/x|\le x^\beta\to0$，因此 $F'(0)=0$。$x>0$ 时

$$
F'(x)=(1+\beta)x^\beta\sin(x^{-\gamma})-\gamma x^{\beta-\gamma}\cos(x^{-\gamma}).
$$

第一项绝对可积。第二项绝对值的积分经 $t=x^{-\gamma}$ 化为 $\int_1^\infty t^{-(\beta+1)/\gamma}|\cos t|\,dt$。指数大于1时以 $t^{-(\beta+1)/\gamma}$ 比较即知收敛；指数不大于1时，在每段 $[2\pi k-\pi/3,2\pi k+\pi/3]$，$|\cos t|\ge1/2$，积分有下界为正常数乘 $k^{-(\beta+1)/\gamma}$，级数发散。由于第一项绝对可积，两项之和绝对可积当且仅当第二项绝对可积。无论哪种情况，54.1 给 $\int F'\,d_{\mathrm{HK}}x=\sin1$。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

每个半开区间长度为 $2^{-n-1}$，其 Lebesgue 积分等于 $2^n2^{-n-1}=1/2$。对所有子区间的积分求和，积分为无穷。如果 HK 积分有限，则 54.3 会推出 Lebesgue 积分也有限，矛盾。也可以取有限个区间对应的截断阶梯函数，得到 HK 积分不小于任意正整数 $N$ 对应的 $N/2$，因而不可能有限。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

取恒等于零的函数，即 $f(x)=0$。因为 Cantor 集的 Lebesgue 测度为零，阶梯函数在其补集上局部恒定，所以 $C'=f$ 几乎处处。但是 $\int f\,d_{\mathrm{HK}}x=0$，而 $C(1)-C(0)=1$。可数个例外点可逐个选择网径，使其贡献的绝对误差具有可求和的上界；把“可数”换成任意零测集时，该逐点论证不再适用，本例表明原条件不能这样放宽。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

用 $t=1/x$，对 $x>0$ 令

$$
F(x)=\int_{1/x}^\infty\frac{\sin t}{t}\,dt,\qquad F(0)=0.
$$

对 $\int_M^R \sin t/t\,dt$ 分部积分，边界项为 $[-\cos t/t]_M^R$，余项的绝对值不超过 $\int_M^\infty t^{-2}dt=1/M$。所以尾积分存在，且 $F(x)=O(x)$，故其在零点连续。在该区间的正半部分，由变限积分的求导法则及链式法则得 $F'(x)=\sin(1/x)/x$。故 54.1 给出

$$
\int_0^1 f\,d_{\mathrm{HK}}x=F(1)=\int_1^\infty\frac{\sin t}{t}\,dt.
$$

绝对值积分换元后是 $\int_1^\infty |\sin t|\,dt/t$；在以 $2\pi k+\pi/2$ 为中心的固定长度区间上，$|\sin t|\ge1/2$，相应积分的下界为常数乘 $1/k$，故发散。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

取相交点 $z\in I\cap J$ 以及 $I$ 的中心 $c$。任意 $y\in J$ 有 $|y-c|\le|y-z|+|z-c|\le |J|+|I|/2\le(a+1/2)|I|$，所以 $y\in(1+2a)I$。例如 $I=[-1/2,1/2]$，$J=[1/2-\eta,1/2-\eta+a]$；$0<\eta<\min(1,a)$ 时两者相交且右端点到中心的距离为 $a+1/2-\eta$。令 $\eta\downarrow0$，所需放大倍数的下界可任意接近 $1+2a$。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

可以先选择长度为2的 $[3,5]$，删去 $[4,6]$，再选择长度为1的 $[-1,0]$，删去共享端点的 $[0,1]$。选中区间互不相交，长度和为3。原并集为 $[-1,1]\cup[3,6]$，测度为5；三倍估计给出的上界为9，并非此例的精确并集测度。有限选择定理只要求上界成立，不要求这一选择必然给出最优上界。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

每个正长度区间内部包含有理数。预先枚举全体有理数，从每个区间选取按该枚举顺序位于其内部的第一个有理数；因区间两两不交，这些有理数互不相同，故该族至多可数。有限子族的长度和等于它的并集测度，且不超过 $|O|$。对所有有限子族取上确界，即 $\sum_j|I_j|\le|O|$。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

两个闭区间的并是 $[-1,1]$，所以普通覆盖成立。它们在 $[-1/2,1/2]$ 重叠，不交子族最多含一个，而任意一条都遗漏一个长度为 $1/2$ 的区间。只有两个固定长度的候选，无法给每个点长度任意小的候选区间，所以 55.2 的精细条件失败。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

由外正则性取开集 $O\supset E$ 且 $|O|<|E|+\varepsilon$。对于每个 $x\in E$，由于 $O$ 为开集，$x$ 到其补集有正距离；从精细族中取长度小于该距离的包含 $x$ 的区间，整个区间便包含在 $O$。因此限制于 $O$ 的候选区间族仍构成精细覆盖。55.2 给不交区间族 $I_j$ 几乎覆盖 $E$ 且总长度不超过 $|O|$。若族无限，选取充分大的有限子族使 $\sum_{j>N}|I_j|<\varepsilon$，遗漏测度也小于 $\varepsilon$；若原选取子族有限，直接取该有限子族。

</div>

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

当 $x\in[0,1]$ 的内部，可取包含该点且包含于原区间的开区间，平均值为1；端点可通过略微向外延长使平均值任意接近1。对 $x>1$，正积分的开区间 $(a,b)$ 必有 $a<1,b>x$。当 $a\le0$，分子不超过1而长度至少 $x$；当 $0<a<1$，平均小于等于 $(1-a)/(x-a)$。因为 $x\ge1$，$x(1-a)\le x-a$，故这个比值不超过 $1/x$。取 $a\to0$、$b\downarrow x$ 可逼近这个界。由反射对称性得 $x<0$ 时 $Mf(x)=1/(1-x)$。对 $0<\alpha<1$，超水平集是 $(1-1/\alpha,1/\alpha)$，长度 $2/\alpha-1$。于是 $\alpha|\{Mf>\alpha\}|/\|f\|_1=2-\alpha$，令 $\alpha\downarrow0$ 得出统一弱型常数的下界为2。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

有理数在实线稠密，但可数，因此对每个正长度有限区间 $I$，$|I\cap E|=0$，密度比恒为0。无理点处 $\mathbf1_E(x)=0$，局部绝对偏差积分也为零，故所有无理点都是 Lebesgue 点。有理点处函数值为1，却在几乎处处取0，平均绝对偏差恒为1，故有理点恰为非 Lebesgue 点。该例外集稠密且零测。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

在 Lebesgue 点 $x$，对 $h>0$ 有

$$
\left|\frac{F(x+h)-F(x)}h-f(x)\right|
\le\frac1h\int_x^{x+h}|f(t)-f(x)|\,dt\to0.
$$

左侧差商用 $[x-h,x]$ 上的平均可同理估计，故该点可微且导数为 $f(x)$。若有限个不重叠区间 $(a_j,b_j)$ 的长度和小于 $\delta$，则 $\sum_j|F(b_j)-F(a_j)|\le\int_{\cup_j(a_j,b_j)}|f|$。给定 $\varepsilon$，先取 $M$ 使 $\int_{\{|f|>M\}}|f|<\varepsilon/2$，然后取 $\delta<\varepsilon/(2M)$（选 $M>0$）。余下有界被积函数的积分不超过 $M\delta$，故总和小于 $\varepsilon$，即绝对连续性。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

$\int_{\mathbb R}|f|=2\int_0^1 x^{-1/2}dx=4$。当 $0<r<1$，对称平均为

$$
\frac1{2r}\int_{-r}^r f(x)\,dx
=\frac{4\sqrt r}{2r}=\frac2{\sqrt r}\longrightarrow+\infty.
$$

该极限并非给定的 $f(0)=0$，但 Lebesgue 微分定理只保证 Lebesgue 点几乎处处存在，原点可属于例外零集。在此单点修改有限函数值不改变区间积分。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

对 $0<r<1$，两侧积分相互抵消，故 $(2r)^{-1}\int_{-r}^rf=0$，恰好等于 $f(0)$。但 $|f(t)-f(0)|=1$ 在该区间在原点之外处处成立，平均绝对偏差为1。同时 $(1/r)\int_0^r f=1$，与零点值不同。因此仅检验对称区间的带符号平均可能发生正负部分的抵消，既不能推出平均绝对振荡为零，也不能推出所有含该点的缩小区间的平均一致。

</div>

## 第五十七章

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

每个点只落入一组两两不交集合中的至多一个，故对任意不交族，逐点计权与逐集合求和所得数值相等。因 $X$ 有限，非空两两不交集合至多有限个。于是 $\mu_0$ 是前测度。任意覆盖 $E\subset\bigcup_j A_j$ 都至少包含 $E$ 内的每个点一次，故 $\sum_j\mu_0(A_j)\ge\sum_{x\in E}w_x$；用 $E$ 自身覆盖达到该下界，所以 $\mu^*(E)=\mu_0(E)$。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

若 $E_i$ 可由代数集合逼近，对有限并给定误差限 $\varepsilon$，分别选取 $A_i\in\mathcal A$ 使 $\rho(E_i\triangle A_i)<\varepsilon/m$（$1\le i\le m$）。则

$$
\left(\bigcup_{i=1}^mE_i\right)\triangle
\left(\bigcup_{i=1}^m A_i\right)
\subset\bigcup_{i=1}^m(E_i\triangle A_i),
$$

故误差小于 $\varepsilon$。对可数并 $E=\bigcup_{i\ge1}E_i$，由 $\rho$ 有限及有限并递增到 $E$，选取充分大的 $m$，使有限并未包含部分的测度小于 $\varepsilon/2$，再使有限并的近似误差小于 $\varepsilon/2$。总误差小于 $\varepsilon$，得到可数并封闭性。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

有限个不交集合若全都有限，并仍有限、各赋值为0；若包含一个余有限集合，其余不交集合只能是有限集，并集仍余有限、总赋值为1。因此有限可加。但 $\mathbb N=\bigcup_{j\ge1}\{j\}$ 为不交可数并，左端赋值为1，右端赋值和为0，违反前测度条件。用这组单点集覆盖 $X$，外测度上界为零，故 $\mu^*(X)=0\ne\mu_0(X)=1$。失效的是 57.1 从覆盖的互不相交化 推出原赋值不超过覆盖集合赋值之和的步骤，因为原赋值不能对可数不交并使用可加性。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

设 $\nu(E)=0$ 当 $E$ 可数、$\nu(E)=\infty$ 当 $E$ 不可数。对两两不交的可数族，若每个集合可数，其并也可数，等式两端均为0；若至少一个不可数，其并不可数，等式两端均为无穷。因此 $\nu$ 可数可加。另一种测度令所有非空集的赋值为无穷，亦满足可数可加性。二分代数的每个非空集合含正长度小区间，都是不可数，故两种测度在那里相同。对固定点 $x$，取每级包含 $x$ 的半开网格区间，它们嵌套、长度趋零，交恰为 $\{x\}$，所以单点可表示为代数集合的可数交。两种测度对它的值不同，扩张不唯一。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

设 $N$ 是完整 Carathéodory 可测集族中的零测集，$B\subset N$。外测度单调性给 $\mu^*(B)=0$。对任意 $T$，$\mu^*(T\cap B)=0$，且由单调性与次可加性 $\mu^*(T)=\mu^*(T\setminus B)$，于是 $B$ 满足 Carathéodory 可测等式且测度零。这证明完备。若预先把定义域限制为 Borel 集，零测集的任意子集未必是 Borel 集：例如 Cantor 集有连续统多点、子集数量严格超过全部 Borel 集的数量，所以它有非 Borel 子集。限制测度的定义域未必包含这些集合，因此需要进一步完备化。

</div>

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

独立性给 $P(x_1=x_3=1)=q_1q_3=2/9$。在二维边缘概率表中，将 $p_2(1,x_2)$ 对第二位求和得到 $q_1((1-q_2)+q_2)=1/3$；在三维概率表中，新增因子 $(1-q_3)+q_3=1$，故得到相同的 $1/3$。同一个柱集由不同长度前缀的概率表计算时具有相同的概率。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

前 $n$ 位全零的概率为 $\prod_{j=1}^n(1-q_j)$，这些事件递减至仅包含全零无限序列的单点集，由概率的从上连续性得无穷乘积极限。各 $q_j<1$ 时且任何有限因子非零，取对数可见乘积严格正当且仅当 $\sum_j-\log(1-q_j)<\infty$。由于 $-\log(1-q)\ge q$ 对 $0\le q<1$ 成立，后者推出 $\sum q_j<\infty$。反过来若 $\sum q_j<\infty$，则 $q_j\to0$，故充分大的下标对应的项都满足 $-\log(1-q_j)\le2q_j$；前有限项之和有限，因此对数和有限。若某个 $q_j=1$，对应因子为零，全零序列的概率必为零，无论其余参数之和是否有限。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

在增加一个坐标后的概率表中，全零前缀仅在延拓为全零前缀时具有非零质量 $1-p$；全一前缀仅在延拓为全一前缀时具有非零质量 $p$；其余前缀的所有延拓概率均为零。因此对新增坐标求和后得到上一层边缘分布，扩张定理给出唯一概率。对每个 $n$，前 $n$ 位全相同的事件概率一，其交集概率仍为1，所以整条序列几乎必然是两个常值序列之一。对第一、二位，$P(x_1=x_2=1)=p$，而边缘概率乘积为 $p^2$；$0<p<1$ 时不相等，故并不独立。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

同一个事件 $x_1=0$ 若由一维边缘分布计算，应有概率 $1/2$；若由二维分布求边缘，则为 $p_2(0,0)+p_2(0,1)=1+0=1$。边缘一致性等式 $p_1(0)=\sum_{e\in\{0,1\}}p_2(0,e)$ 直接失败。即使两个分布各自都是归一化的概率分布，若不满足边缘一致性，就不能作为同一个乘积概率测度的边缘分布。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

二进制表示的歧义只出现在某一位之后全零或全一的情形：若两条序列在第一个不同的坐标处取值不同，后续所有较小位的和必须恰好抵消该坐标的二进制位权差，于是必须有一条尾部全一、另一条全零。这样的最终全零或全一序列由有限前缀和尾部常值确定，至多可数。每条给定序列的概率为 $\lim_n2^{-n}=0$，故歧义序列集合概率零。

区间 $[1/4,3/4)$ 由两个长度 $1/4$ 的二进半开网格区间组成，各区间的概率为 $1/4$，故所求是 $1/2$。对 $1/3$ 令 $k_n=\lfloor2^n/3\rfloor$，用前 $k_n$ 个二分网格区间与前 $k_n+1$ 个网格区间夹逼事件 $Z\le1/3$，得到

$$
k_n/2^n\le P(Z\le1/3)\le(k_n+1)/2^n.
$$

两端均趋于 $1/3$，故第二个所求概率为 $1/3$。

</div>

## 第五十九章

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**解答。** 若 $E\triangle A\subset N$，其中 $A,N\in\mathcal A$ 且 $\mu(N)=0$，则 $A_-=A\setminus N\subset E\subset A\cup N=A_+$，并且 $A_+\setminus A_-\subset N$，故差的测度为零。反之，若满足夹层表示，则 $E\triangle A_-=E\setminus A_-\subset A_+\setminus A_-$，即对称差表示。任意扩张原测度的完备测度空间均包含 $A_-,A_+$ 以及两者之差的所有子集，因此包含 $E$。又 $\mu(A_+)=\mu(A_-)$，由单调性，扩张测度在 $E$ 上只能等于 $\mu(A_-)$。即使两端测度同为无穷，该夹逼仍成立，因为内层集合的测度已为无穷。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**解答。** 由定义取原可测代表 $B_i$ 与零集 $N_i$，使 $E_i\triangle B_i\subset N_i$。令 $N=\bigcup_jN_j$，它仍为原可测零集。取 $A_i=B_i\setminus N$，则在 $N$ 外 $A_i$ 与 $E_i$ 相等，而 $A_i$ 在 $N$ 内均为空，故 $A_i$ 两两不交。并且 $E_i\triangle A_i\subset N$，故 $\bar\mu(E_i)=\mu(A_i)$。由于 $(\bigcup_i E_i)\triangle(\bigcup_i A_i)\subset N$，由此得到

$$
\bar\mu\Big(\bigcup_i E_i\Big)
=\mu\Big(\bigcup_i A_i\Big)=\sum_i\mu(A_i)=\sum_i\bar\mu(E_i).
$$

这也说明若直接采用任意可测代表而不除去共同例外零集，可能无法保证它们两两不交。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**解答。** 由 $\nu$ 的 $\sigma$ 有限性，存在 $Y_j\in\mathcal B$ 满足 $\nu(Y_j)<\infty$ 且 $Y=\bigcup_j Y_j$。各矩形 $N\times Y_j$ 的测度为 $\mu(N)\nu(Y_j)=0$，其中第二因子测度是有限实数。由可数次可加性，

$$
(\mu\otimes\nu)(N\times Y)
=(\mu\otimes\nu)\Big(\bigcup_jN\times Y_j\Big)
\le\sum_j0=0.
$$

因此结论无需直接计算形式上的 $0\cdot\infty$。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**解答。** 对任意完备因子可测的 $A',B'$，选择原域代表 $A,B$ 与零集 $N,M$，使 $A'\triangle A\subset N$、$B'\triangle B\subset M$。两个矩形的对称差包含于 $(N\times Y)\cup(X\times M)$，由上一题，右侧为原乘积可测零集。因此完备原乘积测度在 $A'\times B'$ 上取值为原矩形 $A\times B$ 的测度，即 $\bar\mu(A')\bar\nu(B')$（零乘无穷按零约定）。该值等于完备因子乘积测度的矩形值。两测度均定义于 $\overline{\mathcal A}\otimes\overline{\mathcal B}$；由于各原因子空间均有有限测度集合的可数覆盖，有限测度矩形可数覆盖整个乘积。在每个有限矩形的限制上应用 $\pi$–$\lambda$ 唯一性，再使用有限矩形的可数覆盖与测度的从下连续性，便得到两测度在全部生成的 $\sigma$ 代数上一致。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**解答。** 选择非 Lebesgue 可测集 $S\subset[0,1]$，令 $E=\{0\}\times S$。原乘积可测零集 $\{0\}\times[0,1]$ 包含 $E$，故 $E$ 属于完备乘积域且为零测集。若 $E\in\mathcal L\otimes\mathcal L$，则其固定横坐标 $x=0$ 的竖直截面 $E_0$ 应属于 $\mathcal L$（矩形的截面可测，该性质对生成的 $\sigma$ 代数中的所有集合成立）。但是 $E_0=S$ 不可测，矛盾。这说明两个因子完备并不足以保证原乘积测度完备。

</div>

## 第六十章

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**解答。** 对完备可测 $f$ 与每个有理数 $q$，由完备化定义选取 $A_q,N_q\in\mathcal D$，满足 $\lambda(N_q)=0$ 且 $\{f>q\}\triangle A_q\subset N_q$。记 $N=\bigcup_{q\in\mathbb Q}N_q$，则 $N$ 是原域可测零集。令 $g(z)=\sup\{q:z\in A_q\}$，约定空集上确界为 $-\infty$。因为 $\{g>r\}=\bigcup_{q>r,\ q\in\mathbb Q}A_q$，$g$ 原域可测。对 $z\notin N$，其有理数集合正是 $\{q\in\mathbb Q:q<f(z)\}$，上确界等于 $f(z)$，包括正、负无穷的情形。因此 $g=f$ 在 $N$ 外，无需假设原函数的各水平集属于 $\mathcal D$。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**解答。** 由原乘积可测集合的截面性质，$N_x\in\mathcal B$ 对每个 $x$ 成立。原域 Tonelli 给 $x\mapsto\nu(N_x)$ 为 $\mathcal A$ 可测的非负函数，且

$$
\int_X\nu(N_x)\,d\mu(x)=\lambda(N)=0.
$$

因此 $A_0=\{x:\nu(N_x)>0\}$ 是原域可测零集。对 $x\notin A_0$，有 $\nu(N_x)=0$。对 $N_x$ 的任意子集，都必属于 $\bar{\mathcal B}$ 且为零测；若 $\mathcal B$ 本来完备，它也属于 $\mathcal B$；如果不完备，一般不能保证这一点（但特定零测截面的全部子集仍可能属于 $\mathcal B$）。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**解答。** 取 $f$ 的原乘积可测代表 $g$，两者只在原乘积零集 $N$ 内可能不同。由于 $f$ 绝对可积，$g$ 也绝对可积；若在零集上有无穷值，可将该原可测零集上的值改为零。对 $|g|$ 应用 Tonelli 得

$$
\int_X\left(\int_Y|g_x|\,d\nu\right)d\mu
=\int |g|\,d\lambda=\int|f|\,d\bar\lambda<\infty.
$$

故另有一个 $\mathcal A$ 可测零集 $B_0$，使截面 $g_x$ 在该集之外绝对可积。上一题还给 $A_0$，保证 $N_x$ 在该例外集之外具有零测度。于是在 $A_0\cup B_0$ 之外，$f_x$ 对 $\bar{\mathcal B}$ 可测且绝对可积，并且其积分等于 $\int g_x\,d\nu$。该积分具有 $\mathcal A$ 可测的可积版本（在原域可测的例外零集上将相应截面积分的版本取为零），故使用该版本计算外层积分，由对 $g$ 的正负部逐项应用 Tonelli 得 $\int f\,d\bar\lambda=\int_X(\int_Y f_x\,d\bar\nu)\,d\bar\mu$。交换因子同理。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**解答。** 固定 $x=0$ 时，竖直截面 $E_x=S$ 不可测；固定 $x\ne0$ 时，为空集，测度零。固定纵坐标 $y$ 时，水平截面若 $y\in S$ 则为 $\{0\}$，否则为空集，均可测且测度零。因此对 $1_E$ 先积分 $y$ 时，截面积分在 $[0,1]\setminus\{0\}$ 恒零，取全域零函数为可测版本。先积分 $x$ 则每个截面积分都为零。两种累次积分与整体积分均为零；不要求为不可测的例外截面定义截面积分。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**解答。** 固定 $x$ 后截面为 $\{x\}$ 或空集，固定 $y$ 也同理。定义 $d(x)=(x,x)$，它对原乘积 $\mathcal L\otimes\mathcal L$ 可测，因为矩形 $A\times B$ 的逆像是 $A\cap B\in\mathcal L$，且逆像保持取补和可数并。若 $F$ 属于原乘积 σ 代数，则 $d^{-1}(F)=S$ 必可测，矛盾。另一方面主对角线 $\Delta$ 为原乘积可测零集（可用截面公式或通过二等分网格矩形的覆盖验证），$F\subset\Delta$，所以必在原乘积完备化内，测度为零。所有截面均可测不足以推出未完备的乘积可测性。

</div>

## 第六十一章

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**解答。** 因 $\|f_n\|_\infty=1/n\to0$，对任意固定阈值 $\eta>0$，当指标充分大时相应超水平集为空集，所以在整个空间上依测度收敛于零。若 $M\ge1$，每个高度尾 $\int_{\{|f_n|>M\}}|f_n|$ 都为零，故一致可积。对固定 $k$，当 $n>k$ 时

$$
\int_{(k,\infty)}|f_n|=\frac{n-k}{n}\longrightarrow1.
$$

故补集上积分的上确界为 1，不具积分紧性。而各个范数 $\|f_n\|_1=1$，故不在 $L^1$ 中收敛于零。此例的积分范数不收敛源于积分质量分布于不断扩大的区域，而非函数值增大导致的集中。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**解答。** 对任意 $\eta>0$，当 $n>\eta$ 时超水平集 $(0,1/n)$ 的测度为 $1/n\to0$，故全局依测度趋于零。所有函数均支撑于 $[0,1]$，所以当 $k=1$ 时及以后，补集上的积分为零，具有积分紧性。但对任意 $M$，取整数 $n>M$，就有 $\int_{\{|f_n|>M\}}|f_n|=1$，故不一致可积。各函数的 $L^1$ 范数仍为一，不收敛于零（积分范数意义）。此例的积分质量集中于测度趋于零的集合，与上一题积分质量分散于不断扩大的集合不同。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**解答。** 取 $k$ 使 $\rho(k)<1$，取 $M$ 使 $\tau(M)<1$。在 $E_k$ 内按 $|f|\le M$ 或 $|f|>M$ 分解积分，得到

$$
\int_X|f|\le M\mu(E_k)+\tau(M)+\rho(k)<M\mu(E_k)+2.
$$

故所有成员的范数一致有界。对任意 $\epsilon>0$，先选 $M>0$ 使 $\tau(M)<\epsilon/2$，再令 $\delta=\epsilon/(2M)$，则 $\mu(A)<\delta$ 时

$$
\int_A|f|\le M\mu(A)+\tau(M)<\epsilon.
$$

反向若范数的一致上界为 $C$，则 $\mu(\{|f|>M\})\le C/M$。积分的一致绝对连续性意味着这些集合的截尾积分一致趋于零，故得高度一致可积。然而两个条件不保证积分紧性；取第 1 题的 $n^{-1}1_{[0,n]}$ 就是反例。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**解答。** 固定 $m>k$，由于 $f_n$ 在 $E_m$ 上的有限测度空间的 Vitali 定理给出 $\|f_n-f\|_{L^1(E_m)}\to0$，故

$$
\left|\int_{E_m\setminus E_k}|f_n|-\int_{E_m\setminus E_k}|f|\right|
\le\int_{E_m}|f_n-f|\longrightarrow0.
$$

左侧差的第一项积分不超过 $\rho(k)$。取极限得到 $\int_{E_m\setminus E_k}|f|\le\rho(k)$ 对每个 $m>k$ 成立。集合 $E_m\setminus E_k$ 递增到 $X\setminus E_k$，对非负函数 $|f|$ 使用单调收敛即可得 $\int_{X\setminus E_k}|f|\le\rho(k)$。单调收敛定理允许积分取无穷值；对充分大的穷尽集，该尾部的积分具有有限上界，结合局部可积性即得全局可积性。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**解答。** 设原穷尽列为 $E_k$、新穷尽列为 $G_m$。给定 $\epsilon>0$，先取 $k$ 使 $\sup_f\int_{X\setminus E_k}|f|<\epsilon/2$。高度一致可积蕴含积分的一致绝对连续性：存在 $\delta>0$，$\mu(A)<\delta$ 时 $\sup_f\int_A|f|<\epsilon/2$。因 $\mu(E_k)<\infty$ 且 $G_m\uparrow X$，由测度从上连续性，$\mu(E_k\setminus G_m)\to0$。取充分大的 $m$ 使该测度小于 $\delta$，则

$$
\int_{X\setminus G_m}|f|
\le\int_{X\setminus E_k}|f|+\int_{E_k\setminus G_m}|f|<\epsilon.
$$

上述估计对所有更大的 $m$ 均成立，故新穷尽列的补集上的积分也一致趋于零。高度一致可积本身不涉及穷尽，故保持不变。

</div>

## 第六十二章

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**解答。** 对 $m\ge k$，若 $h\in L^\infty(E_k)$，将其零延拓至 $E_m$ 得一个有界测试。因为同一子列在 $E_k,E_m$ 上分别弱收敛，故 $\int_{E_k}h u_k=\int_{E_k}h u_m$。取 $h=\operatorname{sgn}(u_k-u_m)$，得 $\int_{E_k}|u_k-u_m|=0$，故局部极限几乎处处相容。取 $E_0=\varnothing$，定义 $u|_{E_j\setminus E_{j-1}}=u_j$。如此定义的函数可测。在任给 $E_k$ 内只含有限多个差集 $j\le k$，每个差集上的 $u_j$ 均几乎处处等于 $u_k$ 的限制，由有限零集的并仍为零集，$u=u_k$ 在 $E_k$ 几乎处处成立。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**解答。** 对 $m>k$，取局部有界测试 $h=\operatorname{sgn}(u)1_{E_m\setminus E_k}$ 于 $E_m$ 上。由局部弱收敛，

$$
\int_{E_m\setminus E_k}|u|
=\lim_n\int_{E_m\setminus E_k}\operatorname{sgn}(u)g_n
\le\rho(k).
$$

由单调收敛定理，左端随 $m\to\infty$ 趋于补集上的积分，故 $\int_{X\setminus E_k}|u|\le\rho(k)$。对于 $h\in L^\infty(X)$，在 $E_k$ 上的积分趋于零；补集上的积分差满足

$$
\left|\int_{X\setminus E_k}(g_n-u)h\right|
\le\|h\|_\infty\left(\int_{X\setminus E_k}|g_n|+\int_{X\setminus E_k}|u|\right)
\le2\|h\|_\infty\rho(k).
$$

先取 $k$ 使右端任意小，再取充分大的 $n$，便得到原空间上的测试函数的收敛。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**解答。** 若紧性失败，存在 $\epsilon>0$ 使每个 $k$ 都有 $\sup_n\int_{X\setminus E_k}|v_n|>2\epsilon$。若某个 $k_0$ 只有有限多个 $n$ 满足 $\int_{X\setminus E_{k_0}}|v_n|\ge\epsilon$，其余项在任何更大区域外也小于 $\epsilon$；该有限多个序列项因各自可积，同样能通过增大穷尽集使补集上的积分均小于 $\epsilon$。这会导致某个 $k$ 的尾部上确界不超过 $\epsilon$，矛盾。故每步均可取指标任意大的满足下界的函数。所构造测试函数在所选差集上的积分等于该差集上的绝对值积分，至少外尾 $\epsilon$ 减最后外尾 $\epsilon/4$，即至少 $3\epsilon/4$；此前各差集的总积分绝对值小于 $\epsilon/4$，此后各差集积分之和的绝对值不超过剩余外尾、小于 $\epsilon/4$。最终整个积分严格大于 $\epsilon/4$。因为最终构造的 $h$ 是同一个全局有界测试，这与弱收敛到零矛盾。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**解答。** 取 $f_n=1_{[n,n+1)}$，各范数均为 1且若 $M\ge1$，截尾积分恒为零，所以一致可积。在 $E_k=[0,k]$ 之外，任意 $n>k$ 的函数的积分均为 1，故积分紧性失败；同一结论对任意子列均成立，因为其索引趋无穷。由 62.3，弱收敛序列必积分紧，因此不存在 $L^1$ 弱收敛子列。逐点极限虽然是零，却不能独自推出弱收敛（常数测试 $h=1$ 始终给出积分为 1）。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**解答。** 对给定 $\epsilon>0$，弱收敛序列的积分紧性允许选择一个有限测度区域 $E_k$，使 $\sup_n\int_{X\setminus E_k}|f_n|<\epsilon/2$。将 $f_n$ 限制于 $E_k$ 仍弱收敛，因为该区域的有界测试可以零延拓至原空间。有限测度上的 Dunford–Pettis 判据表明限制序列一致可积，故取 $M$ 足够大使 $\sup_n\int_{E_k\cap\{|f_n|>M\}}|f_n|<\epsilon/2$。将两部分相加，

$$
\sup_n\int_{\{|f_n|>M\}}|f_n|
\le \sup_n\int_{E_k\cap\{|f_n|>M\}}|f_n|+\sup_n\int_{X\setminus E_k}|f_n|<\epsilon.
$$

有限测度判据控制穷尽集上的截尾积分，积分紧性控制补集上的积分；合并两者即得全局一致可积性。

</div>

## 第六十三章

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**解答。** 因 $0\le a_n(1)\le M$，由 Bolzano–Weierstrass 取一个指标无限子集 $I_1$，使沿该指标集的 $a_n(1)$ 收敛。在 $I_1$ 中再取无限子集 $I_2$ 使 $a_n(2)$ 收敛，依次得到 $I_1\supset I_2\supset\cdots$。逐次从 $I_j$ 选严格增大的指标 $n_j$，对任何固定的 $k$，当 $j\ge k$ 都有 $n_j\in I_k$，故沿所得子列 $a_{n_j}(k)$ 收敛。若 $\alpha=0$，对任意 $\varepsilon>0$，取 $k$ 使 $a(k)<\varepsilon/2$，再取 $j_0$ 使 $j\ge j_0$ 时 $a_{n_j}(k)<\varepsilon$。对有限个 $j<j_0$，各自的 $L^1$ 尾积分趋零，故有统一适用的更大整数 $K\ge k$，使这些尾积分也小于 $\varepsilon$。后续项由尾积分单调性仍满足同样界。于是 $\sup_j a_{n_j}(K)\le\varepsilon$，即截尾积分一致趋于零。对任何可测 $A$，

$$
\int_A|f_{n_j}|\le K\mu(A)+\int_{\{|f_{n_j}|>K\}}|f_{n_j}|,
$$

结合一致 $L^1$ 上界得一致可积。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**解答。** 对固定整数 $K_j\ge2^j(M+1)$，利用 $a_n(K_j)\to a(K_j)$ 取充分大的 $n_j$ 使 $|a_{n_j}(K_j)-a(K_j)|\le1/j$。于是 $K_j\mu(E_j)\le\int_{E_j}|f_{n_j}|\le M$，可得 $\mu(E_j)\le2^{-j}$。集中部分的范数为 $a_{n_j}(K_j)$，它与 $a(K_j)$ 的差趋零且 $a(K_j)\to\alpha$。当 $1\le k\le K_j$ 时，

$$
\{|g_j|>k\}=\{k<|f_{n_j}|\le K_j\},
$$

故 $\int_{\{|g_j|>k\}}|g_j|=a_{n_j}(k)-a_{n_j}(K_j)\to a(k)-\alpha$。这里先取得每个整数阈值上的共同收敛，再对规定的 $K_j$ 取充分大的 $n_j$。若无这种指标选取，固定阈值上的收敛未必蕴含变动阈值处的收敛。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**解答。** 设 $\sup_n\|f_n\|_p^p=C<\infty$。由 Hölder 不等式，$\|f_n\|_1\le\mu(\Omega)^{1-1/p}\|f_n\|_p$，所以一般 $L^1$ 一致有界假设成立。在 $\{|f_n|>k\}$ 上有 $|f_n|\le |f_n|^p/k^{p-1}$，故

$$
a_n(k)\le Ck^{1-p}.
$$

该上界对所有 $n$ 同时成立，沿在每个固定阈值上收敛的共同子列取极限得 $a(k)\le Ck^{1-p}$，所以 $\alpha=0$。事实上原列本身已经一致可积，由 Dunford–Pettis 可直接抽取弱收敛子列，无须删除小测度区域。有限测度的假设在从 $L^p$ 控制得到 $L^1$ 范数一致有界时使用。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**解答。** 函数在 $(0,1/n)$ 上为 $1+n$，其余地方为一。对整数 $k\ge1$，

$$
a_n(k)=
\begin{cases}
1+1/n,& k<n+1,\\
0,& k\ge n+1.
\end{cases}
$$

故固定 $k$ 的极限是一，$\alpha=1$。以 $K_j=2^j$、$n_j=2^{2j}$，有 $E_j=(0,2^{-2j})$（忽略端点），截断部分 $g_j$ 在其外等于一，$\|g_j-1\|_1=2^{-2j}$，集中项 $r_j$ 的范数为 $1+2^{-2j}\to1$。若有弱收敛子列 $f_{n_j}\rightharpoonup u$，对任意固定 $m\ge1$、任取支撑于 $(1/m,1]$ 的有界测试函数，充分大 $j$ 时积分等于该测试函数的积分，故 $u=1$ 几乎处处于 $(1/m,1]$。这些集合的可数并覆盖 $(0,1]$，故 $u=1$ 几乎处处。但取常数函数一为测试函数可得 $\int u=\lim_j\int f_{n_j}=2$，与 $\int u=1$ 矛盾。因此整个空间上没有弱收敛子列。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**解答。** 由 $\sum_j\mu(E_j)<\infty$，对尾并集 $A_m=\bigcup_{j\ge m}E_j$ 有 $\mu(A_m)\le\sum_{j\ge m}\mu(E_j)\to0$，故 $\mu(\bigcap_m A_m)=0$。在该零测集之外，每个点只属于有限多个 $E_j$，其 $r_j$ 最终为零，因此几乎处处收敛于零。若 $f_{n_j}\ge0$，则 $g_j,r_j\ge0$，且 $\int r_j=\|r_j\|_1\to\alpha$。对再抽取得到的弱收敛 $g_j\rightharpoonup g$，以常数函数一为测试函数可得 $\int g=\lim_j\int g_j$。结合 $\int f_{n_j}\to L$，得到

$$
\int g=L-\alpha.
$$

故原序列的积分极限与咬截极限积分之差等于该子列集中部分的总质量极限 $\alpha$。当函数有符号时，$\|r_j\|_1$ 不等于 $\int r_j$，不能直接将此公式推广至有符号函数。

</div>

## 第六十四章

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**解答。** 对复数 $a,b$，

$$
|a+b|^2-|a|^2=2\operatorname{Re}(a\overline b)+|b|^2.
$$

由 $|\operatorname{Re}(a\overline b)|\le |a||b|$ 及平方非负 $(\sqrt\varepsilon |a|-|b|/\sqrt\varepsilon)^2\ge0$，

$$
\left||a+b|^2-|a|^2\right|
\le2|a||b|+|b|^2
\le\varepsilon|a|^2+(1+\varepsilon^{-1})|b|^2.
$$

故所给常数满足要求。实数情形直接使用交叉项 $2ab$；复数情形不能省略共轭及实部。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**解答。** 由 Fatou 引理，$f\in L^p$；设 $a_n=f_n-f$、$H_n=|f_n|^p-|a_n|^p-|f|^p$。$a_n$ 在 $L^p$ 中有界且几乎处处趋零，$H_n$ 也几乎处处趋零。用 64.1，

$$
|H_n|\le\varepsilon |a_n|^p+(C_{\varepsilon,p}+1)|f|^p.
$$

令 $v_n=(|H_n|-\varepsilon |a_n|^p)_+$，则 $v_n\to0$ 几乎处处，而且由固定的可积函数 $(C_{\varepsilon,p}+1)|f|^p$ 控制。故 $\int v_n\to0$，从 $\int |H_n|\le\varepsilon\|a_n\|_p^p+\int v_n$ 得

$$
\limsup_n\int|H_n|\le\varepsilon\sup_n\|a_n\|_p^p.
$$

这对每个正 $\varepsilon$ 都成立，所以左端为零，得到 $L^1$ 分裂误差收敛及范数分裂。原序列的 $|f_n|^p$ 虽然积分具有一致上界，却未必存在一个支配全部项的可积函数；引理的关键就是从 $H_n$ 中分离出积分可任意小的部分，进而对剩余部分使用支配收敛。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**解答。** 由引理，

$$
\|f_n-f\|_p^p=\|f_n\|_p^p-\|f\|_p^p+o(1).
$$

当原序列的范数趋于极限函数的范数，右端趋于零，从而 $\|f_n-f\|_p\to0$。反之若强收敛，则 $|\|f_n\|_p-\|f\|_p|\le\|f_n-f\|_p$，也趋零。这个证明不使用一致凸性，甚至不需要空间的测度有限；使用的是几乎处处收敛和范数的一致上界，故在 $p=1$ 也有效。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**解答。** 取 $p=2$，误差 $a_n=\sqrt n\,\mathbf{1}_{(0,1/n)}$，故 $\|a_n\|_2^2=1$。原函数平方积分为

$$
1-\frac1n+\frac1n(1+\sqrt n)^2=2+\frac2{\sqrt n}.
$$

而极限平方积分为一，因此范数分裂的余项为 $2/\sqrt n\to0$。由于误差范数恒为一，不存在强收敛。取 $p=1$，原函数、极限函数及误差函数均非负，$|f_n|=|f|+|a_n|$ 逐点成立，所以分裂余项恒为零，而误差的 $L^1$ 范数仍恒为一，同样不强收敛。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**解答。** 任取原序列的一个子列，仍依测度收敛于 $f$。进一步选严格增大的指标 $n_j$，使

$$
\mu(\{|f_{n_j}-f|>1/j\})\le2^{-j}.
$$

因这些集合的测度可求和，由第一 Borel–Cantelli 引理得 $f_{n_j}\to f$ 几乎处处。沿此子列由 Fatou 得 $f\in L^p$（因此对原序列和所有子列都可定义分裂误差），再由 Brezis–Lieb 引理有 $\|f_{n_j}\|_p^p-\|f_{n_j}-f\|_p^p-\|f\|_p^p\to0$。若原序列的分裂误差不趋于零，可找到一条误差绝对值具有正下界的子列，将刚才抽取应用于该子列即矛盾。因此整列分裂误差趋零。

另一方面，$f_n=\mathbf{1}_{(n,n+1)}$ 在实线上逐点趋于零，而 $\mu(\{|f_n|>1/2\})=1$ 对所有 $n$ 成立，故不在原空间上依测度收敛于零。它在每个固定有界区间上依测度趋零，但这不是全空间定义。

</div>

## 第六十五章

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**解答。** 对正测度集合 $E$，若已有 $\mu(E)\le\varepsilon$，取原集合即可。否则由无原子定义有可测 $B\subset E$ 使 $0<\mu(B)<\mu(E)$，于是 $E\setminus B$ 也有正测度。选两者中测度较小者作为新集合，其测度为正且不超过 $\mu(E)/2$。只要它的测度仍超过 $\varepsilon$，继续同样操作。经过 $k$ 步后，当前集合的测度为正且不超过 $2^{-k}\mu(E)$；取足够大的整数 $k$ 即可。这里并没有要求 $B$ 或其补集恰好取得一半，而只是取任意两个均正的部分并选择较小者。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**解答。** 对 $0<t<\mu(E)$，设 $F_0=\varnothing$。若 $d_j=t-\mu(F_j)>0$，令 $s_j$ 为剩余集合中所有测度不超过 $d_j$ 的可测子集的测度上确界。由任意小正测度子集存在性，$s_j>0$；取其中 $B_j$ 使 $\mu(B_j)>s_j/2$，并令 $F_{j+1}=F_j\cup B_j$。每一步 $\mu(F_{j+1})\le t$。若没有任何一步达到 $t$，令 $s=\mu(\bigcup_jF_j)$。若 $s<t$，取一个包含于 $E\setminus\bigcup_j F_j$ 的可测正测度集 $B_*$，使 $\mu(B_*)\le t-s$。对每一步，$B_*$ 均满足剩余集和测度不超过缺额的要求，故 $s_j\ge\mu(B_*)$。于是

$$
\mu(F_k)=\sum_{j=0}^{k-1}\mu(B_j)>k\mu(B_*)/2,
$$

与 $\mu(F_k)\le t$ 对充分大的 $k$ 矛盾。故极限为 $t$，递增集合列的并集就是所求集合。此处若直接援引精确分割性质来断言上确界达到，就会循环论证；任何正的上确界均允许选取测度超过其一半的集合，已经足以给出矛盾。定理证明后，才可知每个这样的缺额 $d_j$ 都能在剩余集中实现，即 $s_j=d_j$ 且上确界确实达到。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**解答。** 由题设无原子性与精确分割定理，先取 $E_1\subset E$ 使 $\mu(E_1)=1/3$，剩余测度为 $2/3$。在剩余集上的限制测度仍无原子，因此再取 $E_2$ 使其测度为 $1/5<2/3$。最后令 $E_3=E\setminus(E_1\cup E_2)$，得

$$
\mu(E_3)=1-\frac13-\frac15=\frac7{15}.
$$

三个集合互不相交且并为 $E$。该例说明无原子测度可按任意非负目标测度分割，而不仅限于特定比例。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**解答。** 对固定无限二进制序列 $(b_k)$，其原像为 $\bigcap_{m\ge1}E_{b_1\cdots b_m}$。这些集合递减且测度为 $2^{-m}$，由有限测度的上连续性，交集测度为零。最终恒零或恒一的全部路径可由其有限前缀和最终的恒定取值确定，因而可数，所以所有这些路径的原像并为零集。

在该零测集之外，$\{U<3/8\}$ 等于前三个长度 $1/8$ 的二进区间的原像之并，每个测度 $1/8$，故测度为 $3/8$。对 $t=1/3$，取二进截断 $t_m=2^{-m}\lfloor2^m/3\rfloor$，则 $t_m\le1/3<t_m+2^{-m}$。因此由二进端点的分布值得

$$
t_m=\mu(U<t_m)\le\mu(U<1/3)\le\mu(U<t_m+2^{-m})=t_m+2^{-m}.
$$

令 $m\to\infty$，两端同趋于 $1/3$，故该概率为 $1/3$。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**解答。** 设有正测度原子 $E$。对任意 $m$，用 $U$ 的二进半开区间原像将空间分为 $2^m$ 个测度为 $2^{-m}$ 的集合，另将端点一的零测原像并入任一块。由于原子定义，每一块与 $E$ 的交集的测度不是零就是 $\mu(E)$；有限可加性保证恰有其中一块的交具有 $\mu(E)$。因此 $\mu(E)\le2^{-m}$ 对所有 $m$ 成立，迫使 $\mu(E)=0$，矛盾。论证不依赖 $U$ 的具体表达式，只依赖其均匀推前分布，故存在正测度原子时不存在具有该分布的可测函数。

</div>

## 第六十六章

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**解答。** 对实 $L^\infty$ 元素 $\theta$，若对所有非负 $g\in L^1$ 有 $\int \theta g\ge0$，则 $\theta\ge0$ 几乎处处；否则某集合 $\{\theta<-\epsilon\}$ 对某个 $\epsilon>0$ 有正测度，取其指标函数作测试函数（有限测度保证其属于 $L^1$）即得负积分。类似地，对 $1-\theta$ 测试，就得 $\theta\le1$ 几乎处处。反之由非负函数积分显然。因此 $K$ 是一族弱星连续实泛函的闭半空间之交，且包含于 $L^\infty=(L^1)^*$ 的闭单位球，由 Banach–Alaoglu 知该单位球弱星紧，故其闭子集 $K$ 也弱星紧。$K$ 的凸性直接由几乎处处不等式在凸组合下的不变性得到。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**解答。** 当 $\theta$ 在正测度集上严格介于零与一之间时，可取正测度集 $D$ 使 $\delta\le\theta\le1-\delta$ 于 $D$。将它分为 $m+1$ 个互不相交的正测度集 $D_j$，因为 $\int_{D_j}f$ 位于 $\mathbb R^m$，多于 $m$ 个向量就有不平凡线性相关关系 $\sum_j c_j\int_{D_j}f=0$（若只取 $m$ 个，它们可能线性无关）。将全部系数乘以同一适当非零常数以保证 $|c_j|\le\delta$，定义 $h=\sum_j c_j\mathbf{1}_{D_j}$。其中至少一个系数非零而相应集合测度正，故 $h$ 在 $L^\infty$ 中非零。$h$ 支撑在 $D$ 且模不超过 $\delta$，于是 $0\le\theta\pm h\le1$。同时 $\int h f=0$，所以 $\int(\theta\pm h)f=\int\theta f=v$。因此两个点都属于 $K_v$，彼此不同且以 $\theta$ 为中点，说明该 $\theta$ 不能成为极点。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**解答。** 取 $E=[1/4,3/4]$。则两个坐标分别为

$$
\int_E1\,dx=\frac12,\qquad
\int_E x\,dx=\frac{(3/4)^2-(1/4)^2}{2}=\frac14.
$$

整个区间的向量积分为 $(1,1/2)$，所以 $E$ 的积分恰为它的一半。一般情形无须存在这种对称区间：Lebesgue 测度无原子，$f$ 的两个坐标可积，故其向量测度值域为紧凸集，且包含零向量以及整个空间的积分向量，中点也在值域中。因此必存在一个可测集实现这个向量，虽然在一般函数和一般无原子空间中未必能写成简单区间。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

**解答。** 将所有可积函数与常数一组成向量函数 $F=(1,f_1,\ldots,f_m)$，记总积分为 $v$。先对全空间应用比例分割结论，得到 $E_1$ 使 $\int_{E_1}F=v/4$。在剩余集合上的总向量积分为 $3v/4$，且其限制测度仍无原子。对该集合应用比例 $4/9$ 的切分，获得 $E_2$ 满足

$$
\int_{E_2}F=\frac49\,\frac34 v=\frac13 v.
$$

令 $E_3$ 为其余部分，则 $\int_{E_3}F=v-v/4-v/3=5v/12$。三个集合互不相交且其并为原空间。由于第一坐标为常数一，各集合的测度也恰好按这些比例分割。该过程对任意实值坐标均适用，因为 Lyapunov 定理不要求坐标积分具有同一符号。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

**解答。** 设两个动作函数为 $f^{(1)},f^{(2)}$，混合权重为 $\theta,1-\theta$，则所需目标向量

$$
v=\int f^{(2)}+\int\theta(f^{(1)}-f^{(2)}).
$$

令 $g=f^{(1)}-f^{(2)}$，它是可积有限维向量函数。由松弛值域与向量测度值域的相等关系，对 $0\le\theta\le1$ 存在可测集合 $E$ 满足 $\int_Eg=\int\theta g$。取 $E_1=E$、$E_2=\Omega\setminus E$，则

$$
\int_{E_1}f^{(1)}+\int_{E_2}f^{(2)}
=\int f^{(2)}+\int_Eg=v.
$$

因此两个动作的情形直接由 Lyapunov 定理得到；多个动作的情形可由 66.4 的同时约束极点方法统一证明，而不能简单地把所有动作混合权重独立地替换为指标函数，因为所得集合还必须互不相交并构成分割。

</div>

## 第六十七章

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

**解答。** 令 $A(t)=\mu(f>t)$。由于 $\mu$ 有限且 $f$ 几乎处处有限，$A(t)$ 在 $t\to-\infty$ 时趋于 $M$，在 $t\to+\infty$ 时趋于零。因 $0<\alpha<M$，$a=\inf\{t:A(t)\le\alpha\}$ 为有限实数。$A$ 非增，所以任意 $t>a$ 满足 $A(t)\le\alpha$，任意 $t<a$ 满足 $A(t)>\alpha$。取 $t=a+1/n$，集合 $\{f>t\}$ 递增到 $\{f>a\}$，故 $\mu(f>a)\le\alpha$。取 $t=a-1/n$，相应集合递减到 $\{f\ge a\}$，由测度的从上连续性得 $\mu(f\ge a)\ge\alpha$。因此若 $\mu(f=a)>0$，设 $\beta=(\alpha-\mu(f>a))/\mu(f=a)\in[0,1]$；否则设 $\beta=0$。权重 $\theta_*=\mathbf1_{\{f>a\}}+\beta\mathbf1_{\{f=a\}}$ 满足 $0\le\theta_*\le1$ 且积分为 $\alpha$。即使等值水平集由原子组成，也可以选取适当的常数权重实现指定积分。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

**解答。** 给定上一题构造的阈值 $a$ 及权重 $\theta_*$，对任何其他满足相同积分约束的可行权重 $\theta$，有 $\int(\theta_*-\theta)=0$。在 $\{f>a\}$ 上 $\theta_*-\theta=1-\theta\ge0$，在 $\{f<a\}$ 上 $\theta_*-\theta=-\theta\le0$，而水平集上 $f-a=0$。所以

$$
\int(\theta_*-\theta)f=\int(\theta_*-\theta)(f-a)\ge0.
$$

由此证明最优性，并给出 $S_f(\alpha)=a\alpha+\int(f-a)_+$。若 $\theta$ 也最优，非负被积函数 $(\theta_*-\theta)(f-a)$ 必几乎处处为零。因此在 $\{f>a\}$ 上 $\theta=1$ 几乎处处、在 $\{f<a\}$ 上 $\theta=0$ 几乎处处，反之这些条件与总积分约束共同保证等号成立。若 $\mu$ 无原子，由精确分割定理在 $\{f=a\}$ 内取子集 $E_0$，使 $\mu(E_0)=\alpha-\mu(f>a)$；令 $E=\{f>a\}\cup E_0$，其指标函数满足上述判据且积分等于 $\alpha$，故为最优指标函数。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

**解答。** 阈值为 $a=1$：函数值严格大于阈值的原子总概率为 $1/2$，函数值不小于阈值的原子总概率为 $5/6$，所需概率 $2/3$ 在两者之间。最优权重在值为三的原子上取一、值为负一的原子上取零；在值为一的原子上取 $\beta$，由

$$
\frac12+\frac13\beta=\frac23
$$

得 $\beta=1/2$。故 $S_f(2/3)=3/2+1/6=5/3$。这也等于阈值对偶式 $1\cdot(2/3)+\int(f-1)_+=2/3+1=5/3$。若权重仅允许为指标函数，三个原子概率以六分之一为单位分别为 $3,2,1$，满足测度 $4/6$ 的唯一选取是选取第一和第三个原子，其积分为 $3/2-1/6=4/3<5/3$。这说明阈值松弛与指标选取在有原子的空间中可能有不同的最优值。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

**解答。** 给定 $v$，对于所有 $E$，有 $v\cdot\int_E f=\int_E v\cdot f\le\int(v\cdot f)_+$，取 $E=\{v\cdot f>0\}$ 达到上界。所以 $h_R(v)=\int(v\cdot f)_+$。记 $F=\int f$，取集合补集使 $y=\int_E f$ 对应于 $F-y=\int_{\Omega\setminus E}f$，故平移后的集合 $R-F/2$ 关于原点对称。其支撑函数

$$
h_{R-F/2}(v)=h_R(v)-v\cdot F/2=\tfrac12\int|v\cdot f|,
$$

其中使用 $s_+-s/2=|s|/2$。若空间无原子，第66章保证 $R$ 紧凸。对任意 $z\notin R$，取最近点 $y_0\in R$，存在性由紧性保证。对于任意 $y\in R$，$y_0+s(y-y_0)\in R$（$0\le s\le1$），所以平方距离在 $s=0$ 的右导数非负，即 $(z-y_0)\cdot(y-y_0)\le0$。取 $v=z-y_0\ne0$，就得到 $h_R(v)\le v\cdot y_0<v\cdot z$。因此每个不属于 $R$ 的点均不满足至少一个支撑不等式，证明 $R$ 是所有半空间 $v\cdot y\le h_R(v)$ 的交。这里若不能保证凸性，支撑函数只确定其闭凸包。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

**解答。** 函数 $x^2$ 在 $[0,1]$ 上严格递增，故在测度等于 $1/3$ 的约束下最大积分在 $[2/3,1]$ 达到；最小积分在 $[0,1/3]$ 达到（可对 $-x^2$ 应用最大化结论）。于是

$$
\min\int_E x^2\,dx=\frac1{81},\qquad
\max\int_E x^2\,dx=\frac{1-(2/3)^3}{3}=\frac{19}{81}.
$$

对平移区间 $[b,b+1/3]$，$0\le b\le2/3$，积分 $( (b+1/3)^3-b^3)/3$ 为 $b$ 的连续函数，在两端分别达到上述最小值和最大值。由介值定理，闭区间内的每个积分值均由某个满足测度约束的可测区间实现。

</div>

## 第六十八章

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

**解答。** 记 $B=\|X\|_\infty$。上一章的阈值公式在内部给出 $S_X(a)=\inf_t(C_X(t)+ta)$；在 $0$ 处选 $t=B$，在 $1$ 处选 $t=-B$ 也得到相应端点的最优值。因此作为仿射函数族的逐点下确界，$S_X$ 为凹函数。每个指定积分值 $a$ 都存在最优 $t_a\in[-B,B]$，所以对另一个积分值 $b$，

$$
S_X(b)-S_X(a)\le C_X(t_a)+t_a b-(C_X(t_a)+t_a a)=t_a(b-a)\le B|b-a|.
$$

交换 $a,b$ 可得反向估计，所以 Lipschitz 连续。其次对任意 $\theta\in[0,1]$，有 $\theta(X-t)\le(X-t)_+$，且取 $\theta=\mathbf1_{\{X>t\}}$ 达到。故

$$
C_X(t)=\sup_{0\le\theta\le1}\mathbb E[\theta(X-t)]
=\sup_{0\le a\le1}\left(S_X(a)-ta\right).
$$

第二步按权重的积分 $a$ 将所有可行权重分类，先在固定积分值的权重中取上确界，再对所有积分值取上确界。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

**解答。** 给定积分值 $a$ 时阈值为 $1-a$，故 $S_X(a)=\int_{1-a}^1x\,dx=a-a^2/2$（包括两端点）。计算正部函数的积分得

$$
C_X(t)=
\begin{cases}
1/2-t,&t\le0,\\
(1-t)^2/2,&0<t<1,\\
0,&t\ge1.
\end{cases}
$$

验证对偶式：$S_X(a)-ta=(1-t)a-a^2/2$ 为严格凹的二次函数，顶点为 $a=1-t$。若 $t\le0$，在 $[0,1]$ 上最大值于 $a=1$ 达到，为 $1/2-t$；若 $0<t<1$，顶点在开区间，最大值为 $(1-t)^2/2$；若 $t\ge1$，最大值在零处达到，等于零。与止损变换完全一致。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

**解答。** 选择两变量几乎处处取值于其中的共同紧区间。实值凸函数在该区间连续，可以用节点间的线性插值一致逼近。凸性使各段斜率非减，因此每个折线可表示成 $b+m_0x+\sum_j\gamma_j(x-t_j)_+$：$m_0$ 是首段斜率，$\gamma_j\ge0$ 是第 $j$ 个折点处增加的斜率，选择 $b$ 使首段的截距相同。均值相等保证两个变量的仿射期望相同，每个正部项由假设得到期望不等式，非负组合于是仍保持该不等式。令网格最大间距趋零，在共同区间一致逼近原函数，所以期望也收敛，得到全部实值凸函数的期望比较。均值相等不能省略：若 $X=0$、$Y=1$ 恒成立，则 $(0-t)_+\le(1-t)_+$ 对每个 $t$ 都成立，但对凸仿射函数 $\varphi(x)=-x$，有 $\mathbb E\varphi(X)=0>-1=\mathbb E\varphi(Y)$，故凸序关系不成立。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

**解答。** 两个取值列已按降序排列。$X$ 的部分和为 $3,5,6,6$；$Y$ 的部分和为 $4,5,6,6$。长度小于数列长度的各部分和均满足前者不超过后者，总和相同，所以 $X\preceq_{\mathrm{cx}}Y$。反向不成立，因为第一项的比较为严格不等式。二者均值均为 $6/4=3/2$，二阶矩分别为

$$
\mathbb E X^2=(9+4+1)/4=7/2,\qquad
\mathbb EY^2=(16+1+1)/4=9/2.
$$

因此 $\operatorname{Var}(X)=7/2-9/4=5/4$，$\operatorname{Var}(Y)=9/2-9/4=9/4$，与凸序所蕴含的方差不等式一致。方差单独不能替代所有主序条件。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

**解答。** 条件期望保持均值，且 $Y$ 有界推出 $X$ 有界。对每个 $t$，由 $(Y-t)_+\ge Y-t$ 及非负性，条件期望满足 $\mathbb E[(Y-t)_+\mid\mathcal G]\ge X-t$ 且非负，因此它不小于 $(X-t)_+$。取期望即得 $C_X(t)\le C_Y(t)$，由第3题推出凸序。均值相同，所以

$$
\operatorname{Var}(Y)-\operatorname{Var}(X)
=\mathbb EY^2-\mathbb EX^2
=\mathbb E(Y-X)^2,
$$

因为 $X$ 为有界 $\mathcal G$ 可测函数，有 $\mathbb E[XY]=\mathbb E[X\mathbb E(Y\mid\mathcal G)]=\mathbb EX^2$。方差相等当且仅当 $Y=X$ 几乎处处，此时 $X$ 是 $Y$ 的 $\mathcal G$ 可测版本。反之若 $Y$ 存在这样的可测版本，条件期望保持该版本，故二者几乎处处相同，方差相等。

</div>

## 第六十九章

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

**解答。** 对给定支撑上的联合分布 $\gamma$，矩阵元素 $\gamma_{ij}$ 是事件 $X=x_i,Y=y_j$ 的概率，故非负；两个边缘条件分别规定行和 $a_i$、列和 $b_j$。因 $a_i>0$，$\mathbb P(Y=y_j\mid X=x_i)=\gamma_{ij}/a_i$，所以条件均值要求 $\sum_j y_j\gamma_{ij}=a_i x_i$。反过来若一个矩阵满足上述三组约束与非负性，行和之和为一，故它定义联合概率，并给出题设的边缘与条件均值。对凸 $\varphi$，归一化后的第 $i$ 行权重和为一，因此

$$
a_i\varphi(x_i)\le\sum_j\gamma_{ij}\varphi(y_j).
$$

对 $i$ 求和并利用列和，得到 $\sum_i a_i\varphi(x_i)\le\sum_j b_j\varphi(y_j)$，恰为凸序。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

**解答。** 记 $P=\operatorname{conv}\{c_{ij}\}$，它为非空紧凸集。若 $z_*\notin P$，选 $p_*\in P$ 为距离 $z_*$ 最近的点。对任意 $p\in P$，函数 $\|p_*+s(p-p_*)-z_*\|^2$ 在 $s\in[0,1]$ 上在左端点达到最小值，故其右导数 $2(p_*-z_*)\cdot(p-p_*)\ge0$。取 $\ell(v)=(p_*-z_*)\cdot v$，得 $\ell(z_*)=\ell(p_*)-\|p_*-z_*\|^2<\min_{p\in P}\ell(p)$。以 $u_i,v_j,w_i$ 记线性泛函在对应三个坐标块的系数，$\ell(c_{ij})=u_i+v_j+w_i y_j$。令 $\beta=\min_{ij}\ell(c_{ij})$ 再从所有 $u_i$ 中减去 $\beta$。因为 $\sum_i a_i=1$，调整之后

$$
u_i+v_j+w_i y_j\ge0,\qquad
\sum_i a_i(u_i+w_i x_i)+\sum_j b_jv_j<0.
$$

若同时有可行的非负矩阵 $\gamma$，将第一组不等式分别乘以 $\gamma_{ij}\ge0$ 并相加，利用行和、列和及行矩约束可得第二式左端非负，与其严格负性矛盾。故上述证书蕴含不可行性。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

**解答。** 假设凸序成立而耦合不可行，从上一题可得一组 $u_i,v_j,w_i$ 的严格分离系数。令 $\varphi(t)=\max_i(-u_i-w_i t)$，为有限个仿射函数的最大值，故为实值凸函数。由证书中的逐项不等式得到 $v_j\ge -u_i-w_i y_j$ 对每个 $i$ 成立，故 $v_j\ge\varphi(y_j)$。又 $\varphi(x_i)\ge-u_i-w_i x_i$，故 $u_i+w_i x_i\ge-\varphi(x_i)$。因两组概率均非负，

$$
\sum_i a_i(u_i+w_i x_i)+\sum_j b_jv_j
\ge-\int\varphi\,d\mu+\int\varphi\,d\nu\ge0.
$$

最后一步由凸序得到，该结果与证书左端严格为负矛盾。故目标向量必属于对应凸包，故存在满足行和、列和及行矩约束的非负矩阵。由第1题知该矩阵定义鞅耦合。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

**解答。** 设给定 $X=x$ 时 $Y=2$ 的概率为 $p(x)$，则 $2p(x)-2(1-p(x))=x$，所以 $p(x)=(x+2)/4$。对于 $x=-1,0,1$ 分别为 $1/4,1/2,3/4$。将各条件概率乘以相应的行概率，得列对应 $-2,2$ 的矩阵

$$
\gamma=\begin{pmatrix}3/16&1/16\\1/4&1/4\\1/16&3/16\end{pmatrix}.
$$

行和依次为 $1/4,1/2,1/4$，列和分别 $3/16+1/4+1/16=1/2$ 与 $1/2$。各行的一阶矩为 $-2(3/16)+2(1/16)=-1/4$、零、$-2(1/16)+2(3/16)=1/4$，正是 $a_i x_i$。因此为鞅耦合。由于每行仅有两个不同的目标值，行和及行矩两条独立线性等式唯一确定该行的两个元素，故整个耦合矩阵也唯一。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

**解答。** 设 $x_1=-2,x_2=2$，$y_1=-1,y_2=1$，四个边缘概率皆为 $1/2$。取 $u_1=u_2=4$、$v_1=v_2=0$、$w_1=4,w_2=-4$。则 $u_i+v_j+w_i y_j$ 对所有 $i,j$ 为零或八，非负；但

$$
\sum_i a_i(u_i+w_i x_i)+\sum_j b_jv_j=(4-8)/2+(4-8)/2=-4<0.
$$

因此给出具体的不可行性证书。由第3题构造的凸函数为 $\varphi(t)=\max(-4-4t,-4+4t)=4|t|-4$。在 $x_i=\pm2$ 处它等于四，在 $y_j=\pm1$ 处等于零，所以 $\int\varphi\,d\mu=4>0=\int\varphi\,d\nu$，故该函数违反凸序所要求的积分不等式。

</div>

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

**解答。** 四个区间的概率均为 $1/4$，而每个条件分布仍为相应区间的均匀分布，所以条件均值分别为 $1/8,3/8,5/8,7/8$。离散变量在这四个点的概率均为 $1/4$。令 $\mathcal G$ 是该四个区间的分割生成的 $\sigma$ 代数，定义离散变量 $X_h=\mathbb E[X\mid\mathcal G]$。因此对任意实值凸函数 $\varphi$，在每个区间分别应用 Jensen 不等式后求和，有 $\mathbb E\varphi(X_h)\le\mathbb E\varphi(X)$。所以它在凸序下不超过原均匀分布。本例中 $\mathbb E X_h=(1+3+5+7)/(8\cdot4)=1/2=\mathbb EX$，且误差几乎处处不超过 $1/8$。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

**解答。** 对区间 $[i/4,(i+1)/4]$，原均匀变量的总概率为 $1/4$。在原变量属于该区间的条件下，两端点的随机舍入权重均是线性函数，平均各为 $1/2$（例如左端平均权重 $4\int_{i/4}^{(i+1)/4}((i+1)/4-y)/(1/4)\,dy=1/2$）。因此每个区间对应的联合分布向左右端点分别贡献概率 $1/8$。内部网格点的概率为相邻两个区间贡献之和，两个外端点的概率仅来自相邻的一个区间，所以

$$
\mathbb P(Y_h=0,1/4,1/2,3/4,1)
=(1/8,1/4,1/4,1/4,1/8)
$$

（等式左侧表示这五个概率依次排列）。概率之和为一，且关于 $1/2$ 对称，均值为 $1/2$。给定 $Y=y$，若 $y$ 在一小区间内，两端点的随机舍入规则使其加权均值为 $y$，所以 $\mathbb E[Y_h\mid Y]=Y$。由条件 Jensen 不等式，$Y\preceq_{\rm cx}Y_h$。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

**解答。** 较小变量 $X$ 按网格单元取条件均值 $X_h$；因单元内所有取值落在闭区间中，均值也在同区间，$|X_h-X|\le h$ 几乎处处。条件均值性质给 $X_h\preceq_{\rm cx}X$。较大变量 $Y$ 按左右端点线性权重随机取 $Y_h$，由权重定义 $\mathbb E[Y_h\mid Y]=Y$，且 $|Y_h-Y|\le h$ 几乎处处，所以 $Y\preceq_{\rm cx}Y_h$。在 $X\preceq_{\rm cx}Y$ 的假设下由凸序的传递性得 $X_h\preceq_{\rm cx}Y_h$，且两者均有限支撑，故有限鞅耦合定理适用。若 $h\to0$，对任何连续测试函数 $\psi$，由其在共同紧区间上的一致连续性得

$$
|\mathbb E\psi(X_h)-\mathbb E\psi(X)|\le\sup_{|s-t|\le h}|\psi(s)-\psi(t)|\to0
$$

对 $Y_h$ 同理。因此原两边缘的离散近似均弱收敛。若将 $X,Y$ 都舍入到最近网格点，则可能改变均值，更不能保证凸函数期望的比较方向；即使网格逐渐细化，有限分布的鞅耦合存在性仍须以每个网格尺度下的凸序关系为前提，不能以极限处的比较代替。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

**解答。** 设 $\gamma_k$ 的第一、第二边缘为 $\mu_k,\nu_k$，各自的弱极限为 $\mu,\nu$。对紧矩形上的函数 $\psi(x)$（$\psi$ 连续），由弱收敛，

$$
\int\psi(x)\,d\gamma=\lim_k\int\psi(x)\,d\gamma_k
=\lim_k\int\psi\,d\mu_k=\int\psi\,d\mu.
$$

由连续测试函数确定概率测度的唯一性，第一边缘即为 $\mu$；对 $\psi(y)$ 类似得到第二边缘 $\nu$。对于任意连续 $\varphi(x)$，鞅条件给 $\int\varphi(x)(y-x)d\gamma_k=0$。紧矩形上被积函数连续且有界，所以取弱极限后该等式仍成立。定义符号测度 $\lambda(E)=\int \mathbf1_E(x)(y-x)d\gamma$，其总变差不超过矩形内 $|y-x|$ 的统一界。所有连续 $\varphi$ 的 $\lambda$ 积分均零，由 Riesz–Markov 唯一性 $\lambda=0$。于是每个 Borel $E$ 上 $\int\mathbf1_E(x)y\,d\gamma=\int\mathbf1_E(x)x\,d\gamma$，即在坐标变量的联合分布下 $\mathbb E[Y\mid X]=X$，从而极限联合分布仍为鞅耦合。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

**解答。** 鞅条件 $\mathbb E[Y\mid X]=X$ 给出 $\mathbb EY=\mathbb EX$ 及 $\mathbb E[XY]=\mathbb E[X\mathbb E(Y\mid X)]=\mathbb EX^2$（有界性保证这些积分有限）。因此

$$
\begin{aligned}
\mathbb E(Y-X)^2
&=\mathbb E Y^2-2\mathbb E XY+\mathbb E X^2\\
&=\mathbb E Y^2-\mathbb E X^2
=\operatorname{Var}(Y)-\operatorname{Var}(X).
\end{aligned}
$$

若两个有界实分布满足凸序且具有相同二阶矩，由 70.4 的存在性定理可得一个鞅耦合。此时右侧为零，非负随机变量 $(Y-X)^2$ 的期望为零蕴含 $Y=X$ 几乎处处，因此两个边缘分布相同。即在凸序成立的前提下，方差相等足以推出分布完全相等，而不只是均值和二阶矩相同。

</div>

## 第七十一章

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

对源分布 $\mu=\sum_i a_i\delta_{x_i}$ 和目标 $\nu$ 的任意耦合 $\gamma$，定义 $\eta_i(B)=\gamma(\{x_i\}\times B)$。因第二边缘为 $\nu$，有 $\sum_i\eta_i=\nu$，故每个 $\eta_i$ 非负并绝对连续于 $\nu$。Radon–Nikodym 密度 $r_i=d\eta_i/d\nu$ 满足 $r_i\ge0,\sum_i r_i=1$ 几乎处处，特别是 $r_i\le1$。第一边缘约束为 $\int r_i\,d\nu=a_i$。在事件 $X=x_i$ 上的条件分布为 $\eta_i/a_i$，由于目标一阶可积，它的条件均值存在，等于 $a_i^{-1}\int yr_i(y)\,d\nu(y)$。故鞅条件等价于 $\int yr_i\,d\nu=a_ix_i$。反之，由满足这些关系的权重组定义 $\gamma(\{x_i\}\times B)=\int_B r_i\,d\nu$ 即得到概率耦合，相应约束分别保证两个边缘及鞅条件。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

在有限测度 $\nu$ 上，$L^\infty(\nu)$ 是 $L^1(\nu)$ 的对偶。权重组每个坐标均满足 $0\le r_i\le1$，故属于有限个对偶单位球的乘积。Banach–Alaoglu 定理及有限乘积紧性表明该乘积空间弱星紧。非负性等价于 $\int r_i g\,d\nu\ge0$ 对任意 $g\in L^1$ 非负成立；和为一等价于 $\int(\sum_i r_i-1)g\,d\nu=0$ 对任意 $g\in L^1$ 成立。两者均是弱星闭条件，且均定义凸集，所以 $K$ 非空、弱星紧凸。由于 $\int|y|\,d\nu<\infty$，恒等函数 $y$ 在 $L^1(\nu)$ 中，质量测试函数一也在其中。故 $r\mapsto((\int r_i)_i,(\int yr_i)_i)$ 的所有坐标均弱星连续，它的有限维像 $C$ 紧且凸。如果没有一阶绝对矩控制，第二组积分未必存在或构成弱星连续的实值函数。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

记 $f_i(y)=u_i+w_i y$。由 $r_i(y)\ge0,\sum_i r_i(y)=1$，有 $\sum_i r_i(y)f_i(y)\le\max_i f_i(y)$。取 $E_i$ 为满足 $f_i(y)>f_j(y)$ 对所有 $j<i$ 且 $f_i(y)\ge f_j(y)$ 对所有 $j>i$ 的点组成的集合，则 $E_i$ 都是 Borel 集且形成分割，取 $r_i=\mathbf1_{E_i}$，上述不等式逐点取等号。积分存在，因为 $\max_i|f_i(y)|\le\max_i|u_i|+\max_i|w_i||y|$。这证明支撑函数公式。若 $\mu\preceq_{\rm cx}\nu$，对任何线性泛函有

$$
\sum_i a_i(u_i+w_i x_i)\le \int\max_i f_i\,d\mu\le\int\max_i f_i\,d\nu=\sup_{z\in C}\ell(z).
$$

其中 $\max_i f_i$ 为凸 Lipschitz 函数。如果目标向量 $z_*$ 不属于紧凸集 $C$，以其最近点 $p$ 构造泛函 $\ell(z)=(z_*-p)\cdot z$，则 $\ell(z_*)=\ell(p)+\|z_*-p\|^2>\sup_{z\in C}\ell(z)$，其中最后的上确界等于 $\ell(p)$ 由平方距离沿线段的单侧导数非负得出。矛盾，故目标向量属于 $C$，由对应权重得到鞅耦合。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

对 Laplace 密度 $\frac12e^{-|y|}$，正负半轴概率均为 $1/2$（零点的概率为零）。由分部积分得 $\int_0^\infty ye^{-y}dy=1$，故

$$
\int_{[0,\infty)} y\,d\nu=\frac12,\qquad
\int_{(-\infty,0)} y\,d\nu=-\frac12.
$$

所定义的 $X$ 等概率取 $-1,1$，并且两个条件事件下的 $Y$ 均值分别为 $-1,1$，等于 $X$。因此这是鞅耦合。对任意凸 Lipschitz 函数应用条件 Jensen 得 $\mathbb E\varphi(X)\le\mathbb E\varphi(Y)$，即 $\tfrac12(\delta_{-1}+\delta_1)\preceq_{\rm cx}\nu$。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

给定 $X=x\in\{-1/2,0,1/2\}$，以概率 $(1+x)/2$ 令 $Y=1$，以概率 $(1-x)/2$ 令 $Y=-1$。两个条件概率均非负且和为一，条件均值为 $x$；又 $\mathbb EX=0$，所以 $\mathbb P(Y=1)=(1+\mathbb EX)/2=1/2$，满足指定的目标边缘分布。具体联合矩阵为

$$
\gamma=\begin{pmatrix}1/4&1/12\\1/6&1/6\\1/12&1/4\end{pmatrix},
$$

列对应 $-1,1$，行对应 $-1/2,0,1/2$。若 $X$ 是 $Y$ 的确定函数，由于 $Y$ 只有两个可能值，$X$ 至多有两个可能值，不可能实现含三个正概率原子的边缘。因此纯化在此不可能；无原子纯化所需的假设不成立，因为 $\nu$ 的两个原子的概率均为 $1/2$。

</div>

## 第七十二章

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

在中心区间 $[-k,k)$ 内，每个分割区间长度不超过 $1/k$，其中 $X_k$ 取条件均值且仍属于相应闭区间内，因此 $|X_k-X|\le1/k$ 几乎处处。两个尾部分割单元的并集 $T'_k=\{X<-k\}\cup\{X\ge k\}$ 属于 $\mathcal G_k$，由 $|X_k|\le\mathbb E[|X|\mid\mathcal G_k]$，

$$
\mathbb E[|X_k|\mathbf1_{T'_k}]\le\mathbb E[|X|\mathbf1_{T'_k}].
$$

故在该并集上的误差绝对值积分不超过 $2\mathbb E[|X|\mathbf1_{T'_k}]$。将中心区间及其补集上的估计相加，利用 $T'_k\subseteq\{|X|\ge k\}$ 得所求。右端由 $X$ 可积而趋于零。任取凸 Lipschitz 函数 $\varphi$，条件 Jensen 给出 $\varphi(X_k)\le\mathbb E[\varphi(X)\mid\mathcal G_k]$，取均值即得所需凸序关系；条件期望的全期望公式还给出 $\mathbb E X_k=\mathbb E X$。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

对 $R>0$，令 $\varphi_R(t)=(|t|-R/2)_+$，它为凸且 Lipschitz，满足 $|t|\mathbf1_{\{|t|>R\}}\le2\varphi_R(t)$。由凸序，

$$
\sup_k\int_{|t|>R}|t|\,d\mu_k\le2\int \varphi_R\,d\mu\longrightarrow0.
$$

此极限由 $\varphi_R(t)\le|t|\in L^1(\mu)$ 及逐点趋零性质得到。对联合测度 $\gamma_k$，设边缘分别为 $\mu_k,\nu_k$，令 $s=|x|+|y|$。若 $s>R$，至少有一个绝对值大于 $R/2$，且较大的绝对值至少为 $s/2$，所以

$$
s\mathbf1_{\{s>R\}}\le2|x|\mathbf1_{\{|x|>R/2\}}+2|y|\mathbf1_{\{|y|>R/2\}}.
$$

对联合测度积分后表示为两个边缘上的积分，当两族边缘都有尾部积分一致趋于零的性质，两项上确界趋零，故联合函数的尾部积分亦一致趋于零。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

设 $\gamma_{k_j}\Rightarrow\gamma$，使用仅依赖一个坐标的有界连续测试函数，可得极限联合分布的边缘为原边缘。故 $\int s\,d\gamma<\infty$，其中 $s=|x|+|y|$。令 $h$ 有界连续，取连续截断函数 $\chi_R:[0,\infty)\to[0,1]$，在 $s\le R$ 时为一、在 $s\ge2R$ 时为零，则 $F_R=h(x)(y-x)\chi_R(s)$ 有界连续，所以 $\int F_R\,d\gamma_{k_j}\to\int F_R\,d\gamma$。由于各 $\gamma_{k_j}$ 满足鞅约束，

$$
\left|\int F_R\,d\gamma\right|
\le\|h\|_\infty\sup_j\int_{s>R}s\,d\gamma_{k_j}.
$$

由第2题，右端趋于零；另一方面 $F_R\to h(x)(y-x)$ 且其绝对值至多 $\|h\|_\infty s$，对极限测度使用支配收敛。于是 $\int h(x)(y-x)\,d\gamma=0$。定义 $\lambda(B)=\int_{B\times\mathbb R}(y-x)d\gamma$ 为有限符号测度，其在任意连续紧支撑函数上的积分为零，由有限符号测度的唯一性得 $\lambda=0$。因此对每个 Borel 集 $B$ 有 $\int_{\{X\in B\}}Yd\gamma=\int_{\{X\in B\}}Xd\gamma$。由于 $X$ 自身可积且 $\sigma(X)$ 可测，这正是 $\mathbb E_\gamma[Y\mid X]=X$。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

由凸序存在鞅耦合。对任一鞅耦合，因二阶矩有限，由 Cauchy–Schwarz 有 $\mathbb E|XY|\le(\mathbb EX^2\mathbb EY^2)^{1/2}<\infty$。取 $X_R=\max(-R,\min(R,X))$，它是关于 $X$ 的有界 Borel 函数。由鞅约束 $\mathbb E[X_RY]=\mathbb E[X_RX]$，两侧被积函数分别由 $|XY|$、$X^2$ 可积地支配，故令 $R\to\infty$ 得 $\mathbb EXY=\mathbb EX^2$。展开平方，

$$
\mathbb E(Y-X)^2=\mathbb EY^2-2\mathbb EXY+\mathbb EX^2=\mathbb EY^2-\mathbb EX^2.
$$

若两二阶矩相等，非负随机变量 $(Y-X)^2$ 的期望为零，蕴含 $Y=X$ 几乎处处。特别地，两者具有相同分布。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

对任意有界连续 $h$，

$$
\int h\,d\nu_k=(1-1/k)h(0)+(1/k)h(k)\longrightarrow h(0),
$$

所以弱极限为 $\delta_0$。然而每个 $\nu_k$ 的均值都是 $(1/k)k=1$，而极限均值为零。对任意 $R>0$，若 $k>R$，尾部绝对积分为 $(1/k)k=1$；若 $k\le R$，则尾部绝对积分为零。故 $\sup_k\int_{|y|>R}|y|\,d\nu_k=1$，不随截尾阈值增大而趋于零。一阶绝对矩尾部积分的一致趋零条件，排除了弱极限中因概率质量向无穷远移动而导致的一阶矩不收敛。

</div>

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

若所有递增函数的积分比较成立，任取上集 $U$，其指标函数 $\mathbf1_U$ 递增，所以得到 $\mu(U)\le\nu(U)$。反之，将递增函数 $h$ 的不同取值按升序排列为 $a_1<\cdots<a_k$，则

$$
h=a_1+\sum_{j=2}^k(a_j-a_{j-1})\mathbf1_{\{h\ge a_j\}}.
$$

这些超水平集均为上集，指标项的系数均正，而常数项在两概率测度下的积分相同，故上集概率比较推出 $\int h\,d\mu\le\int h\,d\nu$。若有单调耦合 $(X,Y)$ 满足 $X\le Y$ 几乎处处，则 对每个递增 $h$ 有 $h(X)\le h(Y)$ 几乎处处，取期望得上述积分比较；特别对指标函数即随机序。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

对任意 $S\subseteq P$，其向上闭包为 $\uparrow S=\{y:\exists x\in S,\ x\le y\}$。由偏序传递性它是上集，由自反性 $S\subseteq\uparrow S$。若 $\mu\preceq_{\rm st}\nu$，就有

$$
\mu(S)\le\mu(\uparrow S)\le\nu(\uparrow S).
$$

这即为加权 Hall 条件。反之，若 $U$ 为上集，则 $\uparrow U=U$，将 Hall 条件用于 $S=U$ 可得 $\mu(U)\le\nu(U)$，即随机序。向上闭包不仅将任意源点子集扩张为上集，也给出单调耦合中允许对应的目标点集合。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

在具有有限非负容量及不同源汇顶点的有限网络中，所有流量坐标位于对应容量区间，流守恒是有限线性等式；故可行流组成非空（例如零流）、闭且有界的有限维集合。一般有向网络取流值为源点净流出量（若存在入边，则不能只计算总流出量）；它是连续线性函数，所以最大值达到。对最大流定义剩余边：原边未饱和时其正方向具有正的剩余容量，原边流量大于零时其反方向具有正的剩余容量；可用容量分别是容量减流量与现有流量。若原网络有平行或反向的边，须按对应的原边及增减方向分别标记每条剩余边。若存在从源到汇的剩余路径，选取无重复顶点的路径及其各边的最小正剩余容量，沿路径按剩余边的标记相应增减流量，仍满足容量约束及中间顶点的流守恒，而且源汇流量增加，矛盾。

故从源在剩余图中可达的顶点集合 $W$ 不含汇。所有从 $W$ 离开的原边均饱和，所有进入 $W$ 的原边流量为零，否则分别具有可越过边界的正向或反向剩余边，与可达集定义矛盾。对 $W$ 内顶点的守恒式相加，内部边相消，流量等于离开切割的流量减进入切割的流量，因而在此最大流上恰等于离开切割的容量和。任意流的总量都不超过任意割容量，该不等式由流守恒及容量约束得到。于是最大流量等于最小割容量，证明未要求容量为整数。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

以左、右顶点分别表示两边缘的支撑点，源边容量 $\mu(x)$、汇边容量 $\nu(y)$，仅在 $x\le y$ 时连 $x_L\to y_R$ 并给容量一。流值为 1时源边及汇边饱和，中间各边的流量构成所需耦合。取任一割，记 $S$ 为割内左点集，$T$ 为割内右点集。若有中间边离开割，其容量为 1，故割容量不小于 1；若无，则 $\uparrow S\subseteq T$。此时割容量为

$$
1-\mu(S)+\nu(T)\ge1-\mu(S)+\nu(\uparrow S)\ge1,
$$

其中最后一步使用 Hall 条件。因此最小割容量至少一，由上一题的最大流最小割定理及源边总容量为一知最大流值恰为 1，存在耦合。若不存在，则最大流值小于1，从而存在容量小于1的割；该割不含跨割的中间边，因此 $\uparrow S\subseteq T$ 且 $1-\mu(S)+\nu(T)<1$。故 $\mu(\uparrow S)\ge\mu(S)>\nu(T)\ge\nu(\uparrow S)$，向上闭包就是违背随机序的上集。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

第一种情形以 $00,01,10,11$ 为行列顺序，取联合矩阵

$$
\gamma=\begin{pmatrix}
0&1/4&0&0\\
0&1/4&0&0\\
0&0&0&1/4\\
0&0&0&1/4
\end{pmatrix}.
$$

四个行和均为 $1/4$、各列和依次为 $0,1/2,0,1/2$，且所有正值项的源点均不大于目标点（允许相等），所以是单调耦合。第二种情形，$\mu$ 在 $01,10$ 各一半、$\nu$ 在 $00,11$ 各一半。两坐标在两个分布下都是等概率的零或一，对应坐标边缘分布相同。然而上集 $U=\{01,10,11\}$ 有 $\mu(U)=1>\nu(U)=1/2$，排除 $\mu\preceq_{\rm st}\nu$；上集 $V=\{11\}$ 有 $\nu(V)=1/2>\mu(V)=0$，排除 $\nu\preceq_{\rm st}\mu$。故二者不可比较。

</div>

## 第七十四章

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

若所有有界 Borel 递增函数积分比较成立，对任意 Borel 上集 $U$ 取其递增指标函数 $\mathbf1_U$ 即得上集比较。假设全部上集比较成立，任给有界 Borel 递增函数 $h$，取常数 $C\ge\|h\|_\infty$，令 $g=h+C\ge0$。对 $t\ge0$，超水平集 $\{g>t\}$ 为 Borel 上集。根据 $g(x)=\int_0^\infty\mathbf1_{\{g(x)>t\}}dt$，Tonelli 定理得

$$
\int g\,d\mu=\int_0^\infty\mu(g>t)dt\le\int_0^\infty\nu(g>t)dt=\int g\,d\nu.
$$

从等式两边减去相同的常数项 $C$，得到原有界递增函数的比较。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

向下取整函数、乘以正数或除以正数、与常数取最大和最小，均为保持单调性与 Borel 可测性的运算，所以 $q_k$ 为非递减 Borel 函数，取值在从 $-k$ 到 $k$ 的有限网格 $\{j/k:-k^2\le j\le k^2,\ j\in\mathbb Z\}$ 中。当 $k>|t|+1$，截断不改变取整后的值且 $0\le t-q_k(t)<1/k$，故逐点趋于恒等映射。于是逐坐标的 $Q_k$ 也是 Borel、保序、有限值域且逐点趋于恒等映射。若 $\mu\preceq_{\rm st}\nu$，任取有限网格递增函数 $\varphi$，$\varphi\circ Q_k$ 是有界 Borel 递增函数，由推前测度的积分公式得

$$
\int\varphi\,d\mu_k=\int\varphi\circ Q_k\,d\mu
\le\int\varphi\circ Q_k\,d\nu=\int\varphi\,d\nu_k.
$$

故离散分布仍满足随机序关系。对任意有界连续 $h$，由 $Q_k(x)\to x$ 及 $h$ 有界，分别对 $\mu,\nu$ 应用支配收敛定理，得到 $\int h\,d\mu_k\to\int h\,d\mu$、$\int h\,d\nu_k\to\int h\,d\nu$，即边缘弱收敛。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

由边缘弱收敛，两个概率序列分别一致紧。可直接取原边缘在其外概率任意小的紧方盒，指标充分大的网格映像包含于稍大的紧方盒，再将有限个初始网格包含于扩大的方盒内。给定 $\epsilon>0$，可以分别找到紧集 $K_1,K_2$ 使 $\sup_k\mu_k(K_1^c)<\epsilon/2,\sup_k\nu_k(K_2^c)<\epsilon/2$。对单调耦合 $\gamma_k$，

$$
\gamma_k((K_1\times K_2)^c)\le\mu_k(K_1^c)+\nu_k(K_2^c)<\epsilon.
$$

故一致紧。由 Prokhorov 定理抽取弱收敛子列。对联合弱极限，取仅依赖一个坐标的有界连续函数作为测试，利用上一题的边缘弱收敛，可得其边缘为 $\mu,\nu$。集合 $C=\{(x,y):x_i\le y_i,\forall i\}$ 是各闭半空间之交，故闭。各 $\gamma_k(C)=1$，Portmanteau 定理给极限 $\gamma(C)\ge\limsup_j\gamma_{k_j}(C)=1$，即 $\gamma(C)=1$。上述论证只使用边缘的有界连续测试与一个闭集的概率，不需考虑无界一阶矩积分的极限，因此无需额外的矩尾一致可积性。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

若 $\mu\preceq_{\rm st}\nu$，每条射线 $(t,\infty)$ 为 Borel 上集，故 $\mu((t,\infty))\le\nu((t,\infty))$，也即 $F_\mu(t)\ge F_\nu(t)$。反过来，若上述分布函数比较对每个 $t$ 成立，则对于 $u\in(0,1)$，$\{t:F_\nu(t)\ge u\}\subseteq\{t:F_\mu(t)\ge u\}$，从而分位数 $q_\mu(u)=\inf\{t:F_\mu(t)\ge u\}$ 满足 $q_\mu(u)\le q_\nu(u)$。取同一个均匀随机变量 $U$，定义 $X=q_\mu(U),Y=q_\nu(U)$。分位数的推前分布性质（可由 $\mathbb P(q_\mu(U)\le t)=\mathbb P(U\le F_\mu(t))=F_\mu(t)$ 验证）保证两边缘为 $\mu,\nu$；且 $X\le Y$，故所得耦合为单调耦合，并推出随机序。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

由随机序定理，取单调耦合 $(X,Y)$。因一阶可积，对每个坐标 $Y_i-X_i\ge0$ 且可积；各坐标均值相等给出 $\mathbb E(Y_i-X_i)=0$，故每个差几乎处处为零。有限多个坐标同时相等的事件仍为满测度，故 $X=Y$ 几乎处处，因此分布相同。凸序不蕴含随机序：取 $\mu=\delta_0,\nu=(\delta_{-1}+\delta_1)/2$，由 Jensen 有 $\mu\preceq_{\rm cx}\nu$，两者均值同为零但分布不同，所以不可有 $\mu\preceq_{\rm st}\nu$。随机序不蕴含凸序：取 $\mu=\delta_0,\nu=\delta_1$，由两个常值随机变量确定的单调耦合给出 $\mu\preceq_{\rm st}\nu$，而均值不同，不能满足凸序（仿射函数的两个方向测试要求均值相等）。

</div>

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

取 $\gamma_{ij}=a_i b_j$，有 $\sum_j\gamma_{ij}=a_i\sum_jb_j=a_i$，列和同理，故集合非空。每项非负且 $\gamma_{ij}\le a_i\le1$，所有约束均为闭线性等式或不等式，故这是有限维闭有界集，从而紧。成本函数线性连续，故达到最小值。

若 $\phi_i+\psi_j\le c_{ij}$，逐项乘以 $\gamma_{ij}$ 后求和，利用行列和，得到

$$
\sum_{i,j}\gamma_{ij}c_{ij}
-\sum_i a_i\phi_i-\sum_j b_j\psi_j
=\sum_{i,j}\gamma_{ij}(c_{ij}-\phi_i-\psi_j)\ge0.
$$

故任意可行对偶目标不超过原问题的最小值。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

设锥内某序列收敛，以参数 $\eta^{(k)}\ge0,t^{(k)}\ge0$ 表示。行和向量收敛，故 $\sum_{i,j}\eta^{(k)}_{ij}$ 有界，各元素非负，故矩阵序列有界。取子列使 $\eta^{(k)}$ 收敛到 $\eta\ge0$。最后一个坐标减去 $\sum_{ij}c_{ij}\eta^{(k)}_{ij}$ 即为 $t^{(k)}$，沿此子列也收敛至某 $t\ge0$；于是极限仍有锥的参数表示，故该锥为闭集。

设原最优值为 $V$，$\epsilon>0$。$(a,b,V-\epsilon)$ 位于锥外，否则相应的锥表示将给出 $\eta\in\Pi(a,b)$ 且其成本不超过 $V-\epsilon$。锥的严格分离给出在整个锥上非负、在该外点处严格为负的线性泛函 $(u,v,w)$（锥含零且可正比例扩张，故可取过原点的分离超平面）。因 $(0,0,1)\in K$，有 $w\ge0$；又

$$
u\cdot a+v\cdot b+wV\ge0,\qquad
u\cdot a+v\cdot b+w(V-\epsilon)<0,
$$

所以 $w\epsilon>0$，从而 $w>0$。锥中由单个元素为一、其余元素为零的矩阵且 $t=0$ 产生的向量，对该泛函的值为 $u_i+v_j+wc_{ij}\ge0$。定义 $\phi_i=-u_i/w,\psi_j=-v_j/w$，即有 $\phi_i+\psi_j\le c_{ij}$，且对偶值大于 $V-\epsilon$。这对任意 $\epsilon>0$ 成立，结合第1题的弱对偶，对偶上确界恰为 $V$。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

由边缘约束，

$$
\gamma=\begin{pmatrix}s&2/3-s\\1/4-s&1/12+s\end{pmatrix},
\qquad 0\le s\le1/4.
$$

成本 $3(2/3-s)+2(1/4-s)+(1/12+s)=31/12-4s$ 关于 $s$ 严格递减，故唯一的最优参数是 $s=1/4$，最优矩阵为

$$
\gamma^*=\begin{pmatrix}1/4&5/12\\0&1/3\end{pmatrix}.
$$

取 $\phi=(0,-2),\psi=(0,3)$，对偶势之和的矩阵为 $\left(\begin{smallmatrix}0&3\\-2&1\end{smallmatrix}\right)$，逐项不大于成本，且第一、第二和第四个位置满足对偶约束等式，对应 $\gamma^*$ 的全部正项。因此差额为零，值为 $3(5/12)+1/3=19/12$。也可用差额公式证明唯一性：第三个位置的松弛量为4，故每个最优矩阵必须令 $\gamma_{21}=0$，由边缘约束可唯一确定整个矩阵。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

令 $f(x)=\min_y(d(x,y)-\psi(y))$。三角不等式使每一项在两点 $x,x'$ 间之差的绝对值不超过 $d(x,x')$，所以取最小值仍满足相同的 Lipschitz 界。具体而言，取达到 $f(x')$ 的网点 $y'$，有 $f(x)\le d(x,y')-\psi(y')\le f(x')+d(x,x')$；交换两点得到绝对值不等式。

对偶势的可行性给出 $\phi(x)\le\min_y(d(x,y)-\psi(y))=f(x)$；又选 $y=x$ 得 $f(x)\le-\psi(x)$。因为边缘质量非负，

$$
\sum_i a_i f(z_i)-\sum_j b_j f(z_j)
\ge\sum_i a_i\phi_i+\sum_j b_j\psi_j.
$$

Lipschitz 条件意味着 $(f,-f)$ 为一对可行对偶势，故强对偶可表示为对单个势函数取上确界。归一化 $f(z_1)=0$ 不改变目标值（两总质量均为一），并使每个 $|f(z_i)|\le d(z_i,z_1)$。归一化可行集闭有界，由线性目标函数连续性知其最大值存在。这证明有限度量成本的最大值形式。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

行列按 $0,1,3$ 排序，取

$$
\gamma=\begin{pmatrix}
0&1/4&1/4\\
0&0&1/2\\
0&0&0
\end{pmatrix}.
$$

行和为 $(1/2,1/2,0)$，列和为 $(0,1/4,3/4)$。成本等于 $(1/4)\cdot1+(1/4)\cdot3+(1/2)\cdot2=2$。归一化势 $f(x)=-x$ 满足 $f(0)=0$ 且 $1$-Lipschitz。目标值为

$$
\left(-\tfrac12\right)
-\left(-\tfrac14-\tfrac94\right)=2.
$$

两者分别在原问题与对偶问题中可行，且目标函数值相等，因此由弱对偶知二者同时最优。

</div>

## 第七十六章

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

乘积测度 $\mu\otimes\nu$ 给出一个耦合，且 $0\le d(x,y)\le\operatorname{diam}(M)<\infty$，故下确界 $V$ 有限。选取耦合序列 $\pi_\ell$ 使其成本趋于 $V$。由于 $M\times M$ 仍为紧度量空间，概率测度的弱序列紧性保证存在弱收敛子列，记其极限为 $\pi$。对定义在 $M$ 上的任意连续实函数 $h$，函数 $(x,y)\mapsto h(x)$ 连续有界，故

$$
\int h(x)\,d\pi=\lim_{\ell}\int h(x)\,d\pi_\ell=\int h\,d\mu
$$

（上述极限沿子列取得），第一边缘为 $\mu$（紧度量空间上的Borel 概率测度由连续测试函数的积分唯一确定）。第二边缘同理为 $\nu$。而成本函数 $(x,y)\mapsto d(x,y)$ 连续有界，故 $\int d\,d\pi=\lim_\ell\int d\,d\pi_\ell=V$。这说明 $\pi$ 达到下确界。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

记 $P$ 将单元 $A_i$ 映到网点 $z_i$，$d(x,Px)\le\delta$。原耦合的推前测度 $(P,P)_\#\pi$ 具有离散边缘。由三角不等式，

$$
d(Px,Py)\le d(x,y)+2\delta,
$$

对耦合测度积分并取下确界得 $W_1(\mu_\delta,\nu_\delta)\le W_1(\mu,\nu)+2\delta$。

反之，取离散最优矩阵 $\gamma$、边缘 $a_i=\mu(A_i),b_j=\nu(A_j)$。若 $\gamma_{ij}>0$，则由非负性和行、列和约束得 $a_i,b_j>0$，因此可构造归一化限制 $\mu_i=\mu|_{A_i}/a_i$、$\nu_j=\nu|_{A_j}/b_j$。令

$$
\pi=\sum_{\gamma_{ij}>0}\gamma_{ij}\,\mu_i\otimes\nu_j.
$$

其第一边缘限制在每个正质量单元的测度为 $\sum_j\gamma_{ij}\mu_i=a_i\mu_i$，对这些单元相加即得 $\mu$；第二边缘同理。零质量单元全行或全列为零，不参与求和，故无须定义除以零质量的归一化限制测度。每项乘积测度集中于 $A_i\times A_j$，其点对的距离不超过 $d(z_i,z_j)+2\delta$。故 $\int d\,d\pi\le W_1(\mu_\delta,\nu_\delta)+2\delta$。合并两个方向的不等式即得误差界。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

令 $D$ 为单势对偶值。对可行势和任一耦合，边缘积分差可表示为 $\int(f(x)-f(y))\,d\pi(x,y)$，不超过 $\int d(x,y)d\pi$，故 $D\le W_1$。

反之，由上一章的有限度量成本对偶，离散问题有最优势 $f_\delta$。定义 $F_\delta(x)=\min_i(f_\delta(z_i)+d(x,z_i))$。每项均为 $1$-Lipschitz，逐点最小值保持相同的 Lipschitz 界。对网点 $z_j$，由离散 Lipschitz 条件，所有项均 $\ge f_\delta(z_j)$，且第 $j$ 项正好为此值，故延拓函数保留网点上的函数值。于是 $|F_\delta(x)-f_\delta(Px)|\le\delta$。积分后分别对 $\mu,\nu$ 使用该误差，得到

$$
D\ge W_1(\mu_\delta,\nu_\delta)-2\delta
\ge W_1(\mu,\nu)-4\delta
$$

（最后一个不等式使用第2题）。令 $\delta\downarrow0$，得 $D=W_1$。

固定 $z_0\in M$，将势函数减去常数 $f(z_0)$。归一化势函数族中每个函数的绝对值不大于 $\operatorname{diam}(M)$，且具有共同的连续模 $t\mapsto t$。Arzelà–Ascoli 定理给出相对紧性，而一致极限仍满足归一化与 Lipschitz 条件，故族本身紧。目标积分差的变化至多为两倍的一致范数误差，因而连续，故达到最大值。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

距离成本非负，对角耦合说明自身到自身的距离为零；当 $W_1(\mu,\nu)=0$，第1题的最优耦合满足非负成本函数 $d(x,y)$ 的积分为零，故几乎处处 $d(x,y)=0$，即 $x=y$，两边缘测度相同。交换耦合坐标不改变距离成本，证明对称性。

对任意 $1$-Lipschitz 势 $f$ 与第三个概率测度 $\lambda$，由第3题，

$$
\int f\,d(\mu-\lambda)
=\int f\,d(\mu-\nu)+\int f\,d(\nu-\lambda)
\le W_1(\mu,\nu)+W_1(\nu,\lambda).
$$

对 $f$ 取最大值即得三角不等式。若两边缘分别为 $\delta_x,\delta_y$，其任何耦合均集中于单点 $(x,y)$，即等于 $\delta_{(x,y)}$，故运输距离必为 $d(x,y)$。在对偶问题中也可取 $f(z)=d(z,y)$ 直接得到相同值。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

若 $W_1(\mu_k,\mu)\to0$，取任意连续实 $h$ 和最优耦合 $\pi_k$。在 $d(x,y)\le\eta$ 的集合上，被积函数差的绝对值至多 $\omega_h(\eta)$；在其余集合上，至多 $2\|h\|_\infty$，该集合的 $\pi_k$ 测度至多 $W_1(\mu_k,\mu)/\eta$。因而

$$
\left|\int h\,d(\mu_k-\mu)\right|
\le\omega_h(\eta)+\frac{2\|h\|_\infty W_1(\mu_k,\mu)}{\eta}.
$$

固定 $\eta>0$ 后取上极限，所得上界为 $\omega_h(\eta)$；再令 $\eta\downarrow0$，紧空间上的连续函数一致连续，得积分差趋零。

若已知 $\mu_k\Rightarrow\mu$，第3题中的归一化 Lipschitz 族在一致范数下紧。对每个 $\epsilon>0$，有限族内 $\epsilon$-网 $f_1,\ldots,f_m$ 存在，故对任何归一化势 $f$ 有 $\left|\int f\,d(\mu_k-\mu)\right|\le\max_j\left|\int f_j\,d(\mu_k-\mu)\right|+2\epsilon$。对全部 $f$ 取上确界得到距离的相同上界；有限测试的最大误差因弱收敛而消失，再令 $\epsilon\downarrow0$ 即得所求。有限网将各固定势函数的积分收敛推广为积分在全族上一致收敛。

对实轴例子，任意有界连续 $h$ 的积分差为 $(h(k)-h(0))/k$，绝对值至多 $2\|h\|_\infty/k\to0$，故弱极限为 $\delta_0$。第二边缘为 $\delta_0$ 时，耦合的第二坐标几乎处处为零，成本为 $\int|x|\,d\mu_k(x)=k/k=1$。所以在非紧空间上弱收敛本身不足以推出 $W_1$ 收敛。

</div>

## 第七十七章

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

任取基点 $o,o'$，由三角不等式得 $d(o',x)\le d(o,x)+d(o,o')$，交换两基点得相反方向的上界，故两基点定义的一阶可积性等价。对任意耦合 $\pi$，有

$$
\int d(x,y)d\pi\le\int d(o,x)d\mu(x)+\int d(o,y)d\nu(y)<\infty.
$$

乘积测度为可行耦合，故下确界为有限非负值。取耦合序列 $\pi_n$ 使成本趋于下确界。由两个边缘测度的紧性，对任意 $\epsilon>0$ 可取紧集 $K_1,K_2$ 使各边缘在相应紧集外的质量小于 $\epsilon/2$。各耦合在 $K_1\times K_2$ 外的测度不超过两边缘在相应紧集补集上的测度之和，故一致紧。Polish 乘积空间上的 Prokhorov 定理给出弱收敛子列 $\pi_{n_j}\Rightarrow\pi$。两个坐标投影均连续，因此极限仍有原边缘。固定 $R>0$，用有界连续测试 $d\wedge R$ 得

$$
\int(d\wedge R)d\pi=\lim_j\int(d\wedge R)d\pi_{n_j}
\le W_1(\mu,\nu).
$$

令 $R\uparrow\infty$，由单调收敛定理得成本不超过下确界；而 $\pi$ 可行，故恰等于下确界。这证明最优耦合存在。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

记 $r(x)=d(o,x)$。由于 $r\,d\mu$、$r\,d\nu$ 都是有限 Borel 测度，且 Polish 空间上有限 Borel 测度紧，对任意给定 $\epsilon>0$，可取紧集 $K$ 使两个加权测度在其外的测度之和小于 $\epsilon$。可将 $o$ 加入 $K$，仍紧。紧性保证有限 $\epsilon$-网存在，将 $o$ 也列为网点（已在网点集中时不另列）。构造 $P$ 将 $K$ 内的点映至编号最小的与其距离不超过 $\epsilon$ 的网点，补集中的点映至 $o$；因为相应闭球和 $K$ 都为 Borel 集，该映射可测。

于是 $\int d(x,Px)d\mu\le\epsilon+\int_{M\setminus K}r\,d\mu$，对 $\nu$ 同理，故两个积分量化误差之和小于 $3\epsilon$，可以任意小。

记 $A_i=P^{-1}(z_i)$，$a_i=\mu(A_i),b_i=\nu(A_i)$。若离散耦合矩阵的一项 $\gamma_{ij}>0$，行列和保证 $a_i,b_j>0$，在这些正质量单元上定义归一化限制 $\mu_i,\nu_j$。所有零质量行列皆为零，不参与原空间耦合的求和公式 $\pi=\sum_{\gamma_{ij}>0}\gamma_{ij}\mu_i\otimes\nu_j$。第一边缘为 $\sum_i a_i\mu_i=\mu$，第二边缘为 $\nu$，故所得耦合具有原边缘。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

记 $e_\mu,e_\nu$ 为量化误差。原耦合的推前测度为离散耦合，由 $d(Px,Py)\le d(x,y)+d(x,Px)+d(y,Py)$，得 $W_1(\mu_P,\nu_P)\le W_1(\mu,\nu)+e_\mu+e_\nu$。另一方面，取离散最优矩阵并依第2题构造原空间耦合 $\pi$。由 $d(x,y)\le d(Px,Py)+d(x,Px)+d(y,Py)$，对右端积分所得三项分别为离散最优成本及两个边缘量化误差，故 $W_1(\mu,\nu)\le W_1(\mu_P,\nu_P)+e_\mu+e_\nu$。合并两不等式得所求误差界。

令 $D$ 为归一化 Lipschitz 势的对偶最优值。对任意势 $f$ 与任一耦合，积分差是 $\int(f(x)-f(y))d\pi\le\int d(x,y)d\pi$，故 $D\le W_1$。由有限对偶取离散势 $f_P$ 使 $f_P(o)=0$，并令 $F_P(x)=\min_i[f_P(z_i)+d(x,z_i)]$，该延拓保持 $1$-Lipschitz 性与网点取值（由三角不等式及有限势的 Lipschitz 条件），故 $F_P(o)=0$。$|F_P(x)-f_P(Px)|\le d(x,Px)$ 蕴含

$$
D\ge W_1(\mu_P,\nu_P)-e_\mu-e_\nu\ge W_1(\mu,\nu)-2(e_\mu+e_\nu).
$$

由第2题，两个误差之和可任意小，所以 $D=W_1$，得到所求对偶。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

由归一化，所有 $1$-Lipschitz 势满足 $|f(x)|\le r(x)$。取一列 $f_j$ 的积分差趋于对偶上确界；选择包含 $o$ 的可数稠密集 $\{v_k\}$。对每个 $k$，$\{|f_j(v_k)|\}_j$ 绝对值不超过 $r(v_k)$，故实数列可抽取收敛子列。按 $k$ 依次抽取并作对角抽取，得到同时在每个 $v_k$ 收敛的子列（有限稠密集时无需无穷对角法）。

其极限值在稠密集上满足原 $1$-Lipschitz 不等式，并在 $o$ 处为零，故沿稠密集中趋于任意点的序列，其函数值为 Cauchy 列，且极限与逼近序列的选取无关，有唯一的连续延拓为归一化 $1$-Lipschitz 势 $f$。对任意 $x\in M$，选 $v_k$ 使其距离任意小，由

$$
|f_j(x)-f(x)|\le 2d(x,v_k)+|f_j(v_k)-f(v_k)|
$$

先令子列指标趋于无穷，再令逼近距离趋于零，得到在 $x$ 处逐点收敛。最后 $|f_j|\le r$，两边缘的一阶矩有限，故支配收敛给 $\int f_j\,d(\mu-\nu)\to\int f\,d(\mu-\nu)$。$f$ 达到对偶上确界。这种论证不要求每个势或其子列在整个非紧空间全局有界、也不要求一致收敛；共同的可积支配函数足以保证两个边缘积分收敛。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

非负性来自距离成本。若 $\mu=\nu$，对角耦合成本为零；若 $W_1=0$，由第1题取到的最优耦合满足 $\int d(x,y)d\pi=0$，故 $d(x,y)=0$ 几乎处处，即 $x=y$ 几乎处处，两边缘相同。转置耦合不改变成本，故对称。对任意 $\lambda\in\mathcal P_1(M)$ 与归一化 Lipschitz 势 $f$，由第3题的对偶公式，

$$
\int f\,d(\mu-\lambda)=\int f\,d(\mu-\nu)+\int f\,d(\nu-\lambda)
\le W_1(\mu,\nu)+W_1(\nu,\lambda).
$$

对势取上确界得到三角不等式。所有成本有限已在第1题中证明，故该函数为有限值度量。

当第二边缘为 $\delta_y$，在任意耦合下，第二坐标等于 $y$ 几乎处处，故成本均为 $\int d(x,y)d\mu(x)$。取势 $f(x)=d(x,y)-d(o,y)$，它 $1$-Lipschitz、在 $o$ 处为零，且

$$
\int f\,d(\mu-\delta_y)=\int d(x,y)d\mu(x)
$$

（归一化常数抵消），与运输成本相等，故该势最优。

</div>

## 第七十八章

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

设 $W_1(\mu_n,\mu)\to0$，取最优耦合 $\pi_n$，以 $\mu$ 为第二边缘。给定有界连续 $h$ 和 $0<\epsilon<1$，选紧集 $K$ 使 $\mu(M\setminus K)<\epsilon$。对每个中心 $y_0\in K$，由连续性取半径 $\delta_{y_0}>0$，使到中心的距离小于 $2\delta_{y_0}$ 时 $h$ 值与中心之差小于 $\epsilon/2$。有限个半径 $\delta_{y_0}$ 的球覆盖 $K$，取 $\eta$ 为这些半径最小值的一半。若 $y\in K$ 且 $d(x,y)\le\eta$，$x,y$ 均属于相应中心、两倍半径的开球，故 $|h(x)-h(y)|<\epsilon$。该集合补集的 $\pi_n$ 测度至多 $\mu(M\setminus K)+\pi_n(d>\eta)\le\epsilon+W_1(\mu_n,\mu)/\eta$。于是

$$
\left|\int h\,d(\mu_n-\mu)\right|
\le\epsilon+2\|h\|_\infty(\epsilon+W_1(\mu_n,\mu)/\eta).
$$

固定 $\epsilon$ 先令 $n\to\infty$，再令 $\epsilon\downarrow0$，得积分差趋零，即弱收敛。此外 $x\mapsto d(o,x)$ 属于归一化 Lipschitz 势族，由对偶式及对势取负封闭性，

$$
\left|\int d(o,x)d\mu_n(x)-\int d(o,x)d\mu(x)\right|
\le W_1(\mu_n,\mu)\to0.
$$

这证明一阶矩收敛。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

记 $r=d(o,\cdot)$。若弱收敛并且 $\int r\,d\mu_n\to\int r\,d\mu$，对固定 $R>0$，弱收敛允许测试连续有界函数 $r\wedge R$，所以

$$
\int(r-R)_+\,d\mu_n=\int r\,d\mu_n-\int(r\wedge R)\,d\mu_n
\to\int(r-R)_+\,d\mu.
$$

因 $r$ 在 $\mu$ 下可积，末项随 $R\to\infty$ 趋零。给定任意正误差界，先取充分大的 $R$，使极限积分足够小，再取 $n$ 足够大，使对应 $\mu_n$ 的相应积分满足所需上界；其余有限个 $n$ 也各自有可积的一阶矩，只需增大 $R$ 即可同时控制这些积分。由于 $r\mathbf1_{\{r>2R\}}\le2(r-R)_+$，故 $\sup_n\int_{r>2R}r\,d\mu_n\to0$，调整截尾阈值的记号即得一致尾部积分估计。

反过来，若弱收敛且统一矩尾成立，则对固定 $R$，有

$$
\left|\int r\,d(\mu_n-\mu)\right|
\le\left|\int(r\wedge R)\,d(\mu_n-\mu)\right|
+\int_{r>R}r\,d\mu_n+\int_{r>R}r\,d\mu.
$$

第一项随 $n\to\infty$ 趋零，最后两项随 $R\to\infty$ 一致趋于零（$\mu$ 已假设一阶可积）。于是矩收敛。因此这两个条件在弱收敛前提下等价。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

对 $f\in\mathcal L_o$，$|f|\le r$。定义有界连续截断 $f_R(x)=\max(-R,\min(R,f(x)))$。则 $|f(x)-f_R(x)|\le r(x)\mathbf1_{\{r(x)>R\}}$，由一阶矩尾部积分的一致估计可使所有 $\mu_n$ 以及 $\mu$ 的截断积分误差一致任意小。固定 $R$ 后，弱收敛给 $\int f_Rd(\mu_n-\mu)\to0$。再令 $R\to\infty$，即得固定势的积分差趋零。

给定 $\epsilon>0$，先取 $R\ge1$ 使 $\sup_n\int_{r>R}r\,d\mu_n$ 与 $\int_{r>R}r\,d\mu$ 都小于 $\epsilon/2$。由弱收敛概率族在 Polish 空间上的一致紧性，取一个共同紧集 $K$，使 $\sup_n\mu_n(M\setminus K)$ 和 $\mu(M\setminus K)$ 均小于 $\epsilon/(2R)$。于是

$$
\int_{M\setminus K}r\,d\mu_n
\le\int_{r>R}r\,d\mu_n+R\mu_n(M\setminus K)<\epsilon.
$$

同理 $\mu$ 的在紧集补集上的一阶矩积分也小于 $\epsilon$，得到加权测度族的一致紧性。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

取第3题中的紧集 $K$。归一化 $1$-Lipschitz 势在 $K$ 上都满足 $|f(x)|\le r(x)\le\max_{x\in K}r(x)$，并有共同连续模 $t\mapsto t$。Arzelà–Ascoli 给出限制族在 $C(K)$ 的一致范数下全有界，因此存在有限网 $f_j|_K$，其中 $f_j$ 都取自原函数族（先取较小半径的覆盖，再由每个与原族相交的球选取相应原族元素，也可得到同样的 $\epsilon$-网）。对任意 $f$，选择 $\sup_K|f-f_j|\le\epsilon$ 的一项。在 $K$ 内，$\int |f-f_j|d(\mu_n+\mu)\le2\epsilon$；在紧集补集上，$|f-f_j|\le2r$，由第3题的加权测度一致紧性得该部分积分小于 $4\epsilon$。因此

$$
\left|\int f\,d(\mu_n-\mu)\right|
\le\max_j\left|\int f_j\,d(\mu_n-\mu)\right|+6\epsilon.
$$

对原函数族取上确界，左侧由对偶等于 $W_1(\mu_n,\mu)$，第一项由第3题及近似函数族的有限性而趋于零。故 $\limsup W_1(\mu_n,\mu)\le6\epsilon$，任意 $\epsilon>0$ 即得趋零。该论证在紧集上进行一致逼近，并以紧集补集上的积分控制其余误差，无须在原空间上一致逼近全部势函数。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

取基点为零，对任何有界连续函数 $h$，

$$
\int h\,d(\mu_n^{(\theta)}-\delta_0)=n^{-\theta}(h(n)-h(0)),
$$

绝对值至多 $2n^{-\theta}\|h\|_\infty\to0$，故对所有 $\theta>0$ 弱极限均为 $\delta_0$。由上一章以 Dirac 测度为目标边缘的距离公式，

$$
W_1(\mu_n^{(\theta)},\delta_0)=\int |x|d\mu_n^{(\theta)}(x)=n^{1-\theta}.
$$

于是 $\theta>1$ 时趋零；$\theta=1$ 时恒为 1；$0<\theta<1$ 时趋于无穷。一阶矩尾部积分的上确界为

$$
\sup_n\int_{\{|x|>R\}}|x|\,d\mu_n^{(\theta)}
=\sup_{n>R}n^{1-\theta}
$$

（取 $R\ge1$）。$\theta>1$ 时该上确界趋零；$\theta=1$ 时恒为 1；$\theta<1$ 时对任意有限 $R$ 上确界都是无穷。这与前四题证明的等价收敛判据一致。

</div>

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

由可分性存在可数个半径 $1/n$ 开球覆盖 $F$；依次从各开球中去除此前各球的并集，得到直径不超过 $2/n$ 的 Borel 分割 $A_k$。设 $q_k=\nu(A_k)$，共同边缘的假设意味着 $\pi(E\times A_k)=\tau(A_k\times G)=q_k$。对 $q_k>0$ 定义归一化限制 $\pi_k,\tau_k$，再令 $\Gamma_n=\sum_{k:q_k>0}q_k\pi_k\otimes\tau_k$。权重之和为一，故为概率测度。前两个坐标的联合分布为 $\sum_kq_k\pi_k=\pi$，后两个坐标的联合分布同理为 $\tau$，因为被积分掉的因子是概率，且省略的零质量单元不贡献质量。在每个乘积测度下，两中间点均几乎处处属于 $A_k$，故其距离至多 $2/n$。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

四个坐标边缘分别固定为 $\pi_E,\nu,\nu,\tau_G$。给定任意 $\epsilon>0$，为每个边缘取紧集，令各紧集补集上的概率小于 $\epsilon/4$；四者的乘积紧，且其补集在 $\Gamma_n$ 下概率小于 $\epsilon$。由 Prokhorov 定理抽取 $\Gamma_{n_j}\Rightarrow\Gamma$，由投影连续性知极限具有原两对边缘。令 $h=1\wedge d_F(y,y')$，则它有界连续且 $\Gamma_{n_j}$ 下积分最多 $2/n_j$，故 $\Gamma$ 下积分为零。由于 $h\ge0$，$y=y'$ 几乎处处。取 $\Gamma$ 的 $(x,y,z)$ 边缘，前两坐标的联合分布为 $\pi$，后两坐标的联合分布等于 $(y',z)$ 的分布 $\tau$，即得所需的三坐标联合分布。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

若更换基点 $o'$，三角不等式给 $d(o',x)\le d(o',o)+d(o,x)$，由 Minkowski 得新基点距离矩的 p 次方根不超过原基点距离矩的 p 次方根与两基点距离之和；反向交换基点，有限性等价。乘积测度说明非空可行集；对于任一耦合，$\|d(x,y)\|_p\le\|d(o,x)\|_p+\|d(o,y)\|_p$ 由 Minkowski 不等式得到，故成本有限。令 $\pi_j$ 为成本趋于下确界的耦合序列，由边缘固定且紧知该序列一致紧，再由 Prokhorov 取得弱极限 $\pi$，连续投影保证可行性。对每个 $R>0$，弱收敛给

$$
\int(d^p\wedge R)d\pi=\lim_j\int(d^p\wedge R)d\pi_j\le\lim_j\int d^p d\pi_j=W_p(\mu,\nu)^p.
$$

由单调收敛定理，该不等式也对 $d^p$成立，再由极限耦合的可行性得反向不等式，于是最优耦合存在。若距离为零，最优耦合几乎处处满足 $x=y$，两个边缘相等；若边缘相等，则对角耦合成本为零。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

选取 $\mu,\nu$ 和 $\nu,\lambda$ 间最优耦合，由黏合引理得到三个坐标的联合概率测度 $\gamma$。其中 $(x,z)$ 边缘为所需的可行耦合，故

$$
W_p(\mu,\lambda)\le\|d(x,z)\|_{L^p(\gamma)}
\le\|d(x,y)+d(y,z)\|_p
\le\|d(x,y)\|_p+\|d(y,z)\|_p
=W_p(\mu,\nu)+W_p(\nu,\lambda).
$$

而在实线上，三个 Dirac 测度 $\delta_0,\delta_1,\delta_2$ 的两两耦合均唯一，$W_p$ 距离依次为 $1,1,2$，所以当 $p>1$，$W_p^p(\delta_0,\delta_2)=2^p>2=W_p^p(\delta_0,\delta_1)+W_p^p(\delta_1,\delta_2)$。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

任一概率空间上 $\|h\|_p\le\|h\|_q$（Hölder 或 Jensen）；应用于 $q$ 阶最优耦合，即有 $W_p\le W_q$。第二边缘为 $\delta_y$ 时，第二坐标几乎处处为 $y$，第一坐标按 $\mu$ 分布，故耦合唯一且 $W_p(\mu,\delta_y)^p=\int d(x,y)^p\,d\mu$。若空间紧且直径 $D>0$，由 $d^p\le D^{p-1}d$，取 $W_1$ 的最优耦合得

$$
W_1\le W_p\le D^{1-1/p}W_1^{1/p}.
$$

从而 $W_p$ 收敛等价于 $W_1$ 收敛。若 $D=0$，非空度量空间只有一个点，概率测度唯一，结论直接成立。

</div>

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

设 $r(x)=d(o,x)$。由弱收敛得 $\int(r^p\wedge R^p)d\mu_n\to\int(r^p\wedge R^p)d\mu$。若原距离矩收敛且极限距离矩有限，差值 $\int(r^p-R^p)_+d\mu_n$ 也收敛到极限测度的相应截尾积分。后者随 $R$ 变大趋零；先对充分大 $n$ 应用收敛，再控制有限个其余 $n$，可使上述截尾积分在全序列上的上确界任意小。因为 $r^p\mathbf1_{\{r>2R\}}\le 2(r^p-R^p)_+$，得到统一矩尾。反过来，统一矩尾意味着所有原距离矩一致有界（在 $r\le R$ 的区域上的积分不超过 $R^p$）；故所有极限截断矩均有同一上界，再由单调收敛知 $\mu$ 的原矩有限。对 $\mu_n$ 使用统一尾部、对 $\mu$ 使用自身可积性，距离矩与截断矩之差都随 $R\to\infty$ 消失，截断矩已收敛，故距离矩收敛。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

将 $\mu$ 并入序列族。先取 $R$ 使各测度的 $r>R$ 矩尾小于 $\epsilon^p/2$，再用概率测度族的一致紧性选取 $K$ 使各测度在 $K$ 外的测度小于 $\epsilon^p/(2R^p)$，故 $K$ 外的距离矩积分均小于 $\epsilon^p$。取 $K$ 的有限 $\epsilon$ 网，围绕各网点选半径在 $(\epsilon,2\epsilon)$ 中且球面为 $\mu$ 零集的开球：互不相交的正质量球面至多可数个，故可以避开。按球的先后划分，加上球并集的补集，边界均含于有限个零质量球边界之并。各球单元映至网点，球并集的补集映至 $o$。球并集覆盖 $K$，因此映射耦合的成本至多 $(2\epsilon)^p+\epsilon^p$。各单元的概率由弱收敛趋向极限值，量化后的共同点集有限，所以其全变差 $t_n\to0$。将各点的公共质量原地耦合，剩余两个质量均为 $t_n$ 的测度若非零就以两测度的乘积除以 $t_n$ 配对；所有移动距离小于等于有限直径 $D$，故量化测度间距离至多 $Dt_n^{1/p}$。由三角不等式，原运输距离的上极限不超过 $2(2^p+1)^{1/p}\epsilon$，令 $\epsilon\downarrow0$ 即可。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

对给定 $0<\epsilon<1$ 令 $\delta_k=2^{-k}$。由 Cauchy 性选取 $N_k$，使 $n\ge N_k$ 时 $W_p(\mu_n,\mu_{N_k})^p<\epsilon2^{-k-2}\delta_k^p$。在 $\mu_{N_k}$ 下取紧 $L_k$，紧集补集上的测度小于 $\epsilon2^{-k-2}$。利用最优耦合，距离大于 $\delta_k$ 的概率由 Markov 不等式不超过 $\epsilon2^{-k-2}$，故 $L_k$ 的闭 $\delta_k$ 邻域在每个 $n\ge N_k$ 下质量大于 $1-\epsilon2^{-k-1}$。对有限个初始测度选取同样质量保证的各自紧集，将这些紧集与 $L_k$ 得 $K_k$，从而全部测度均满足 $\mu_n(\{d(x,K_k)>\delta_k\})\le\epsilon2^{-k-1}$。交集

$$
K=\bigcap_{k\ge1}\{x:d(x,K_k)\le\delta_k\}
$$

满足 $\inf_n\mu_n(K)\ge1-\epsilon/2$。它闭。任意 $\eta>0$ 选 $\delta_k<\eta/3$，以紧集 $K_k$ 中的点为中心，用有限个半径 $\eta/3$ 球构成有限覆盖；每个 $K$ 中的点到 $K_k$ 的距离不超过 $\delta_k$，因此被相同球心的半径 $\eta$ 球覆盖，故 $K$ 全有界。度量空间完备，闭集 $K$ 完备且全有界，所以紧。并不是说任何单个闭邻域紧，而是交集同时具备任意正半径的有限球覆盖。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

给定 $\epsilon>0$，选 $N$，使 $n\ge N$ 时 $W_p(\mu_n,\mu_N)\le\epsilon$。在这些最优耦合下，

$$
(r(x)-R)_+\le d(x,y)+(r(y)-R)_+.
$$

由 Minkowski 不等式得 $\|(r-R)_+\|_{L^p(\mu_n)}\le\epsilon+\|(r-R)_+\|_{L^p(\mu_N)}$。右侧第二项由支配收敛趋零，前面有限个测度也满足其各自尾范数趋零。令 $R\to\infty$ 后对全序列的尾范数上极限至多 $\epsilon$，再令 $\epsilon\downarrow0$。用 $r\mathbf1_{\{r>2R\}}\le2(r-R)_+$，取 $p$ 次幂并积分，得到统一 $p$ 阶矩尾。上一题的一致紧性给弱收敛子列；由第1题得弱极限属于 $\mathcal P_p$，由第2题得子列在 $W_p$ 下收敛，再由原序列的 Cauchy 性及三角不等式知全序列收敛。此处直接使用的是 $L^p$ 范数，即矩的 $p$ 次方根；未开方的 $\int d^p$ 一般不能满足三角不等式，因此故不能代替范数形式的运输距离。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

选包含 $o$ 的可数稠密点集 $S$。所有支撑为 $S$ 中有限子集、各质量为非负有理数且总和为一的概率测度构成可数集。任意 $\mu\in\mathcal P_p$ 与 $\epsilon>0$，可取紧集 $K$ 使 $K$ 补集上的 $p$ 阶矩积分小于 $\epsilon^p$（有限 Borel 测度 $r^p\,d\mu$ 紧）。用 $S$ 中有限网点覆盖 $K$，将紧集中每点映至距离小于 $\epsilon$ 的网点，补集中各点映至 $o$，所得量化误差不超过 $2^{1/p}\epsilon$。有限支撑上的权重向量可用有理概率向量近似（例如先对各权重向下取有理网格点，最后将剩余权重补至一个坐标），全变差任意小。第2题的有限运输成本估计与三角不等式表明所构造可数集稠密。再对例子，任意有界连续 $h$ 的积分差至多 $2\|h\|_\infty n^{-\theta}\to0$，故弱收敛至 $\delta_0$。确定点成本公式给

$$
W_p(\mu_n,\delta_0)=n^{1-\theta/p}.
$$

当 $\theta>p$ 时趋零；$\theta=p$ 时恒为 1；$0<\theta<p$ 时趋于无穷。故弱收敛但不按 $W_p$ 收敛当且仅当 $0<\theta\le p$，这时不满足统一 $p$ 阶矩尾条件。

</div>

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

对 $0<u<1$，由 $F_\mu(-\infty)=0,F_\mu(+\infty)=1$，集合 $\{t:F_\mu(t)\ge u\}$ 非空且有实数下界。因 $F_\mu$ 非减，所有严格大于其下确界 $a$ 的点均属于该集合；右连续性给 $F_\mu(a)=\lim_{k\to\infty}F_\mu(a+1/k)\ge u$，所以集合正为 $[a,\infty)$。即 $a=Q_\mu(u)\le t$ 当且仅当 $u\le F_\mu(t)$。均匀变量 $U$ 于是满足 $\mathbb P(Q_\mu(U)\le t)=F_\mu(t)$，故其分布为 $\mu$，所以对 $p>0$，$\mathbb E|Q_\mu(U)|^p=\int|x|^p\,d\mu$（允许无穷）。同一个 $U$ 生成的两坐标事件分别等价于 $U\le F_\mu(x)$ 与 $U\le F_\nu(y)$，交集事件的概率为两阈值的较小者，因此联合分布函数为 $\min(F_\mu(x),F_\nu(y))$。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

令 $a=x-y'$、$b=x'-y'$、$h=y'-y$，满足 $a\le b$、$h\ge0$。若 $p>1$，$|s|^p$ 的导数严格递增，故 $\int_a^{a+h}(|s|^p)' ds\le\int_b^{b+h}(|s|^p)'ds$，在 $a<b,h>0$ 时严格；若 $p=1$，绝对值是绝对连续的，几乎处处导数为非减符号函数，仍可得相应积分不等式。整理即得 $c(x,y)+c(x',y')\le c(x,y')+c(x',y)$。

有限支撑情形下，最优耦合矩阵构成非空紧集，进一步选取使 $\sum ij\gamma_{ij}$ 最大的最优矩阵。若交叉项 $\gamma_{i,j'},\gamma_{i',j}$ 均正（$i<i',j<j'$），同时减去其最小值 $\epsilon$ 并在 $(i,j),(i',j')$ 同时增加 $\epsilon$，行列和不变，成本不增加，所以仍最优；辅助目标却严格增加 $\epsilon(i'-i)(j'-j)>0$。故矩阵不含交叉。取任意阈值 $x,y$，两个交叉矩形事件 $X\le x,Y>y$ 与 $X>x,Y\le y$ 不可能同时具有正概率，所以联合分布函数 $J(x,y)\le\min(F_\mu,F_\nu)$ 的两个差至少一个是零。因此 $J=\min(F_\mu,F_\nu)$，由第1题这等于共同分位数联合分布，该耦合必最优。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

取第81.3节的截断后向下取整的映射 $P_n$，它非减且有限值域。对每个 $x$，有 $|P_n(x)-x|\le (|x|-n)_++1/n\to0$，右侧由 $|x|+1$ 控制，其 $p$ 次方由 $2^{p-1}(|x|^p+1)$ 支配，因相应阶数的距离矩有限，可用支配收敛得其在两个原测度下的 $L^p$ 误差趋零。利用映射耦合得 $W_p((P_n)_\#\mu,\mu)\to0$，$\nu$ 同理。三角不等式给量化后的两边缘之间的距离趋于 $W_p(\mu,\nu)$。另一方面 $P_nQ_\mu$、$P_nQ_\nu$ 均非减，用共同均匀变量生成有限耦合无交叉，由上一题知量化边缘的距离恰为 $\|P_nQ_\mu-P_nQ_\nu\|_{L^p}$. 因 $Q_\mu,Q_\nu$ 分别将均匀测度推前为相应原测度，两个量化函数分别 $L^p$ 趋于原来的 $Q_\mu,Q_\nu$。应用范数的反三角不等式取极限即有 $W_p(\mu,\nu)=\|Q_\mu-Q_\nu\|_{L^p}$。共同分位数耦合的成本正是该范数的 $p$ 次方，故它达到最优。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

$p>1$ 时，若最优耦合的支撑含两个严格交叉点，可在两点周围选互不相交的有界开矩形，使第一坐标的严格递增及第二坐标的严格递减在闭包中仍严格。由支撑的定义知两个矩形均具正测度。将原耦合测度限制于这两个矩形，并分别乘以不超过一的适当正系数，得到相同正质量 $\epsilon$ 的子测度 $\pi_1,\pi_2$。令 $\Gamma=\pi_1\otimes\pi_2/\epsilon$，其总质量为 $\epsilon$，两份点对的边缘分别恰为子测度 $\pi_1,\pi_2$；该构造不要求原耦合具有原子。把 $\Gamma$ 的每一点对组的第二坐标交换，并将两个新点对的像测度分别加入 $\pi-\pi_1-\pi_2$，得到非负且两边缘不变的耦合。严格交叉交换不等式使每一交换严格降低成本，且紧矩形闭包上有一致的正成本差下界，故总成本严格下降，矛盾。于是支撑无交叉；在 Polish 空间上概率测度集中于其拓扑支撑，若两个相反阈值矩形均具有正概率，则可各选一个支撑点构成交叉，故不可能。因此联合分布函数为两个边缘分布函数 的最小值，唯一确定共同分位数联合分布。对 $p=1$，取 $\mu=(\delta_0+\delta_1)/2,\nu=(\delta_2+\delta_3)/2$。所有耦合的成本均为 $\mathbb E Y-\mathbb E X=2$；共同分位数耦合仅在 $(0,2),(1,3)$ 各有质量一半，独立耦合在四点对各有质量四分之一。两者不同，但皆最优。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

由共同分位数耦合公式，$0<u\le1/3$ 时点对 $(0,1)$，质量 $1/3$；$1/3<u\le1/2$ 时点对 $(3,1)$，质量 $1/6$；$1/2<u<1$ 时点对 $(3,5)$，质量 $1/2$。故

$$
W_1=\tfrac13\cdot1+\tfrac16\cdot2+\tfrac12\cdot2=\tfrac53,\qquad
W_2^2=\tfrac13\cdot1^2+\tfrac16\cdot2^2+\tfrac12\cdot2^2=3.
$$

所以 $W_2=\sqrt3$。各行质量为 $1/3,2/3$，各列为 $1/2,1/2$，符合原边缘。

</div>

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

由第81章，分位数函数非减且属于 $L^p$，映射保持 $W_p$ 距离；相同等价类的分位数诱导相同的推前概率测度，故单射。任取实值非减代表 $q\in L^p(0,1)$，令 $\mu=q_\#du$。则 $\mu\in\mathcal P_p$。对于每个有理 $t$，集合 $\{q(u)\le t\}$ 是长度 $F_\mu(t)$ 的以零为左端点的区间，所以与 $\{Q_\mu(u)\le t\}$ 至多相差一个端点。取有理 $t$ 对应的例外零测集之可数并，则在其外所有有理阈值比较均一致，故 $q=Q_\mu$ 几乎处处。于是满射。非减代表的凸组合非减，故像凸。若 $q_n$ 收敛至 $q$ 于 $L^p$，选取非减代表及几乎处处收敛的子列，在满测度集合 $E$ 上，对任意 $u<v$ 均有 $q(u)\le q(v)$。对于补集中的点 $u\notin E$，令其值为左侧 $E$ 上值的上确界；由于 $E$ 在区间内稠密，左侧非空、右侧任意函数值均提供有限上界。该扩展非减且与 $q$ 几乎处处相等，证明闭性。等距像因此是闭凸集。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

定义 $Q_t=(1-t)Q_0+tQ_1$，它是属于 $L^p$ 的非减代表函数，因此对应概率 $\mu_t=(Q_t)_\#du$。由等距公式，

$$
W_p(\mu_s,\mu_t)=\|Q_s-Q_t\|_p=|s-t|\|Q_1-Q_0\|_p,
$$

所以是常速测地线。若 $p>1$ 且端点不同，任意另一常速测地线中间点分位数 $q_t$ 满足 $\|Q_1-Q_0\|_p=\|q_t-Q_0\|_p+\|Q_1-q_t\|_p$，两增量的范数分别为总距离的 $t$ 和 $1-t$ 倍范数。由严格凸性，三角不等式取等号要求两个归一化增量相同，故 $q_t=Q_0+t(Q_1-Q_0)$。端点相同时所有距离为零，唯一常值曲线。$p=1$ 时 $\delta_0,\delta_1$ 的一条路径为 $\delta_t$，另一条为 $(1-t)\delta_0+t\delta_1$；对后者，分位数函数在 $1-t$ 处从零跳至一，两参数的函数差的绝对值积分等于 $|s-t|$，所以另一条也为常速测地线，但在内部参数处两曲线不等。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

令 $Q_i=Q_{\mu_i}$、$\overline Q=\sum_i\lambda_i Q_i$，由非减代表类的凸性知 $\overline Q$ 对应概率 $\overline\mu$。对任意候选分位数 $Q$，展开平方，交叉项因 $\sum_i\lambda_i(\overline Q-Q_i)=0$ 消失，故

$$
\sum_i\lambda_iW_2(\nu,\mu_i)^2=\sum_i\lambda_i\|Q-Q_i\|_2^2
=\|Q-\overline Q\|_2^2+\sum_i\lambda_i\|\overline Q-Q_i\|_2^2.
$$

第一项最小且仅在 $Q=\overline Q$ 几乎处处时为零，故唯一重心为 $\overline Q_\#du$。对 $\delta_0,\delta_2$ 等权，其分位数为常数零、二，平均常数一，所以重心 $\delta_1$，目标值 $(1^2+1^2)/2=1$。普通混合 $\nu=(\delta_0+\delta_2)/2$ 的到两端点距离平方各为二（确定点成本公式），目标值为2，故非重心。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

由假设 $\mu_i\in\mathcal P_p(\mathbb R)$，其分位数 $Q_i$ 均属于 $L^p(0,1)$。对每个 $u$，$\sum_i\lambda_i|q-Q_i(u)|^p$ 为严格凸连续函数，随 $|q|\to\infty$ 趋于正无穷，所以最小点存在且唯一。其导数除以 $p$ 是 $D_u(q)=\sum_i\lambda_i\operatorname{sign}(q-Q_i(u))|q-Q_i(u)|^{p-1}$，严格递增，在节点的最小值处非正，最大值处非负，故唯一根 $b(u)$ 位于两端之间。若 $u<v$，各节点均非减，所以对每个固定 $q$，$D_u(q)\ge D_v(q)$。以 $q=b(u)$ 得 $D_v(b(u))\le0$，故其唯一根满足 $b(v)\ge b(u)$。于是 $b$ 非减可测，$|b|^p\le\sum_i|Q_i|^p$，故属于 $L^p$ 并诱导相应的概率测度。逐点最小性经积分给出整体目标的最小值；若另一个候选分位数与 $b$ 在正测度集上不同，严格逐点最小性使其目标函数差在该集上严格为正（其余非负），积分严格正。因此唯一。$p=2$ 时根方程化为 $\sum_i\lambda_i(q-Q_i(u))=0$，所以 $b(u)=\sum_i\lambda_iQ_i(u)$，恢复平方距离的重心公式。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

在 $\mu_i\in\mathcal P_1(\mathbb R)$ 且权重为正、和为一的假设下，对节点 $a_i=Q_i(u)$，变分参数 $q$ 的左、右、相等的节点总权重分别记为 $L,R,C$，其和为一。加权绝对值目标的次梯度区间为 $[L-R-C,L-R+C]=[2L-1,1-2R]$，故该区间含零当且仅当 $L,R\le1/2$，这恰是加权中位数。最小中位数为使累计权重至少一半的最小阈值。当 $u$ 增加时每个节点非减，固定阈值的累计质量非增，所以该最小阈值非减。它位于最小与最大节点之间，绝对值受 $\max_i |Q_i(u)|$ 控制而可积；因此它诱导一个 Wasserstein 重心。对等权 $\delta_0,\delta_2$，任意 $\nu$ 的目标由确定点成本公式为

$$
\frac12\int (|x|+|x-2|)\,d\nu(x)\ge1.
$$

括号内在 $[0,2]$ 等于 2，区间外严格大于 2，故目标取一当且仅当 $\nu([0,2])=1$。因而所有支撑于该区间的概率构成重心的全体。

</div>

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

对任意耦合，成本积分由边缘性质等于 $\int a\,d\mu+\int b\,d\nu$，不依赖联合分布。取 $\phi=a,\psi=b$；两势之和逐点等于成本，因此对偶值也等于该常数，且接触集为整个 $X\times Y$。弱对偶即证明任意耦合均最优。

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

对 $x,x',y\in[0,1]$，

$$
|(x-y)^2-(x'-y)^2|=|x-x'||x+x'-2y|\le 2|x-x'|.
$$

由对称性得第二变量的相应估计。故两个一致连续模的上界均可取 $2\delta$。原问题与离散问题的最优值之差的绝对值不超过 $4\delta$；延拓后的连续对偶值至少 $P_\delta-4\delta$，结合原问题误差，又至少 $P-8\delta$。该估计为一致误差上界，不要求划分达到该上界。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

记非对角矩阵元素 $g_{10},g_{01}$，边缘条件给 $g_{10}-g_{01}=a-b$，故成本 $g_{10}+g_{01}\ge|a-b|$。令位置 $(1,1)$ 的质量为 $\min(a,b)$，令位置 $(0,0)$ 的质量为 $\min(1-a,1-b)$，剩余质量仅分配至所需的一个非对角位置，达到下界。

若 $a\ge b$，取 $\phi(x)=x,\psi(y)=-y$，则 $x-y\le|x-y|$，对偶值 $a-b$。若 $a<b$，取 $\phi(x)=-x,\psi(y)=y$，对偶值 $b-a$。特别 $a=b$ 时也可取零势。上述对偶势在有限离散空间连续，故最优值为 $|a-b|$。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

由强对偶和对偶实现取最优对偶势 $\phi,\psi$。最优耦合集中于接触集，而接触集为闭集，故满支撑意味着整个乘积空间都是接触集，即 $c(x,y)=\phi(x)+\psi(y)$。反向若有此表示，任意耦合的成本均相同，故所有耦合都最优。只有当边缘测度都满支撑时，才能保证存在一个满支撑最优耦合：此时乘积测度在每个非空开矩形上为正，因而满支撑。若任一边缘不满支撑，任何耦合都不可能在整个乘积空间满支撑，此时反向结论不蕴含满支撑耦合的存在性。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

设原势可行，则 $\psi(y)\le c(x,y)-\phi(x)$ 对每个 $x$ 成立，取最小值得 $\psi\le\phi^c=:\psi'$。而 $\phi+\psi'\le c$，由同样推理 $\phi\le(\psi')^{\bar c}=:\phi'$，且 $\phi'+\psi'\le c$。两势均逐点不减，故积分目标不减。由第二次替换的定义得 $\phi'=(\psi')^{\bar c}$。又新对可行，$\psi'\le(\phi')^c$；但 $\phi'\ge\phi$ 导致 $(\phi')^c\le\phi^c=\psi'$，从而等号成立。两次取最小值都产生连续函数，因为成本的一致连续模可独立于被最小化变量。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

任取闭包中的有限列 $(x_i,y_i)$，分别取 $\Gamma$ 中的序列逼近。每组逼近点均满足循环不等式，由成本函数连续性，令逼近指标趋于无穷即可得到闭包的循环不等式。

设 $r=d_X(x,x_0)$。任一链对应的终点函数 $F$ 都满足 $|F(x)-F(x_0)|\le\omega_X(r)$。因此 $F(x)\ge F(x_0)-\omega_X(r)\ge-\omega_X(r)$，取下确界得下界。零长度链的 $F(x_0)=0$，故 $\phi(x)\le F(x)\le\omega_X(r)$。合并两估计得所求上界，并特别给出全局有界性。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

选择 $0<\varepsilon\le\min\{g_{11},g_{22}\}$。将两条原边的质量各减去 $\varepsilon$，将交叉两边的质量各增加 $\varepsilon$，其他边不变。所得矩阵非负，且行和、列和不变，所以仍为同一边缘的耦合。成本改变量为

$$
\varepsilon[c(x_1,y_2)+c(x_2,y_1)-c(x_1,y_1)-c(x_2,y_2)]<0.
$$

因此原耦合非最优。该交换论证给出二环条件；在一般高维情形中，须使用所有有限循环的循环单调性判据。

</div>

<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

取凸势 $u(x)=x_1^2+x_1+x_2^2/4$，则 $\nabla u=T$，其 Hessian 矩阵 为正定对角矩阵 $\operatorname{diag}(2,1/2)$。图耦合的支撑包含于该凸势的梯度图中，故循环单调并最优。源测度对二维 Lebesgue 测度绝对连续，Brenier 定理保证图耦合唯一，且运输映射在 $\mu$-几乎处处的意义下唯一。计算

$$
\int_0^1\int_0^1\left[(x_1+1)^2+\frac{x_2^2}{4}\right]dx_1dx_2
=\frac73+\frac1{12}=\frac{29}{12}.
$$

</div>

<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

令 $\mu=\tfrac12(\delta_{e_1}+\delta_{-e_1})$，$\nu=\tfrac13\delta_{e_2}+\tfrac23\delta_{-e_2}$。每个可能点对的平方运输成本都是 $2$，故任意耦合均最优。以行顺序 $e_1,-e_1$、列顺序 $e_2,-e_2$，所有矩阵

$$
\begin{pmatrix}t&1/2-t\\1/3-t&1/6+t\end{pmatrix},\qquad 0\le t\le1/3,
$$

都非负且有指定行和与列和，所以存在至少两个不同的最优耦合。任何确定性映射的推前测度在 $e_2$ 的质量只能为 $0,1/2,1$，不可能等于 $1/3$，故不存在所要求映射。这说明若对源测度不加任何限制，既不能保证最优耦合唯一，也不能保证存在确定性运输映射；该例并未证明一般的无原子性已足以替代多维 Brenier 定理的绝对连续性。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

两点循环取 $x_0=0,x_1=h$，即 $\langle h,Ah\rangle\ge0$，故对称部分 $(A+A^T)/2$ 半正定。为证明对称性，循环条件给任意闭合多边形的细分点列 $z_0,\ldots,z_N=z_0$ 所对应的不等式

$$
\sum_{k=0}^{N-1}\langle Az_k,z_{k+1}-z_k\rangle\le0.
$$

沿矩形各边作最大分段长度趋于零的细分，上述和趋于线积分 $\oint\langle Az,dz\rangle$。沿相反方向循环时线积分变号，故它必须为零。取由 $0,e_i,e_i+e_j,e_j,0$ 组成的单位矩形，各边线积分之和为

$$
\frac12 A_{ii}
+A_{ji}+\frac12 A_{jj}
-\frac12 A_{ii}-A_{ij}
-\frac12 A_{jj}=A_{ji}-A_{ij}.
$$

故对任意一对坐标均有 $A_{ji}=A_{ij}$，即 $A$ 对称；结合前述二次型条件即半正定。反之，任意对称半正定 $A$ 的映射为凸二次势的梯度，因而循环单调。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

两个经验测度分别为 $\mu_x=n^{-1}\sum_i\delta_{x_i}$、$\mu_y=n^{-1}\sum_i\delta_{y_i}$。令 $\gamma=n^{-1}\sum_i\delta_{(x_i,y_i)}$，其第一和第二边缘分别为 $\mu_x,\mu_y$。故

$$
W_p(\mu_x,\mu_y)\le\left(\frac1n\sum_i d(x_i,y_i)^p\right)^{1/p}.
$$

对于固定目标 $\mu\in\mathcal P_p(S)$，由距离的反向三角不等式，

$$
|W_p(\mu_x,\mu)-W_p(\mu_y,\mu)|\le W_p(\mu_x,\mu_y)
\le\left(\frac1n\sum_i d(x_i,y_i)^p\right)^{1/p}.
$$

样本坐标在乘积拓扑下变化并收敛时，最后一项趋零，故上述函数连续，因而 Borel 可测。

</div>

<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

设共同支撑的不同点为 $z_j$，质量向量为 $u_j,v_j$。在 $(z_j,z_j)$ 上赋予质量 $\min(u_j,v_j)$，成本为零。未配对的行列质量分别为 $u_j'=(u_j-v_j)_+$、$v_j'=(v_j-u_j)_+$，两者总质量相同，记为

$$
m'=\sum_ju_j'=\sum_jv_j'=\frac12\sum_j|u_j-v_j|.
$$

若 $m'=0$，两测度相同，公共质量的对角耦合已具有指定边缘。若 $m'>0$，对剩余质量按 $u_i'v_j'/m'$ 配对，所得行和与列和恰为所需剩余质量。剩余每个运输点对的单位质量成本至多 $D^p$，总成本至多 $D^p m'$。故结论成立。

</div>

<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

取包含 $z_1=x_0$ 的可数稠密序列 $z_j$。由可分性，对任意 $x$ 和 $\varepsilon>0$，存在 $z_j$ 使 $d(x,z_j)<\varepsilon$，故当 $m\ge j$，最近点量化误差不超过 $\varepsilon$。该最小距离随 $m$ 非增，从而逐点趋于零。又因基点始终在候选集，$d(x,q_m(x))\le d(x,x_0)$，后者的 $p$ 次方可积。由支配收敛，$\int d(x,q_m(x))^p d\mu(x)\to0$。各 $q_m$ 的 Borel 可测性由有限个连续距离的比较及最小编号规则保证。可分性用于构造可逐点逼近全空间的可数稠密序列，若没有这种条件，不能直接使用上述构造；不过对某些非可分空间的特定测度，仍可能有具有全测度的可分子空间。

</div>

<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

令 $K=\sum_{i=1}^n\mathbf1_{\{X_i=1\}}\sim\operatorname{Bin}(n,q)$，经验测度在点一的质量为 $K/n$。两个支撑点的距离为一，任何耦合将至少 $|K/n-q|$ 的质量从一个点移至另一点，而将公共质量置于对角线并将差额从质量过多的点运至另一点可达到该成本。因此

$$
W_p(\mu_n,\mu)^p=|K/n-q|.
$$

利用方差及 Cauchy–Schwarz 不等式可得期望上界

$$
\mathbb E W_p(\mu_n,\mu)^p\le \sqrt{\mathbb E(K/n-q)^2}
=\sqrt{q(1-q)/n}.
$$

若 $q=0$ 或 $q=1$，两边都是零。成本的形式与 $p$ 无关，是因为非对角距离为一且 $1^p=1$，这里讨论的是距离的 $p$ 次方，而不是距离自身。

</div>

<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

网格中心的个数为 $m=M^d$，每个点至最近中心的距离不超过 $\sqrt d/(2M)$，且量化支撑直径不超过 $\sqrt d$。代入正文的定量误差上界，以第二项估计频率上界中的 $\min$，得

$$
(\mathbb EW_p(\mu_n,\mu)^p)^{1/p}
\le\frac{\sqrt d}{M}+\sqrt d\,2^{-1/p}M^{d/(2p)}n^{-1/(2p)}.
$$

取 $M=\lceil n^{1/(2p+d)}\rceil$，有 $n^{1/(2p+d)}\le M\le2 n^{1/(2p+d)}$。第一项至多 $\sqrt d\,n^{-1/(2p+d)}$，第二项关于 $n$ 的幂指数为

$$
\frac{d}{2p(2p+d)}-\frac1{2p}=-\frac1{2p+d}.
$$

故左侧为 $O_{d,p}(n^{-1/(2p+d)})$，取 $p$ 次方即得 $O_{d,p}(n^{-p/(2p+d)})$。

</div>

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

对最细层各单元 $C$，从两个限制测度中各截取质量 $\min(\mu(C),\nu(C))$ 并构造子耦合。剩余两边质量分别为正负部分 $(\mu(C)-\nu(C))_+$ 与 $(\nu(C)-\mu(C))_+$，因此仅一侧具有剩余质量，且该质量等于绝对差。假设某层每个子单元已处理且此结论成立，父单元的两边剩余质量记为 $u_C,v_C$。由子单元分割与归纳假设，

$$
u_C-v_C=\sum_{C'\subset C}(\mu(C')-\nu(C'))=\mu(C)-\nu(C).
$$

再构造质量为 $\min(u_C,v_C)$ 的子耦合，剩余差不变且仅一边非零，故结论由逐层归纳成立。

每层耦合只使用此前未配对的限制测度，因此两个边缘分别为从对应剩余测度中扣除的子测度。第零层的差为零，故最后再配对后两边均无剩余。所有轮次所得测度之和的第一边缘为整个 $\mu$、第二边缘为整个 $\nu$，是具有指定边缘的概率耦合。最细层耦合总质量至多一、层 $j-1$ 所配对质量至多 $L_j/2$；乘相应直径的 p 次方即得到多尺度运输成本界。

</div>

<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

令 $u_C=\mu(C)$，$u_{n,C}=\mu_n(C)$，则 $\mathbb E|u_{n,C}-u_C|^2=u_C(1-u_C)/n$。由 Cauchy–Schwarz，

$$
\mathbb EL_j\le n^{-1/2}\sum_C\sqrt{u_C(1-u_C)}
\le n^{-1/2}\sqrt{2^{dj}\sum_Cu_C}
=n^{-1/2}2^{dj/2}.
$$

绝对差之和不超过二，故可取两个上界的最小值。令 $j_*=\lfloor(\log_2n)/d\rfloor$，则第一段级数不超过 $n^{-1/2}\sum_{j=1}^{j_*}r^j$，其中 $r=2^{d/2-p}$；第二部分至多 $2\cdot 2^{-p(j_*+1)}/(1-2^{-p})\le 2n^{-p/d}/(1-2^{-p})$。若 $r<1$，第一部分由 $n^{-1/2}r/(1-r)$ 控制，且第二部分更小；若 $r=1$，第一部分正好为 $j_*n^{-1/2}$，加上第二部分得 $O(n^{-1/2}\log(1+n))$；若 $r>1$，第一部分至多 $n^{-1/2}r^{j_*+1}/(r-1)$，用 $2^{j_*}\le n^{1/d}$ 得 $O(n^{-p/d})$。代回多尺度公式即得三种期望成本上界。

</div>

<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

对任意固定 $x$，独立同分布的样本给出 $F_n(x)$ 为独立 Bernoulli$(F(x))$ 变量的平均，故 $\mathbb E|F_n(x)-F(x)|\le\sqrt{F(x)(1-F(x))/n}$。由 Tonelli 定理及分布函数距离公式可得

$$
\mathbb E W_1(\mu_n,\mu)
\le n^{-1/2}\int_0^1\sqrt{F(x)(1-F(x))}\,dx
\le \frac1{2\sqrt n},
$$

因为 $s(1-s)\le1/4$ 对 $0\le s\le1$。这个界无需额外密度条件，也无需网格分割。一维且 $p=1$ 时属于 $d<2p$ 的情形，速率与多尺度界一致，并给出显式常数。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

令 $A=\operatorname{supp}\nu$ 且 $|A|\le n$。任意耦合的第二坐标几乎必然落于 $A$，故点态成本至少 $\operatorname{dist}(x,A)^p$，积分即得到相应下界。记 $B(A,r)=\{x:\operatorname{dist}(x,A)<r\}$，它被 $n$ 个半径 $r$ 的欧氏球覆盖，因此单位立方体内的 Lebesgue 质量不超过 $nv_dr^d$。令 $r=(2nv_d)^{-1/d}$，则立方体中测度至少为 $1/2$ 的点满足距离不小于 $r$。所以

$$
W_p(\mu,\nu)^p\ge r^p/2=\tfrac12(2v_d)^{-p/d}n^{-p/d}.
$$

经验测度的支撑对每个样本实现都至多有 $n$ 个不同点，故无论这些点如何随机产生，上述不等式对每个样本实现均成立，因而取期望后仍成立。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

设 $S_n$ 为 $n$ 个独立均值为零、等概率取 $\pm1$ 的 Rademacher 变量之和。二阶矩等于 $n$，四阶矩展开中仅同一指标出现四次的项和两个指标各出现两次的项非零，故 $\mathbb ES_n^4=n+6\binom n2=3n^2-2n\le3n^2$。令 $A=\{S_n^2\ge n/2\}$，则

$$
n=\mathbb ES_n^2\le n/2+\mathbb E(S_n^2\mathbf1_A)
\le n/2+\sqrt{\mathbb ES_n^4\,\mathbb P(A)}.
$$

故 $\mathbb P(A)\ge1/12$。从而 $\mathbb E|S_n|\ge\sqrt{n/2}/12$。因两个支撑点距离为一，$W_p(\mu_n,\mu)^p=|S_n|/(2n)$，得到

$$
\mathbb EW_p(\mu_n,\mu)^p\ge\frac{1}{24\sqrt{2n}}.
$$

这给出了任意 $d\ge1$ 的某个分布的 $n^{-1/2}$ 下界。临界维数 $d=2p$ 的多尺度方法给出的统一上界有额外 $\log(1+n)$；本例下界只包含 $n^{-1/2}$，不能据此判定对数因子的必要性或可去除性。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

在每个环带内部完成多尺度耦合后，两侧剩余测度至多一侧非零，质量总和恰为 $L_{\ell,0}$。跨环带的剩余质量耦合 $\pi$ 的两个边缘为全部剩余测度；它们总质量相同，可在非零时由归一化乘积构造。由 $\|x-y\|^p\le2^{p-1}(\|x\|^p+\|y\|^p)$，

$$
\int\|x-y\|^p d\pi\le
2^{p-1}\left(\int\|x\|^pd\pi_1+\int\|y\|^pd\pi_2\right)
\le C_{d,p}\sum_{\ell\ge0}2^{p\ell}L_{\ell,0},
$$

因为在 $A_\ell$ 内欧氏范数至多 $\sqrt d\,2^\ell$。各环带内部的最细层误差由 $C_{d,p}2^{-pJ}\sum_\ell 2^{p\ell}[\mu(A_\ell)+\nu(A_\ell)]$ 控制。当 $\ell\ge1$，$x\in A_\ell$ 蕴含 $2^{p\ell}\le2^p\|x\|_\infty^p\le2^p\|x\|^p$；第零层权重为一。于是共同和有限，乘 $2^{-pJ}$ 趋零。因此令层数趋于无穷时，最细层成本项趋于零。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

对分割单元 $C$，经验频率 $U_n$ 是 Bernoulli$(\mu(C))$ 变量的平均，故

$$
\mathbb E|U_n-\mu(C)|\le\sqrt{\mu(C)(1-\mu(C))/n}\le\sqrt{\mu(C)/n}.
$$

在一个环带内，第 $j$ 层最多 $2^{dj}$ 个分割单元，质量和为 $b_\ell$。由 Cauchy–Schwarz 得

$$
\mathbb E L_{\ell,j}\le n^{-1/2}\sqrt{2^{dj}b_\ell}
=b_\ell\,2^{dj/2}(n b_\ell)^{-1/2}
$$

对 $b_\ell>0$ 成立。另外 $L_{\ell,j}\le b_\ell+\mu_n(A_\ell)$，期望不超过 $2b_\ell$，故可用两上界的最小值。这个形式与总质量一、样本数 $n b_\ell$ 的频率误差类似，但这里并未假设每个环带内恰有 $n b_\ell$ 个样本；该估计源于未作条件化的经验频率方差。若 $b_\ell=0$，各样本落入该环带的事件均为零概率事件，贡献为零。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

当 $p=1,d=3$，$d>2p$，故 $a=p/d=1/3$ 且 $r_d=0$。若 $r=2$，则 $b=(2-1)/2=1/2>a$，因此 $\mathbb E W_1(\mu_n,\mu)\le C M_2^{1/2}n^{-1/3}$，此时收敛幂指数由维数决定。如果改为 $r=3/2$，$b=(3/2-1)/(3/2)=1/3=a$，幂指数未改变，但出现临界矩的对数修正：

$$
\mathbb E W_1(\mu_n,\mu)\le C M_{3/2}^{2/3}n^{-1/3}(1+\log n).
$$

因此矩条件降低至这一临界值时，所得收敛上界增添对数因子。若继续降低 $r$ 至 $(1,3/2)$，则尾矩指数成为两指数中较小者。

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

当 $p=d=1$，有 $d<2p$，故 $a=1/2$、$r_d=0$。$r=2$ 给 $b=1/2$，恰为矩临界情形，因此本章界为

$$
\mathbb EW_1(\mu_n,\mu)\le C M_2^{1/2}(1+\log n)n^{-1/2}.
$$

当 $d=2,p=1$，维数恰等于 $2p$，环带内部的多尺度估计已有一个对数因子，且 $a,b$ 仍然相等。因此统一估计各环带的对数因子后，得到 $C M_2^{1/2}(1+\log n)^2n^{-1/2}$。第二个对数来自跨环带求和的临界矩情形。该双对数因子来自当前证明的上界，不证明它对所有分布都不可改进。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

设 $D_c(x)=cx$，$\mu_c=(D_c)_\#\mu,\nu_c=(D_c)_\#\nu$。对于任意 $\gamma\in\Pi(\mu,\nu)$，其推前测度 $(D_c,D_c)_\#\gamma$ 为 $\mu_c,\nu_c$ 的耦合，成本恰为 $c^p$ 倍。取下确界给 $W_p(\mu_c,\nu_c)^p\le c^p W_p(\mu,\nu)^p$。使用逆缩放 $D_{1/c}$ 得反向不等式，故等号。若 $M_r>0$，用 $c=M_r^{-1/r}$ 归一化，使缩放后的最大范数 $r$ 阶矩为一；经验测度与目标同步缩放。原来的成本等于归一化成本乘 $c^{-p}=M_r^{p/r}$，从而得到所述尺度因子。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

设原经验测度为 $\nu$。若 $x_i$ 的重数为 $m$，$\nu(\{x_i\})=m/n$，所以耦合 $\gamma$ 在集合 $\{x_i\}\times S$ 上的限制测度有质量 $m/n$。取其 $1/m$ 倍 $\gamma_i$，其第一边缘为 $(1/n)\delta_{x_i}$，第二边缘 $\rho$ 为质量 $1/n$ 的正测度，且 $\gamma-\gamma_i$ 非负。定义

$$
\gamma'=\gamma-\gamma_i+\delta_{x'_i}\otimes\rho.
$$

第一边缘为 $\nu-(1/n)\delta_{x_i}+(1/n)\delta_{x'_i}=\nu'$；第二边缘变化为 $-\rho+\rho=0$，仍是 $\mu$。新耦合从原成本中扣除非负的运输成本，并增加不超过 $D^p/n$ 的运输成本，故新成本至多原成本加 $D^p/n$。取成本任意接近下确界的原耦合，再交换新旧样本，得到绝对变化至多 $D^p/n$。

</div>

<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

若 $D=0$，运输成本恒为零，任意正阈值的尾概率为零。以下设 $D>0$。令 $F$ 为关于样本的运输成本函数，固定 $X_1,\ldots,X_{i-1}$，记

$$
g_i(z)=\mathbb E_{X_{i+1},\ldots,X_n}F(X_1,\ldots,X_{i-1},z,X_{i+1},\ldots,X_n).
$$

因样本独立，Doob 鞅的第 i 项 $M_i=g_i(X_i)$。任意两个 $z,z'$ 对固定未来样本的函数差至多 $D^p/n$，积分后的差亦满足该界，故 $g_i$ 的范围长度至多 $D^p/n$。$M_{i-1}$ 是其条件均值，从而 $M_i-M_{i-1}$ 条件均值零且范围长度仍至多 $D^p/n$。由 Hoeffding 引理可得

$$
\mathbb E[e^{s(M_i-M_{i-1})}\mid X_1,\ldots,X_{i-1}]
\le e^{s^2D^{2p}/(8n^2)}.
$$

由全期望公式逐层迭代可得 $\mathbb Ee^{s(F-\mathbb EF)}\le e^{s^2D^{2p}/(8n)}$。对上尾应用 Chernoff 方法，取 $s=4nt/D^{2p}$，得到 $\mathbb P(F-\mathbb EF\ge t)\le e^{-2nt^2/D^{2p}}$；对相反数同理。再将两尾概率相加，得 $2e^{-2nt^2/D^{2p}}$ 的双侧界。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

当 $[0,1]$ 上 $p=1$ 时，直径为一，第86.4节习题3给出 $\mathbb EW_1(\mu_n,\mu)\le1/(2\sqrt n)$。取 $t=\sqrt{\log(2/\delta)/(2n)}$，则集中不等式的右端为 $\delta$，于是以至少 $1-\delta$ 的概率，

$$
W_1(\mu_n,\mu)\le\frac1{2\sqrt n}+
\sqrt{\frac{\log(2/\delta)}{2n}}.
$$

如果右端大于一，可将其替换为与直径上界一的最小值。该结果对任意支撑于区间的概率成立，无需假设存在密度。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

第86章给 $\mathbb EW_p(\mu_n,\mu)^p\le C_{d,p}n^{-p/d}$，因为 $d>2p$。对 $n\ge2$，取 $c=1$ 和 $D=\sqrt d$，集中界给

$$
\mathbb P\left(W_p(\mu_n,\mu)^p>
C_{d,p}n^{-p/d}+d^{p/2}\sqrt{\log n/n}\right)\le 2n^{-2}.
$$

上述概率的级数收敛，Borel–Cantelli 第一引理给几乎所有样本序列仅有限次不满足相应误差上界。因 $p/d<1/2$，$\sqrt{\log n/n}=o(n^{-p/d})$，故几乎必然 $W_p^p=O(n^{-p/d})$，取 $p$ 次根得 $W_p=O(n^{-1/d})$。几乎必然结论的有限起始阈值可以依赖样本实现。

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

若 $\|x\|_\infty\le R$，则截断位移为零；否则逐坐标截断的位移欧氏范数不超过原范数，故

$$
\mathbb E\|X-T_RX\|^p
\le\mathbb E[\|X\|^p\mathbf1_{\{\|X\|_\infty>R\}}]
\le M_rR^{p-r}.
$$

目标测度的图耦合给出确定性误差上界 $(M_rR^{p-r})^{1/p}$。经验测度与其截断测度的图耦合成本至多样本位移的 $p$ 阶均值，其期望不超过同一数，应用 Markov 不等式可得以至少 $1-\eta$ 的概率相应误差不超过 $(M_rR^{p-r}/\eta)^{1/p}$。截断分布的集中不等式给出的误差界以至少 $1-\delta$ 的概率成立；若 $\eta,\delta>0$ 且和小于一，则两事件同时成立的概率至少为 $1-\eta-\delta$，不需要它们独立，三角不等式将三项误差相加即得结论。

现在固定 $M_r,\eta,\delta$ 等，令 $\omega_n=\varsigma_{n,d,p}+n^{-1/2}$，取 $R=\omega_n^{-1/r}$。两项尾部误差为 $O(R^{1-r/p})=O(\omega_n^{1/p-1/r})$。中间项的 $p$ 次方至多常数倍 $R^p\omega_n$，故取 $p$ 次方根也为 $O(R\omega_n^{1/p})=O(\omega_n^{1/p-1/r})$。因此采用该截断半径所得的整体概率误差界为 $O(\omega_n^{1/p-1/r})$，常数可以依赖固定的矩和风险容限。

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

令 $U$ 为 $(0,1)$ 上均匀随机变量，两个广义逆分位数函数 $Q_i(u)=\inf\{x:F_i(x)\ge u\}$ 确定随机变量 $Q_i(U)$，各自分布函数为 $F_i$。对每个 $x$，事件 $Q_i(U)\le x$ 与 $U\le F_i(x)$ 几乎必然等价（可从分位定义和分布函数右连续性验证），不要求严格单调。对任意实数 $y_1,y_2$，示性函数之差的绝对值在实直线上的积分为 $|y_1-y_2|$，由 Tonelli 定理，该耦合的平均成本为

$$
\mathbb E|Q_1(U)-Q_2(U)|=\int_\mathbb R|F_1(x)-F_2(x)|dx.
$$

反之，任意耦合 $(Y_1,Y_2)$ 的同一积分表达式通过 $\mathbb E|\mathbf1_{\{Y_1\le x\}}-\mathbf1_{\{Y_2\le x\}}|\ge|F_1(x)-F_2(x)|$ 可得成本下界。因此该共同分位耦合达到最小成本。原子对应分位数函数的常值区间，事件关系不受影响。

</div>
<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

令 $p=F(v)-F(u)$。经验过程的增量为 $n^{-1/2}\sum_{i=1}^n(\mathbf1_{\{u<X_i\le v\}}-p)$，各项独立、零均值，故方差为 $p(1-p)$。由协方差公式可得布朗桥增量的方差

$$
\mathbb E (B(F(v))-B(F(u)))^2
=F(v)-F(u)-(F(v)-F(u))^2=p(1-p).
$$

两者相等，即使在端点或区间内有原子也成立。

</div>
<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

等宽分割的 $\delta=3/m$。第89.3节的两种误差的 $L^2$ 上界均为 $\sqrt{3\cdot 3/m}=3/\sqrt m$。要求 $3/\sqrt m\le0.01$，等价于 $m\ge300^2=90000$。故由此误差上界保证的最小分割数为 90 000，这是统一的充分条件，不是对具体分布所需的最优网格。

</div>
<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

令 $K_n=\#\{i:X_i=0\}$，则 $K_n$ 服从参数 $n,1/4$ 的二项分布。分布函数在 $[0,2)$ 上的差为 $K_n/n-1/4$，因此

$$
\sqrt n W_1=2|K_n-n/4|/\sqrt n\Longrightarrow 2|Z|,\quad Z\sim N(0,3/16).
$$

即极限为 $\sqrt3/2$ 倍标准半正态随机变量。桥积分在该区间上恰为 $2|B(1/4)|$，桥值所服从的中心正态分布的方差为 $3/16$，两者一致。

</div>
<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

总体分布函数在 $[-1,0)$ 为 $1/3$，在 $[0,2)$ 为 $2/3$，其他位置（除端点之外）为零或一。故桥积分为 $|Z_1|+2|Z_2|$，其中 $Z_1=B(1/3)$、$Z_2=B(2/3)$。两者的联合高斯随机向量的均值为零，方差均为 $2/9$，协方差为 $1/3-(1/3)(2/3)=1/9$，故协方差矩阵为

$$
\frac19\begin{pmatrix}2&1\\1&2\end{pmatrix}.
$$

上述两个中心高斯分量的平方协方差为 $2(1/9)^2>0$（由二元高斯四阶矩公式，亦可将第二分量分解为第一分量的线性函数与独立中心高斯余项求得）。故绝对值分量并不独立，不能按独立半正态变量计算该加权和。

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

设 $M=\mathbb E|X|^{2+\epsilon}<\infty$。对 $x\ge1$，$1-F(x)=\mathbb P(X>x)\le M x^{-(2+\epsilon)}$，故 $\sqrt{F(x)(1-F(x))}\le\sqrt M x^{-1-\epsilon/2}$。对 $x\le-1$，$F(x)=\mathbb P(X\le x)\le\mathbb P(|X|\ge|x|)\le M |x|^{-(2+\epsilon)}$，同样有相应上界。两侧尾积分收敛，而中间区间的被积函数至多 $1/2$，故 $J(F)<\infty$。

</div>
<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

均匀分布满足 $F(x)=x$（$x\in[0,1]$），其余区间被积函数为零。取 $x=\sin^2\theta$，$0\le\theta\le\pi/2$，有 $dx=2\sin\theta\cos\theta\,d\theta$，故

$$
J(F)=2\int_0^{\pi/2}\sin^2\theta\cos^2\theta\,d\theta
=\tfrac14\int_0^{\pi/2}(1-\cos4\theta)d\theta=\pi/8.
$$

第90.2节给出的期望极限常数为 $\sqrt{2/\pi}\cdot\pi/8=\sqrt{2\pi}/8$。

</div>
<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

$F$ 在 $[0,2)$ 的值为 $1/4$，所以 $J(F)=2\sqrt{(1/4)(3/4)}=\sqrt3/2$。由第89章，布朗桥积分随机变量为 $V=2|Z|$，$Z\sim N(0,3/16)$。因此

$$
\mathbb EV=\sqrt{\frac2\pi}\frac{\sqrt3}2,\qquad
\mathbb EV^2=4\cdot\frac3{16}=\frac34.
$$

这些分别是 $\sqrt n W_1$ 的期望及二阶矩的极限。

</div>
<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

可定义生存函数 $\overline F(x)=1$ 对 $x<0$，$\overline F(x)=e^{-2}$ 对 $0\le x<e$，以及 $\overline F(x)=x^{-2}(\log x)^{-2}$ 对 $x\ge e$。该函数非增、右连续并趋于零，因此确定集中于非负半轴的概率分布（在零有原子）。尾积分公式给

$$
\mathbb EX^2=2\int_0^\infty x\overline F(x)\,dx
<\infty
$$

因为远端积分等于正的有限常数倍 $\int_e^\infty [x(\log x)^2]^{-1}dx<\infty$。但当 $x$ 大时 $F(x)\ge1/2$，故 $\sqrt{F(x)(1-F(x))}\ge (1/\sqrt2)/(x\log x)$，其积分发散。由第90.3节可知，按样本量平方根缩放的经验 Wasserstein-1 距离族不紧，由第90.2节知其期望趋于无穷。这个例子表明有限二阶矩不足以保证 $J(F)$ 有限。

</div>
<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

令 $J_R$ 和 $V_R$ 如第90.3节。由中心正态随机变量绝对值的期望公式及 Minkowski 积分不等式可得 $\mathbb EV_R=\sqrt{2/\pi}J_R$ 和 $\|V_R\|_2\le J_R$。取 $J_R>0$ 的截断区间，令 $m_R=\mathbb EV_R>0$，将期望在 $V_R\le m_R/2$ 与补集分开，并对补集项应用 Cauchy–Schwarz：

$$
m_R\le m_R/2+J_R\,\mathbb P(V_R>m_R/2)^{1/2}.
$$

整理得概率不小于 $m_R^2/(4J_R^2)=1/(2\pi)$。如果 $J(F)=\infty$，对任意有限 $K$ 选择 $R$ 使 $m_R/2>K$；再由第89章局部收敛及 Portmanteau 的开集概率下极限界，得 $\liminf_n\mathbb P(V_n>K)\ge1/(2\pi)$。这一结论违反紧性要求的尾概率的一致趋零性质，但并未得到尾概率趋于一，因此不能直接宣称依概率趋于无穷。

</div>

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

由反三角不等式，

$$
|\psi_t(a,u)-\psi_t(a,v)|
\le t^{-1}|t(u-v)|=|u-v|.
$$

$\psi_0(a,\cdot)$ 是符号倍的线性函数或绝对值函数，二者同样 $1$-Lipschitz。两个函数均在 $u=0$ 为零，故绝对值不超过 $|u|$。当 $a=0$，两者相同；当 $a\ne0$ 且 $t|u|<|a|$，$a+tu$ 保持 $a$ 的符号，故 $\psi_t(a,u)=\operatorname{sgn}(a)u$。仅在集合 $\{0<|a|\le t|u|\}$ 上可能不同，此时将二者的绝对值上界相加，得差至多 $2|u|$，从而得到所述含示性函数的误差上界。

</div>
<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

令 $e_n(x)$ 为第91章定义的方向误差。若 $D(x)=0$，$e_n(x)=0$；若 $D(x)\ne0$，则

$$
\|e_n(x)\|_2^2\le4\mathbb E[U_n(x)^2\mathbf1_{\{|U_n(x)|\ge\sqrt n |D(x)|\}}]
\le\frac{4\mathbb EU_n(x)^4}{n|D(x)|^2}
\le\frac{16}{n|D(x)|^2}\longrightarrow0.
$$

这仅使用固定 $x$ 处的分布函数差非零，并不要求对所有这样的点有统一下界。同时， $\|e_n(x)\|_2\le2\sqrt{F(x)(1-F(x))}$，由 $J(F)<\infty$ 知该上界可积。因此由支配收敛定理得到 $\int\|e_n(x)\|_2dx\to0$，再应用 Minkowski 积分不等式可得整体积分误差在 $L^2$ 中趋零。

</div>
<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

令 $K_n$ 为样本中取值为零的个数，服从 $\mathrm{Bin}(n,p)$，则

$$
W_1(\mu_n,\nu)=|K_n/n-q|,\qquad W_1(\mu,\nu)=|p-q|.
$$

若 $p=q$，$Z_n=|(K_n-np)/\sqrt n|$，依分布趋于 $|Z|$，其中 $Z\sim N(0,p(1-p))$。若 $p\ne q$，由大数定律 $K_n/n-q$ 与 $p-q$ 同号的概率趋于一，所以 $Z_n$ 与 $\operatorname{sgn}(p-q)(K_n-np)/\sqrt n$ 以趋于一的概率相等，极限为中心正态 $N(0,p(1-p))$。桥表达式在 $[0,1)$ 上分别给 $|B(p)|$ 和 $\operatorname{sgn}(p-q)B(p)$，与上述极限一致。

</div>
<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

运输到原点的点质量测度只有一个耦合：由于全部样本非负，$W_1(\mu_n,\delta_0)=n^{-1}\sum_i X_i$、$W_1(\mu,\delta_0)=1/2$。由样本均值的中心极限定理，极限为方差 $\operatorname{Var} X=1/12$ 的中心正态。也可用布朗桥表示：$D(x)=x-1<0$ 在 $[0,1)$ 内，故极限 $Z=-\int_0^1B(x)dx$。其方差为

$$
\int_0^1\int_0^1(\min(x,y)-xy)dxdy=\frac13-\frac14=\frac1{12}.
$$

该积分为中心高斯随机变量，且方差与样本均值所得极限相同。

</div>
<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

在 $[0,1)$ 上 $F=G=1/3$；在 $[1,2)$ 上 $F=2/3$、$G=5/6$，故 $D<0$。其他区间桥为零。极限为

$$
Z=|B(1/3)|-B(2/3),\qquad
\mathbb EZ=\sqrt{2/\pi}\sqrt{2/9}=\frac2{3\sqrt\pi}.
$$

在第一个区间总体分布函数相等，中心化绝对值的方向导数必须取绝对值而不是某个固定符号的线性函数。若将方向导数替换为线性映射，则该项被遗漏，并错误得到极限期望为零。

</div>

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

单样本归一化过程 $\sqrt n(F_n-F)$ 的协方差为 $C_F(x,y)=F(\min(x,y))-F(x)F(y)$；第二样本对应的协方差核为 $C_G$。两个样本序列独立，交叉协方差为零，故

$$
\operatorname{Cov}(U_{n,m}(x),U_{n,m}(y))
=\frac{m}{n+m}C_F(x,y)+\frac{n}{n+m}C_G(x,y).
$$

有效尺度 $a_{n,m}$ 除以第一样本的 $\sqrt n$ 等于 $\sqrt{m/(n+m)}$，第一项的协方差权重为该系数的平方；相应第二项乘 $n/(n+m)$。所以比例 $n/(n+m)\to\lambda$ 时权重分别为 $1-\lambda,\lambda$。有限维高斯极限的协方差即两个协方差核的极限加权和。

</div>
<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

定义 $B_*=\sqrt{1-\lambda}B_1-\sqrt\lambda B_2$。该过程具有连续样本路径，且有限维向量为中心高斯随机向量。由独立性可得其协方差

$$
\mathbb E B_*(s)B_*(t)=((1-\lambda)+\lambda)(\min(s,t)-st)=\min(s,t)-st .
$$

因此为标准布朗桥。若 $n=m$，$a_{n,n}=\sqrt{n/2}$，所以

$$
\sqrt n W_1(\mu_n,\nu_n)\Longrightarrow \sqrt2\int_\mathbb R |B(F(x))|dx ,
$$

相对于有效尺度下的极限，多出因子 $\sqrt2$，不表示总体分布发生变化。

</div>
<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

两个分布函数仅在 $[0,2)$ 上可能取非平凡值，分别取 $p,q$。令 $Z=\sqrt{1-\lambda}B_1(p)-\sqrt\lambda B_2(q)$，为中心正态随机变量，方差 $v=(1-\lambda)p(1-p)+\lambda q(1-q)$。若 $p=q$，总体距离为零，极限是 $2|Z|$，即 $2\sqrt{p(1-p)}$ 倍标准半正态变量（若共同概率为零或一，则退化为零）。若 $p\ne q$，极限为 $2\operatorname{sgn}(p-q)Z$，中心正态，方差 $4v$。这里两种中心化距离均使用有效尺度 $a_{n,m}$。

</div>
<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

同总体时第92.4节给 $\sqrt{n/2}\mathbb E W_1\to\sqrt{2/\pi} J(F)$。均匀分布的 $J(F)=\pi/8$，故

$$
\sqrt n\,\mathbb EW_1\longrightarrow
\sqrt2\sqrt{2/\pi}\,\frac{\pi}{8}=\frac{\sqrt\pi}4.
$$

该期望极限需使用相应矩收敛结论，而不能仅由分布收敛推出。

</div>
<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

在有限区间 $[a,b]$ 上，$\|U_{n,m}(x)\|_4\le2\cdot4^{1/4}$ 且 $|\psi_t(D,U_{n,m})|\le|U_{n,m}|$。Minkowski 给 $\|Z_{n,m}[a,b]\|_4\le 2\cdot4^{1/4}(b-a)$。因此对 $K>0$，

$$
\mathbb E[|Z_{n,m}[a,b]|^2\mathbf1_{\{|Z_{n,m}[a,b]|^2>K\}}]
\le K^{-1}\mathbb E|Z_{n,m}[a,b]|^4\to0
$$

当 $K\to\infty$ 时，该收敛对样本量一致。故局部统计量的平方构成均匀可积族，结合局部分布收敛得到二阶矩极限。令 $I_R=[-R,R]$，利用

$$
\big|\|Z_{n,m}\|_2-\|Z_{n,m}[I_R]\|_2\big|
\le\|Z_{n,m}-Z_{n,m}[I_R]\|_2
\le\int_{\mathbb R\setminus I_R}(\sqrt{F(1-F)}+\sqrt{G(1-G)})dx
$$

对极限桥方向积分也有同一界。固定截断区间先令样本量趋于无穷，再令 $R\to\infty$ 得 $\|Z_{n,m}\|_2\to\|Z_\lambda\|_2$，故二阶矩收敛。仅有二阶矩一致有界不足以推出二阶矩收敛：例如随机变量取值为 $\sqrt n$ 的概率为 $1/n$，其余为零，则依分布趋零但二阶矩恒一；所以必须控制平方的均匀可积性或使用上述局部与尾部拼接。

</div>

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

给定原始样本，设自助样本为 $X^*_j$。则

$$
V_{n,m}(x)=m^{-1/2}\sum_{j=1}^m
(\mathbf1_{\{X_j^*\le x\}}-F_n(x)).
$$

各项条件均值为零，且条件独立。又同一样本在 $x,y$ 的两个示性函数的乘积等于 $\mathbf1_{\{X_j^*\le\min(x,y)\}}$，于是

$$
\operatorname{Cov}_*(V_{n,m}(x),V_{n,m}(y))
=F_n(\min(x,y))-F_n(x)F_n(y).
$$

若 $x\le y$，两个示性函数之差是 $\mathbf1_{\{x<X_j^*\le y\}}$，其条件事件概率 $d=F_n(y)-F_n(x)$，故归一化中心和的条件方差为 $d(1-d)$，与 $m$ 无关。特别条件点态二阶矩为 $F_n(x)(1-F_n(x))$。

</div>
<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

记小区间长度为 $w_i=x_{i+1}-x_i$、$d_i=F_n(x_{i+1})-F_n(x_i)\ge0$。对 $x\in[x_i,x_{i+1}]$，增量方差至多 $d_i$，故绝对增量的条件期望至多 $\sqrt{d_i}$。积分后，由 Cauchy–Schwarz 不等式可得

$$
\sum_iw_i\sqrt{d_i}\le
\left(\sum_iw_i\right)^{1/2}
\left(\sum_iw_i d_i\right)^{1/2}
\le\sqrt{(b-a)\delta\sum_i d_i}
\le\sqrt{(b-a)\delta}.
$$

其中 $w_i\le\delta$，而 $\sum_i d_i=F_n(b)-F_n(a)\le1$。这只用到经验分布的单调性与总增量至多一，不依赖经验分布函数的跳跃点数目，因此适用于任意数据轨道。对布朗桥复合过程的增量方差作相同估计即可。

</div>
<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

对固定 $x$，$nF_n(x)$ 是参数 $n,F(x)$ 的二项随机变量。因此 $\mathbb EF_n(x)=F(x)$，$\operatorname{Var}(F_n(x))=F(x)(1-F(x))/n$，所以

$$
\mathbb E F_n(x)(1-F_n(x))=
F(x)-F(x)^2-\frac{F(x)(1-F(x))}{n}
=(1-1/n)F(x)(1-F(x)).
$$

由条件均值为零、条件二阶矩以及 Minkowski 积分不等式，

$$
(\mathbb E\|V_{n,m}\|_1^2)^{1/2}
\le\int_{\mathbb R}\sqrt{\mathbb E\mathbb E_*|V_{n,m}(x)|^2}\,dx
=\sqrt{1-1/n}\,J(F).
$$

令 $T_n(R)=\int_{|x|>R}\sqrt{F_n(x)(1-F_n(x))}\,dx$，由 Cauchy–Schwarz 和 Tonelli 定理得 $\mathbb ET_n(R)\le\int_{|x|>R}\sqrt{F(1-F)}\,dx$。由 Markov 不等式，对任意 $\epsilon>0$，

$$
\sup_n\mathbb P(T_n(R)>\epsilon)\le\epsilon^{-1}\int_{|x|>R}\sqrt{F(1-F)}\,dx\longrightarrow0
$$

当 $R\to\infty$。因此得到依概率的统一尾积分控制；并不保证每个原样本序列在所有 $R,n$ 下有同一个确定的尾界。

</div>
<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

固定原始数据及向量 $a\in\mathbb R^k$，设 $Z_{n,j}=\sum_{i=1}^k a_i(\mathbf1_{\{X_j^*\le x_i\}}-F_n(x_i))$，则 $\sum_i a_i V_{n,m}(x_i)=m^{-1/2}\sum_{j=1}^m Z_{n,j}$，其中各 $Z_{n,j}$ 条件独立同分布、条件均值为零，且绝对值不超过 $\sum_i|a_i|$。令条件方差 $v_n^2=a^{\mathsf T}\Sigma_n a$，由协方差计算，$\Sigma_n$ 的元素为 $F_n(x_i\wedge x_j)-F_n(x_i)F_n(x_j)$。

对固定实数 $u$，Taylor 展开可得

$$
\mathbb E_*\exp(iuZ_{n,1}/\sqrt m)
=1-\frac{u^2v_n^2}{2m}+O_{a,u}(m^{-3/2}),
$$

其中余项的上界对原始数据一致，因为 $Z_{n,1}$ 一致有界。固定满足 $F_n(x_i)\to F(x_i)$ 的任意原样本序列后，$v_n^2\to v^2=a^{\mathsf T}\Sigma a$。条件特征函数为上述表达的 $m$ 次幂，且 $m\to\infty$，故趋于 $e^{-u^2v^2/2}$。由特征函数连续性定理得条件正态极限。当 $v=0$ 时，极限特征函数恒为1，表示集中于零的退化分布。再由 Cramér–Wold 原理得到有限维联合极限。

</div>
<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

令 $Q=\mathcal L(U)$，给定乘积空间的测试函数 $H$，满足 $\|H\|_\infty\le1$ 且 Lipschitz 常数至多一，给定原始数据后固定第一坐标 $u=U_n$。由条件分布与 $Q$ 的有界 Lipschitz 距离，有

$$
\left|\mathbb E H(U_n,V_{n,m})-\mathbb E\int H(U_n,v)dQ(v)\right|
\le\mathbb E d_{\rm BL}(\mathcal L_*(V_{n,m}),Q)\to0.
$$

因为上述随机距离至多2且依概率趋零。再令 $\widetilde H(u)=\int H(u,v)dQ(v)$，其绝对值上界与 Lipschitz 常数均至多一。原经验过程的弱收敛给 $\mathbb E\widetilde H(U_n)\to\int\widetilde H(u)dQ(u)$，极限即为 $Q\otimes Q$ 下 $H$ 的期望，故独立联合极限成立。

仅有两个边际极限不能推出独立性。例如若直接令 $V_n=U_n$，二者具有相同边际分布，联合极限却是 $(U,U)$ 而非独立副本（非退化情形下二者不同）。此处的条件分布逼近固定 $Q$ 提供了证明独立联合极限所需的条件分布控制。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

对任何 $t>0$，

$$
|\Psi_t(h)-\Psi_t(g)|\le\|h-g\|_1,\qquad
|\Psi(h)-\Psi(g)|\le\|h-g\|_1.
$$

第一个不等式来自 $L^1$ 范数的反三角不等式，第二个来自符号线性部分及绝对值部分的逐点 Lipschitz 性。对每个固定 $h$，逐点方向导数存在，误差的绝对值受 $2|h|$ 控制，故由支配收敛 $\Psi_t(h)\to\Psi(h)$。紧集 $K$ 有有限 $\epsilon$-网；对任意 $h\in K$ 选其网点 $g$，则 $|\Psi_t(h)-\Psi(h)|\le2\epsilon+|\Psi_t(g)-\Psi(g)|$。取上确界并令 $t\to0$，再令 $\epsilon\downarrow0$ 得一致收敛。

对分布族一致紧的随机元素序列，给定误差阈值 $\eta>0$ 和概率容差 $\epsilon>0$，选取紧集 $K$ 对全部 $n$ 有 $\mathbb P(H_n\notin K)<\epsilon$。一致收敛表明充分大 $n$ 时在 $K$ 上误差至多 $\eta$，所以 $\mathbb P(|\Psi_{t_n}(H_n)-\Psi(H_n)|>\eta)<\epsilon$。由于 $\epsilon$ 任意，所求依概率收敛成立。

</div>
<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

当 $0\le x<1$ 时 $F(x)=G(x)=1/2$，其余区间同为零或一。因此 $U(x)=B(1/2)$ 在单位长度区间上恒定，其余处为零，记 $N=B(1/2)\sim\mathcal N(0,1/4)$，则 $Z=|N|$。

普通自助法的无条件极限为 $Z_{\rm ord}^*=|N+N'|-|N|$，$N'$ 为独立同分布副本。在事件 $N\in(1,2)$ 且 $N'\in(-1,-1/2)$，有 $0<N+N'<N$，故 $|N+N'|-|N|=N'<0$。中心正态分布在两个开区间的概率均为正，由独立性知交事件概率为正。而 $Z=|N|\ge0$ 几乎处处。因此极限分布确实不同。该结论亦可由两点分布的 Wasserstein 距离等于成功概率绝对差得到。

</div>
<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

$F=p,G=q$ 在 $[0,1)$ 上成立，在 $x<0$ 时同为零、在 $x\ge1$ 时同为一。后两个区间的采样波动为零，因为 $\sqrt{F(1-F)}=0$。因此

$$
J_0=\begin{cases}
\sqrt{p(1-p)},&p=q,\\
0,&p\ne q .
\end{cases}
$$

若 $p=q$，$J_0>0$ 且普通自助法不一致；原方向极限为 $|N|$，$N\sim\mathcal N(0,p(1-p))$。若 $p\ne q$，$J_0=0$，普通自助法一致，原极限为 $\operatorname{sgn}(p-q)N$，其分布为同一中心正态分布。可见在这个两点模型中，固定目标距离严格为正蕴含全部非退化波动区域上的方向导数是线性的。一般分布即使距离严格正，仍可能存在桥标准差积分为正的相等区域，必须用第94.3节的 $J_0$ 判据。

</div>
<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

设 $m\to\infty$、$m/n\to0$，并令 $t=m^{-1/2}$、$w=\sqrt{m/n}U_n$。由 $F_n-F=U_n/\sqrt n$、$F^*_{n,m}-F_n=V_{n,m}/\sqrt m$，

$$
Z_{n,m}^*=\Psi_t(w+V_{n,m})-\Psi_t(w).
$$

由 $\Psi_t$ 的 $1$-Lipschitz 性及 $\Psi_t(0)=0$，有

$$
|Z_{n,m}^*-\Psi_t(V_{n,m})|\le 2\|w\|_1 .
$$

$U_n$ 紧且 $\sqrt{m/n}\to0$，所以该上界依概率趋零。$V_{n,m}$ 也紧，紧集上的一致方向展开给出 $\Psi_t(V_{n,m})-\Psi(V_{n,m})\to0$ 依概率。合并得 $e_{n,m}:=Z_{n,m}^*-\Psi(V_{n,m})\to0$ 依概率。

对任意绝对值上界和 Lipschitz 常数均至多一的测试函数 $h$，$|\mathbb E_*h(Z_{n,m}^*)-\mathbb E_*h(\Psi(V_{n,m}))|\le\mathbb E_*\min(2,|e_{n,m}|)$。取无条件期望得右侧趋零，再由 Markov 不等式知右侧依概率趋零。由于该误差上界与测试函数的选择无关，条件有界 Lipschitz 距离趋零。又由第93章及 $\Psi$ 的 Lipschitz 性，$d_{\rm BL}(\mathcal L_*(\Psi(V_{n,m})),\mathcal L(\Psi(U)))\to0$，三角不等式证明条件一致性。

</div>
<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

$h_n=n^{-\alpha}\to0$ 要求 $\alpha>0$；$\sqrt n h_n=n^{1/2-\alpha}\to\infty$ 要求 $\alpha<1/2$。因此正文保证的范围是 $0<\alpha<1/2$。

当 $\alpha=1/2$，$h_n V_n=F_{n,n}^*-F_n$。故 $F_n-G+h_nV_n=F_{n,n}^*-G$，数值微分统计量为

$$
\sqrt n(\|F_{n,n}^*-G\|_1-\|F_n-G\|_1)
=\sqrt n(W_1(\mu_{n,n}^*,\nu)-W_1(\mu_n,\nu)),
$$

正是普通自助法。当 $J_0>0$，正文已证明它不一致。选择 $0<\alpha<1/2$ 可保证原经验中心误差相对于方向差分带宽消失且带宽本身趋零；带宽过小则不能消除原中心漂移，带宽不趋于零则不保证方向极限，故上述充分条件不涵盖任意带宽。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

取坐标 $(v_1,\ldots,v_{N-1},s)$，前 $N-1$ 行关于间隔坐标的导数是 $sI$，最后一行的这些导数全为 $-s$；关于总和的导数列为 $(v_1,\ldots,v_N)^T$。将前 $N-1$ 行加到最后一行，最后一行变成 $(0,\ldots,0,1)$，因此行列式绝对值为 $s^{N-1}$。联合密度为 $s^{N-1}e^{-s}$ 在归一化间隔单纯形与 $s>0$ 的乘积上。这可以分解为总和的 Gamma 密度 $s^{N-1}e^{-s}/(N-1)!$ 乘单纯形上的常数密度 $(N-1)!$，两者独立。

交换对称性与各间隔和为一给 $\mathbb EV_j=1/N$。固定 $V_1=x$ 时，剩余单纯形的体积为 $(1-x)^{N-2}/(N-2)!$，故边际密度是 $(N-1)(1-x)^{N-2}$ 于 $0<x<1$。积分得到

$$
\mathbb E V_j^2=(N-1)\int_0^1 x^2(1-x)^{N-2}dx=\frac2{N(N+1)}.
$$

于是 $\operatorname{Var}(V_j)= (N-1)/(N^2(N+1))$。此处 $N\ge2$，$N=1$ 时归一化间隔恒为一。

</div>

<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

由 $\mathbb E E_j^k=k!$，直接展开得 $\mathbb E(E_j-1)^2=1$ 和 $\mathbb E(E_j-1)^4=24-24+12-4+1=9$。独立中心化随机变量的乘积中，只要某个指标出现一次，期望就为零。故加权和的四阶矩为 $9\sum\alpha_j^4+6\sum_{i<j}\alpha_i^2\alpha_j^2$，不超过 $9(\sum\alpha_j^2)^2$。由折线各段所占的长度可得 $0\le\alpha_j\le1$ 及 $\sum\alpha_j=N(t-s)$；故平方系数和不超过系数和，除以 $N^2$ 得 $9(t-s)^2$。

二进网格第 $l$ 层有 $2^l$ 个增量，各自四阶矩至多 $9\cdot2^{-2l}$。用阈值 $A2^{-\gamma l}$，各相邻网格点增量超过阈值的概率之和至多 $9A^{-4}2^{-(1-4\gamma)l}$。当且仅当 $1-4\gamma>0$ 时这个几何上界的无穷和有限；于是选 $0<\gamma<1/4$ 可在统一的高概率事件上控制所有网格的相邻增量，再经连续性给 Hölder 连续模。这里不能由这个四阶界直接取 $\gamma=1/4$；并不是断言布朗运动没有更高的 Hölder 正则性。

</div>

<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

记 $M_N=\max_jE_j$，对 $0<\epsilon<1$ 有

$$
\mathbb P(M_N>(1+\epsilon)\log N)\le N^{-\epsilon}.
$$

另一侧的尾概率由独立性给出：

$$
\mathbb P(M_N\le(1-\epsilon)\log N)
=(1-N^{-1+\epsilon})^N
\le e^{-N^\epsilon}\to0.
$$

因此该比值依概率趋于一。由间隔折线的单调性以及分位参数差至多 $1/N$，经验分位阶梯函数与 $H_N$ 的一致范数误差至多 $2M_N/S_N$。其乘 $\sqrt n$ 后不超过 $2(\sqrt n/N)(M_N/\log N)\log N/(S_N/N)$，由大数定律和 $\log N/\sqrt N\to0$ 得依概率趋零。

</div>

<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

设 $d=b-a>0$，$Q(u)=a+du$，$f(Q)=1/d$，因此

$$
\sqrt nW_2(\mu_n,\mu)\Rightarrow d\left(\int_0^1 B(u)^2du\right)^{1/2}.
$$

由矩收敛得 $n\mathbb EW_2^2\to d^2\int_0^1u(1-u)\,du=d^2/6$。对一般 $p$，由桥的点态高斯分布和 Tonelli 得

$$
\lim_n n^{p/2}\mathbb EW_p^p
=d^p\,\mathbb E|Z_0|^p\int_0^1[u(1-u)]^{p/2}du
=d^p\frac{2^{p/2}\Gamma((p+1)/2)}{\sqrt\pi}
\frac{\Gamma(1+p/2)^2}{\Gamma(2+p)},
$$

其中 $Z_0\sim\mathcal N(0,1)$，正态绝对矩通过高斯密度的变量代换 $t=x^2/2$ 求得，最后一个积分是 Beta 积分。

</div>

<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

设非负 $V_n\Rightarrow V$，固定 $r>0$ 并选 $s>r$ 使 $\sup_n\mathbb EV_n^s=M<\infty$。由于截断函数 $v\mapsto v^s\wedge L$ 有界连续，先令 $n\to\infty$ 再令 $L\to\infty$ 得 $\mathbb EV^s\le M$。对每个 $K>0$，

$$
\mathbb E[V_n^r\mathbf1_{\{V_n>K\}}]\le MK^{r-s},
$$

极限变量也有相同控制。对截断函数 $v^r\wedge K^r$ 应用弱收敛，再令 $K\to\infty$，即得矩收敛。

本章 $V_n=\sqrt n\|Q_n-Q\|_\infty$ 在事件 $S_N<N/2$ 上满足 $V_n\le(b-a)\sqrt n$。该事件对 $s$ 阶矩的贡献不超过 $(b-a)^s n^{s/2}(e^{1/2}/2)^N$，其上界有限并且趋零。补事件上的 $s$ 阶矩由中心化指数鞅的足够高偶阶矩控制。由于 $\sqrt n W_p\le V_n$，可应用刚证明的一致可积论证于距离的任意阶矩。

</div>

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

记 $g_p(x)=p|x|^{p-2}x$（在零点设为零），$p>1$ 保证它在含零点的任意有界闭区间上连续。对有界 $x$ 和 $x+y$ 应用微积分基本定理，

$$
|x+y|^p-|x|^p-g_p(x)y
=y\int_0^1[g_p(x+ty)-g_p(x)]dt.
$$

绝对值不超过 $|y|\omega_g(|y|)$，仅要求一阶导数连续，并不要求二阶可导。令 $x=Q(u)-R(u)$、$y=Q_n(u)-Q(u)$，所有分位差由支撑的有界性一致控制，即可对 $u$ 积分。在 $\sqrt n$ 尺度，误差被 $\sqrt n\|Q_n-Q\|_\infty\omega_g(\|Q_n-Q\|_\infty)$ 控制，第一因子依概率有界、第二因子依概率趋零。整个推导中 $R$ 只要求有界可测，因此固定目标可以有原子。

</div>

<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

桥协方差核可写为两个中心示性函数的内积。故对任意 $A\in L^1$，由 Fubini 定理，方差为 $\int_0^1J(t)^2dt$，其中 $J(t)=\int_t^1A(u)du-\int_0^1uA(u)du$。若平方积分为零，则绝对连续函数 $J$ 恒为零，几乎处处导数 $J'=-A$，故 $A=0$；反之，零函数对应的积分为零。

对 $A=1$，有 $J(t)=1/2-t$，平方积分为 $1/12$。对 $A(u)=2u-1$，有 $J(t)=t(1-t)-1/6$，因此

$$
\int_0^1J(t)^2dt
=\frac1{30}-\frac1{36}=\frac1{180}.
$$

两个 $J$ 的乘积积分为零，因为第一个关于 $t=1/2$ 反对称而第二个关于该点对称。

</div>

<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

分位数函数分别为 $Q(u)=u$、$R(u)=d$，故 $C=\int_0^1(u-d)^2du=1/3-d+d^2$。$A(u)=2(u-d)=(2u-1)+(1-2d)$，由前题可知相应两个桥积分协方差为零，因此

$$
\sigma_\mu^2=\frac1{180}+\frac{(1-2d)^2}{12}.
$$

另一方面，由于目标为单点，经验成本是样本均值 $n^{-1}\sum_j(X_j-d)^2$。令 $V=X-1/2$，则 $\mathbb EV=0$、$\mathbb EV^2=1/12$、$\mathbb EV^3=0$、$\mathbb EV^4=1/80$。所以

$$
\operatorname{Var}((X-d)^2)
=\operatorname{Var}(V^2)+4(1/2-d)^2\operatorname{Var}(V)
=\frac1{180}+\frac{(1-2d)^2}{12}.
$$

标准中心极限定理得到相同的中心化高斯极限。该计算独立验证桥积分方差公式，且不需要目标具有密度。

</div>

<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

$Q(u)=u$、$R(u)=c+bu$。记 $e=1-b$，则 $C=\int_0^1(eu-c)^2du=e^2/3-ec+c^2$。$\mu$ 的密度为一，$\nu$ 的密度为 $1/b$，因此两项系数分别为

$$
A_\mu=e(2u-1)+(e-2c),\qquad A_\nu=bA_\mu.
$$

利用习题2的方差与协方差计算可得，

$$
\sigma_\mu^2=e^2/180+(e-2c)^2/12,\qquad
\sigma_\nu^2=b^2\sigma_\mu^2.
$$

在有效样本尺度下，中心化成本依分布趋于中心正态随机变量，方差为 $(1-\lambda+\lambda b^2)\sigma_\mu^2$。由于 $b>0$，第一因子严格正；第二因子的值为零当且仅当 $e=0$ 且 $c=0$，即 $b=1,c=0$，两总体相同。此时一阶成本极限为零，二阶尺度 $a_{n,m}^2$ 的成本极限为桥的平方范数。

</div>

<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

共同分位数函数为 $Q$，两个独立样本的经验分位数误差分别在 $\sqrt n,\sqrt m$ 尺度趋于 $B_1/f(Q),B_2/f(Q)$。乘有效尺度的差趋于 $(\sqrt{1-\lambda}B_1-\sqrt\lambda B_2)/f(Q)$。由独立性，分子仍是中心高斯过程且协方差为 $[(1-\lambda)+\lambda]K=K$，故与标准桥同分布。由分位数距离公式与范数的连续性即可得到极限。只要两样本量均趋无穷，即使比例不收敛，任意子序列中可取比例收敛的子序列，且相应极限同分布，故全序列收敛于同一桥范数极限。

三角不等式与 $a_{n,m}\le\sqrt n,\sqrt m$ 给

$$
a_{n,m}W_p(\mu_n,\nu_m)\le\sqrt n W_p(\mu_n,\mu)+\sqrt m W_p(\nu_m,\mu).
$$

右侧有各有限正阶矩的一致上界（对正阶矩使用 $(x+y)^r\le \max(1,2^{r-1})(x^r+y^r)$），因此弱收敛同时伴随各有限正阶矩收敛。若改用 $\sqrt n$，尺度比 $\sqrt n/a_{n,m}=\sqrt{1+n/m}\to\infty$。桥范数几乎必然严格正，因为连续桥若恒为零，则 $B(1/2)=0$，而该点正态方差 $1/4$，此事件概率为零。在密度正且连续的假设下分母处处正且有限，故桥范数为零恰等价于桥恒为零。对任意有限 $M$ 与任意 $\delta>0$，尺度比足够大时，采用新尺度的统计量不超过 $M$ 的事件包含于有效尺度统计量不超过 $\delta$ 的事件；应用 Portmanteau 定理再令 $\delta\downarrow0$ 即知采用新尺度的统计量依概率趋于正无穷。

</div>

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

给定原样本，利用原经验分位数函数作用于相互独立、独立于原样本且均匀分布于 $[0,1]$ 的变量 $V_i$，每个排序位置占有长度 $1/n$ 的分位参数区间，故所得随机变量为从经验测度独立有放回地抽取的样本。由于 $Q_n$ 非减，如果 $V_{(1)}\le\cdots\le V_{(m)}$，则重抽样后的排序值可写成 $Q_n(V_{(1)}),\ldots,Q_n(V_{(m)})$，即使存在重合值亦成立。因此对 $u>0$，$Q_{n,m}^*(u)=Q_n(V_{(\lceil mu\rceil)})=Q_n(S_m(u))$，在 $u=0$ 选取一致端点版本即可。

写 $Q_n=Q+n^{-1/2}H_n$，代入得

$$
Q_{n,m}^*-Q_n=Q\circ S_m-Q+n^{-1/2}(H_n\circ S_m-H_n).
$$

乘 $\sqrt m$ 即得所述分解。其中 $\sqrt m(Q\circ S_m-Q)=V_m$ 与原样本独立，因为 $Q$ 是确定的而 $S_m$ 只由独立均匀变量决定。该分解不需要对经验阶梯函数求导。

</div>

<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

在第95章的指数间隔同分布构造上，指数折线与一致 Taylor 余项给出一个在 $C[0,1]$ 中分布族紧的连续过程 $\widetilde H_n$，满足 $\|H_n-\widetilde H_n\|_\infty\to0$ 依概率。对任意 $\delta$，

$$
\omega(H_n,\delta)\le2\|H_n-\widetilde H_n\|_\infty+\omega(\widetilde H_n,\delta).
$$

固定 $\eta>0$，对任意 $\epsilon>0$ 可选紧子集 $K$ 使 $\limsup_n\mathbb P(\widetilde H_n\notin K)\le\epsilon$。由紧集上的一致连续模，取充分小的 $\delta$ 使 $\sup_{h\in K}\omega(h,\delta)<\eta/2$；第一项大于 $\eta/2$ 的概率趋零。故 $\lim_{\delta\downarrow0}\limsup_n\mathbb P(\omega(H_n,\delta)>\eta)=0$。

如果 $\|S_m-\mathrm{id}\|_\infty\le\delta$，则 $\|H_n\circ S_m-H_n\|_\infty\le\omega(H_n,\delta)$。由第95章知前一误差依概率趋于零，先令 $n,m\to\infty$，再令 $\delta\downarrow0$，即可得复合余项趋零依概率。至此并未要求 $m/n$ 有界。但自助分解中的余项还乘了 $\sqrt{m/n}$，故为了从这个未缩放余项的收敛推出缩放余项趋零，需要该比例的一致上界。

</div>

<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

记 $R_{n,m}=U_{n,m}^*-V_m$，上题证明它的一致范数趋零依概率，故 $L^p$ 范数亦有此性质。对任意绝对值上界及 Lipschitz 常数均不超过一的测试函数 $g$，由 $V_m$ 独立于原样本，

$$
|\mathbb E_*g(U_{n,m}^*)-\mathbb E g(V_m)|
\le \mathbb E_*\min(2,\|R_{n,m}\|_p).
$$

右侧不依赖 $g$，所以可控制相应的条件有界 Lipschitz 距离。由于 $\min(2,\|R_{n,m}\|_p)$ 有界且趋零依概率，其无条件期望趋零；由全期望公式，条件期望的无条件期望趋零，而条件期望是非负随机变量，再由 Markov 不等式知道它趋零依概率。因此条件分布与 $V_m$ 的无条件分布之间的有界 Lipschitz 距离依概率趋于零。第95章保证后者在 $L^p$ 中弱收敛至 $Z$，利用三角不等式完成条件桥极限的证明。该证明不要求余项对各原样本具有几乎必然的条件收敛。

</div>

<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

$H_n$ 与 $V_m$ 对每个 $(n,m)$ 均相互独立，二者在 $n,m\to\infty$ 时边际都弱收敛至 $Z$。边际分布族紧蕴含联合分布族紧，由独立性可将乘积测试函数的期望分解；在紧子集可用有限和乘积测试函数一致逼近连续测试函数，从而确定联合极限是独立的 $(Z,Z')$。再利用 $U_{n,m}^*-V_m\to0$ 依概率及 Slutsky 定理，获得 $(H_n,U_{n,m}^*)\Rightarrow(Z,Z')$。

当 $m/n\to\rho\in[0,\infty)$ 时，由精确分解 $\sqrt m(Q_{n,m}^*-Q)=\sqrt{m/n}H_n+U_{n,m}^*$ 可得该过程依分布趋于 $\sqrt\rho Z+Z'$。其协方差为

$$
\operatorname{Cov}((\sqrt\rho Z+Z')(s),(\sqrt\rho Z+Z')(t))
=(1+\rho)\frac{\min(s,t)-st}{f(Q(s))f(Q(t))},
$$

因为独立副本的交叉协方差为零。故该高斯过程与 $\sqrt{1+\rho}Z$ 同分布，但在与原过程联合比较时必须保留独立副本的结构。

</div>

<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

由分位数距离公式可得 $mW_2(\mu_{n,m}^*,\mu_n)^2=\|U_{n,m}^*\|_2^2$。在原样本量和重抽样量均趋无穷且比例有界时，均匀总体的 $f(Q)=1$，所以条件过程分布收敛至标准桥，且

$$
\mathbb E\|B\|_2^2=\int_0^1u(1-u)\,du=\frac16.
$$

由第95章的一致高阶矩界及第97章余项的直接上界，$\sup_{n,m}\mathbb E\|U_{n,m}^*\|_2^4\le C$（在 $m/n$ 有界的范围）。首先将该随机范数的平方截断于 $K$，由条件弱收敛知截断条件期望趋于桥的截断期望。尾项的无条件期望至多 $C/K$；因其条件尾期望非负，由 Markov 不等式，其大于任意固定 $\eta>0$ 的概率至多 $C/(K\eta)$。先令样本规模趋无穷再令 $K\to\infty$，极限桥范数平方的尾期望也趋零，最终得到

$$
\mathbb E_*[mW_2(\mu_{n,m}^*,\mu_n)^2]\to1/6
$$

上述结论为条件矩的依概率收敛。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

记 $D_n=Q_n-R$、$y=Q_{n,m}^*-Q_n$。由幂函数的积分型 Taylor 余项公式，

$$
|\,|D_n+y|^p-|D_n|^p-g_p(D)y|
\le |y|[\omega_g(|y|)+\omega_g(|D_n-D|)].
$$

对 $u$ 积分并乘 $\sqrt m$，得到所需余项界。第一因子 $\sqrt m\|y\|_\infty$ 依概率有界，第二因子中的两个连续模均依概率趋零，所以该余项依概率趋零。利用全期望公式及 Markov 不等式，截断余项的条件期望依概率趋零，从而条件极限不受余项影响。积分映射 $v\mapsto\int g_p(D)v$ 有界线性，故条件过程收敛推出成本统计量的条件极限 $\int g_p(D)Z$。第96章已证明其为中心高斯，方差为 $\sigma_\mu^2>0$ 当 $\mu\ne\nu$ 时。对距离本身用标量函数 $x^{1/p}$ 在 $C=w^p>0$ 附近的连续导数，乘数趋于 $1/(pw^{p-1})$。乘数误差与紧的中心化统计量相乘后依概率趋零，条件分布的极限仍然成立，得到方差 $\sigma_\mu^2/(p^2w^{2p-2})$。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

当 $\mu=\nu$，由分位数距离公式可得

$$
T_{n,m}^*=\|\sqrt{m/n}H_n+U_{n,m}^*\|_p-\sqrt{m/n}\|H_n\|_p.
$$

由联合桥极限，当 $n,m\to\infty$ 且 $m/n\to\rho\in(0,\infty)$ 时该统计量依分布收敛至 $Y_\rho=\|\sqrt\rho Z+Z'\|_p-\sqrt\rho\|Z\|_p$。记 $S=\sqrt\rho Z+Z',T=Z-\sqrt\rho Z'$，有限维联合高斯且两者交叉协方差为零，故两个过程独立，均与 $\sqrt{1+\rho}Z$ 同分布。由反三角不等式，

$$
\sqrt\rho\|Z\|_p
=\frac{\sqrt\rho}{1+\rho}\|\sqrt\rho S+T\|_p
\ge\frac{\sqrt\rho\|T\|_p-\rho\|S\|_p}{1+\rho}.
$$

因此 $\|T\|_p>(1+2\rho)\|S\|_p/\sqrt\rho$ 即可保证 $Y_\rho<0$。由可分性，任意小球半径下有某个开球的 $Z$ 概率为正；两个独立副本在该球内，其差位于以零点为中心的相应球内，而差的分布为 $\sqrt2Z$，故 $Z$ 在原点每个小开球中具有严格正概率。另一方面桥积分 $\int B$ 是非退化高斯，且其绝对值被固定常数乘 $\|Z\|_p$ 所控制，故 $\|Z\|_p$ 超过任意有限正常数的概率均为正。相互独立的 $S,T$ 因而以正概率同时满足前者的范数低于任意给定正阈值、后者的范数超过相应阈值。综上 $\mathbb P(Y_\rho<0)>0$。

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

取测试函数 $g(t)=\min(1,\max(0,-t))$。它是非负且 Lipschitz 常数不超过1的有界函数，对非负变量恒为零，因此 $\mathbb E g(\|Z\|_p)=0$。然而 $g(Y_\rho)>0$ 在 $Y_\rho<0$ 上成立，后者概率严格正，故 $\mathbb E g(Y_\rho)>0$。若条件自助法一致，则 $\mathbb E_* g(T_{n,m}^*)\to0$ 依概率；由于有界性，取整体期望应得 $\mathbb Eg(T_{n,m}^*)\to0$。但前题的无条件弱收敛给出 $\mathbb Eg(T_{n,m}^*)\to\mathbb E g(Y_\rho)>0$，矛盾。因此该条件分布不可能一致估计原桥范数分布，普通重抽样 $m=n$ 是其中 $\rho=1$ 的特例。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

第一种方法利用重抽样经验测度与原经验测度的 Wasserstein 距离。由一维分位数公式，$\sqrt m W_p(\mu_{n,m}^*,\mu_n)=\|U_{n,m}^*\|_p$，因范数连续且 $1$-Lipschitz，由第97章的条件桥极限可得 $\|Z\|_p$ 的正确条件极限。

第二种方法保留真实共同目标，利用

$$
\big|\|\sqrt{m/n}H_n+U_{n,m}^*\|_p
-\sqrt{m/n}\|H_n\|_p-\|U_{n,m}^*\|_p\big|
\le2\sqrt{m/n}\|H_n\|_p.
$$

因为 $H_n$ 在 $L^p$ 中紧，若 $m/n\to0$ 且 $m\to\infty$，右侧趋零依概率，而且只依赖原样本，可直接控制条件有界 Lipschitz 距离。于是中心化固定目标统计量也具有第一种方法的正确极限。在 $n,m\to\infty$ 且 $m/n$ 有界的范围内，若比例不趋零，则存在趋于严格正数的比例子列；前题证明沿该子列条件分布不一致，所以在此范围内，小样本比例趋零对于固定真实目标的中心化方法是必要的。

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

设共同分位数函数为 $Q$、密度为 $f$，且两个独立原样本的样本量 $n,\ell\to\infty$，$n/(n+\ell)\to\lambda\in[0,1]$；两份原经验分位误差分别为 $\sqrt n(Q_n-Q)$ 与 $\sqrt\ell(R_\ell-Q)$。重抽样中心化过程分别为 $\sqrt n(Q_n^*-Q_n)$、$\sqrt\ell(R_\ell^*-R_\ell)$。第97章给出每一组原过程与重抽样中心化过程的联合极限为相互独立的 $Z$ 的副本；两组原样本与附加抽样变量彼此独立，故四个极限过程相互独立。

在有效样本量尺度 $b_{n,\ell}$，重抽样中心化分位差是

$$
\sqrt{\ell/(n+\ell)}\,\sqrt n(Q_n^*-Q_n)
-\sqrt{n/(n+\ell)}\,\sqrt\ell(R_\ell^*-R_\ell).
$$

两边各有正确的条件桥极限，且给定原样本独立，所以乘积条件分布收敛，通过第97.5节的条件一阶矩控制将变化的确定性系数替换为其极限，再由线性映射导出极限 $\sqrt{1-\lambda}Z_1'-\sqrt\lambda Z_2'$。其协方差仍恰为单条 $Z$ 的协方差，故与 $Z$ 同分布。取 $L^p$ 范数得到正确的条件极限 $\|Z\|_p$。原分位差在相同尺度下依分布趋于 $\sqrt{1-\lambda}Z_1-\sqrt\lambda Z_2$，也是单桥且与重抽样误差独立。普通中心化距离相当于两过程之和的范数减原过程范数，因而其无条件极限是 $\|Z+Z'\|_p-\|Z\|_p$，由习题2取负值的概率严格为正，由习题3可知普通中心化方法不一致。

</div>

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

记 $r=Z^{-1}e^{-V}$、$h=\rho/r>0$。因为 $\int h\,d\gamma=1$，可写
$$
H=\int(h\log h-h+1)\,d\gamma.
$$
函数 $x\log x-x+1$ 在 $x>0$ 上非负且仅在 $1$ 为零，所以 $H\ge0$，等号要求 $h=1$ 几乎处处；密度连续与参考密度严格正使之处处相等。令 $F(x)=\int_a^x\rho$，由密度严格为正且光滑可知 $F$ 为 $C^2$ 严格递增双射。其逆 $Q$ 满足 $\rho(Q)Q'=1$，换元后
$$
H=\int_0^1[\log\rho(Q)+V(Q)+\log Z]du
=\int_0^1[-\log Q'+V(Q)]du+\log Z.
$$

</div>
<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

记 $v=R-Q$，取 $Q_t=Q+tv$。因为两端分位数函数的导数均有正下界，凸组合亦如此，故可在积分号下微分，得到
$$
\mathcal H_t'=\int(-v'/Q_t'+V'(Q_t)v),\qquad
\mathcal H_t''=\int((v')^2/(Q_t')^2+V''(Q_t)v^2)\ge\kappa\|v\|_2^2.
$$
于是 $h(t)=\mathcal H(Q_t)-\kappa\|v\|_2^2t^2/2$ 凸。由 $h(t)\le(1-t)h(0)+th(1)$ 得两端点的位移凸性不等式，由 $h(1)\ge h(0)+h'(0)$ 得一阶支撑不等式。若 $\kappa=0$、$Q\ne R$，则 $v(0)=v(1)=0$，$v'$ 不恒为零，由连续性可知在某个正长度区间上 $v'$ 非零，故 $\mathcal H_t''>0$，得到严格凸性。

</div>
<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

利用上题的一阶变分公式，在 $t=0$ 分部积分：
$$
-\int_0^1v'/Q'\,du=[-v/Q']_0^1-\int_0^1 v Q''/(Q')^2\,du .
$$
边界项因 $v(0)=v(1)=0$ 消失，因此一阶变分代表为 $G_Q=V'(Q)-Q''/(Q')^2$。由 $\rho(Q)=1/Q'$，对两边的对数微分得 $(\log\rho)'(Q)Q'=-Q''/Q'$，故 $G_Q=(\log\rho+V)'(Q)$。以变量 $x$ 换元，其平方范数为 $\int\rho|(\log\rho+V)'|^2=I$。一阶支撑不等式分别用于 $Q\to R$、$R\to Q$，将两式相加并整理，得到 $\langle G_Q-G_R,Q-R\rangle\ge\kappa\|Q-R\|_2^2$。

</div>
<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

令 $R=Q_\gamma$，则 $\mathcal H(R)=0,G_R=0$。将一阶支撑不等式应用于从 $Q$ 到 $R$ 的变分，可得
$$
H(\mu\mid\gamma)\le\langle G_Q,Q-R\rangle-\tfrac\kappa2\|Q-R\|_2^2
\le \sqrt I W_2-\tfrac\kappa2 W_2^2.
$$
此即 HWI 不等式。再将一阶支撑不等式应用于从 $R$ 到 $Q$ 的变分，由于参考测度的一阶变分代表为零，得 $H\ge\kappa W_2^2/2$；当 $\kappa>0$ 才能除以 $\kappa$ 得所需的运输-熵不等式。当 $\kappa>0$ 时对 HWI 右侧配方，$W_2\sqrt I-\kappa W_2^2/2=I/(2\kappa)-\kappa(W_2-\sqrt I/\kappa)^2/2\le I/(2\kappa)$，得到对数 Sobolev 式。$\kappa=0$ 时运输下界只剩 $H\ge0$，HWI 右端的负二次项消失，不能由这一证明得到有限系数；这不等于声称有限区间上不存在其他方法导出的不等式。

</div>
<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

仍设 $\kappa>0$；对严格正的 $h$，取 $\rho=h^2r$ 且 $\int h^2d\gamma=1$。则 $H=\int h^2\log h^2d\gamma$，$I=\int h^2|2h'/h|^2d\gamma=4\int|h'|^2d\gamma$，故 $H\le2\kappa^{-1}\int|h'|^2d\gamma$。若 $h$ 为一般实 $C^1$ 函数，设 $h_\epsilon=(h^2+\epsilon^2)^{1/2}/(1+\epsilon^2)^{1/2}$。所得函数严格正且平方积分归一化，$h_\epsilon^2\to h^2$ 一致，连续函数 $x\log x$ 在 $x=0$ 取零，因此熵收敛。另一方面 $|h_\epsilon'|^2=h^2|h'|^2/((1+\epsilon^2)(h^2+\epsilon^2))\le|h'|^2$，故其 Dirichlet 能量的上极限不超过原能量。让 $\epsilon\downarrow0$ 即得结论。

</div>

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

令 $J=\rho_x+V'\rho$，则 $\partial_t\rho=\partial_x J$、$J(a)=J(b)=0$，所以 $\tfrac d{dt}\int\rho=J(b)-J(a)=0$。积分到 $x$ 得 $\partial_t F_t(x)=J(x)$。由 $F_t(Q_t)=u$，$\rho_t(Q_t)>0$，对分布函数与分位数函数的互逆恒等式作时间微分可得 $\partial_t Q_t=-J(Q_t)/\rho_t(Q_t)=-(\log\rho_t+V)'(Q_t)$。第99章公式将该式表示为 $-G_{Q_t}=\partial_u^2Q_t/(\partial_uQ_t)^2-V'(Q_t)$。分布函数的端点值总为 $F_t(a)=0,F_t(b)=1$，故分位端点固定；通量零也使分位时间导数的右侧在端点等于零。

</div>
<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

固定具有严格正 $C^1$ 密度的参照概率测度 $\eta$，记其分位数函数为 $R$，则 $D=\|Q_t-R\|_2^2/2$、$D'=\langle Q_t-R,\partial_tQ_t\rangle=\langle G_{Q_t},R-Q_t\rangle$。由第99章一阶支撑不等式可得 $D'+\kappa D+H(\mu_t\mid\gamma)\le H(\eta\mid\gamma)$。乘以 $e^{\kappa t}$ 后左侧距离项成为 $(e^{\kappa t}D)'$，从零到 $t$ 积分得到
$$
e^{\kappa t}D(t)+\int_0^t e^{\kappa s}H(\mu_s\mid\gamma)ds
\le D(0)+H(\eta\mid\gamma)\int_0^t e^{\kappa s}ds.
$$
特别地，当 $\kappa=0$ 时 $D(t)+\int_0^t H(\mu_s\mid\gamma)ds\le D(0)+tH(\eta\mid\gamma)$；取平稳测度为参照即右端为 $D(0)$。这时既得到距离非增（也可直接从微分式），又得到熵的时间积分的有限上界；若解全时间存在，则该界亦控制无穷时间积分。

</div>
<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

对同一方程的两个解，记分位数函数之差 $z=Q-\widetilde Q$，则 $z'=-(G_Q-G_{\widetilde Q})$（此处导数为时间）。第99章带常数 $\kappa$ 的单调性不等式给出 $\tfrac12(d/dt)\|z\|_2^2\le-\kappa\|z\|_2^2$，积分因子得 $\|z_t\|_2\le e^{-\kappa t}\|z_0\|_2$。分位数距离等于 $W_2$，因此相同初值的两个解必相同。取 $\widetilde\mu=\gamma$ 得平方距离的衰减因子 $e^{-2\kappa t}$。EVI 取 $\gamma$ 时，若只利用 $H\ge0$，则 $D'+\kappa D\le0$，平方距离上界的因子为 $e^{-\kappa t}$；若 $\kappa>0$，此界较弱，使用第99章下界 $H\ge\kappa D$，则 $D'+2\kappa D\le0$，得到较强的衰减上界。

</div>
<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

对密度形式微分时，导数中的常数项 $1+\log Z$ 乘质量导数为零；写 $J=\rho(\log\rho+V)'$ 则
$$
H'=\int(\log\rho+V)\partial_xJ
=[(\log\rho+V)J]_a^b-\int(\log\rho+V)'J=-I.
$$
从分位数能量形式，因 $\partial_tQ$ 的端点为零，由能量变分公式可得 $H'=\langle G_Q,\partial_tQ\rangle=-\|G_Q\|_2^2=-I$。时间积分得 $H(t)+\int_0^t I(s)ds=H(0)$。当 $\kappa>0$，由对数 Sobolev 不等式可得 $H'\le-2\kappa H$，于是 $H(t)\le e^{-2\kappa t}H(0)$。若解全时间存在，$H(t)\to0$，且 $I\ge0$，故令 $t\to\infty$ 可得 $\int_0^\infty I(s)ds=H(0)$。

</div>
<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

平稳方程要求 $J'=(\rho'+V'\rho)'=0$，故 $J$ 恒为常数，由无通量边界条件知 $J=0$。严格正密度使 $\rho'/\rho=-V'$，积分得 $\rho=Ce^{-V}$，由质量归一化条件 $C=1/Z$。没有用到曲率下界为正。对 Lipschitz $A$，通过共同均匀随机变量确定的分位数耦合，
$$
|\mu_t(A)-\gamma(A)|\le\int_0^1 |A(Q_t)-A(Q_\gamma)|du
\le\operatorname{Lip}(A)\|Q_t-Q_\gamma\|_2.
$$
再利用两解的距离稳定性估计（参考概率为平稳解），得所需 $\operatorname{Lip}(A)e^{-\kappa t}W_2(\mu_0,\gamma)$ 界。当 $\kappa>0$ 时得到指数衰减；$\kappa=0$ 时没有指数结论。

</div>

## 第一百零一章

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

若 $\mu\ll\gamma$，记 $h=d\mu/d\gamma$。对 $h\log h-h+1\ge0$ 积分可得 $H\ge0$，且等号要求 $h=1$ 几乎处处。若 $\mu\not\ll\gamma$，熵定义为无穷。对任何有界 Borel 测试 $\phi$，令 $\gamma_\phi=e^\phi\gamma/\int e^\phi d\gamma$。若 $\mu\ll\gamma$，用新密度 $d\mu/d\gamma_\phi=h e^{-\phi}\int e^\phi d\gamma$ 代入定义，
$$
0\le H(\mu\mid\gamma_\phi)=H(\mu\mid\gamma)-\int\phi\,d\mu+\log\int e^\phi d\gamma .
$$
因增加的各项有限，该式在熵为无穷时也有意义。移项得到变分测试值不超过相对熵；若不绝对连续则上界自然成立。

</div>
<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

若绝对连续，取 $\phi_n=\max(-n,\min(n,\log h))$（$h=0$ 时 $-n$）。有 $e^{\phi_n}\le h+1$ 且趋于 $h$，故其积分趋于一。对 $h\ge1$，$h\phi_n$ 非负单调趋向 $h\log h$；对 $h<1$，绝对值由 $|h\log h|\le1/e$ 支配，因此 $\int\phi_n d\mu\to H(\mu\mid\gamma)$（允许无穷值）。若 $\mu\not\ll\gamma$，取 $\gamma(A)=0,\mu(A)>0$，$\phi_n=n1_A$ 使归一化积分等于一，测试值为 $n\mu(A)\to\infty$。最后对固定有界 Borel 函数，先用简单函数一致逼近，再由有限 Radon 测度 $\mu+\gamma$ 的内外正则性及 Urysohn 引理，以连续函数逼近各示性函数，线性组合后截断至原有值域界，得到在 $L^1(\mu+\gamma)$ 中收敛的一致有界连续逼近列。指数在共同值域 Lipschitz，故两个测试积分分别收敛，对数也收敛（指数积分严格正）。由此连续测试具有同一上确界。

</div>
<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

若 $\mu_n\Rightarrow\mu$，固定任意连续 $\phi$，变分测试值随 $\mu_n$ 收敛到对应于 $\mu$ 的变分值，且每项不超过 $H(\mu_n\mid\gamma)$。所以 $\liminf H(\mu_n\mid\gamma)$ 不小于每个连续测试函数的极限变分值，对 $\phi$ 取上确界即为所需。设长度 $\epsilon$ 的区间 $I_\epsilon$ 收缩到某点 $x_0$，密度 $\rho_\epsilon=\epsilon^{-1}1_{I_\epsilon}$。其相对熵为
$$
H=\log(1/\epsilon)+\frac1\epsilon\int_{I_\epsilon}V(x)dx+\log Z
=\log(1/\epsilon)+V(x_0)+\log Z+o(1)
$$
由 $V$ 连续。该概率弱收敛于点质量测度，熵趋无穷，与下半连续性及参考概率无原子一致。

</div>
<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

对二进区间分段平均算子 $P_n$，由积分三角不等式可得 $\|P_n f\|_1\le\|f\|_1$；对连续 $f$ 由一致连续性得 $P_n f\to f$ 一致，再用连续函数的 $L^1$ 稠密性推出 $P_n\rho\to\rho$ 于 $L^1$。质量与非负性保持。由 Jensen 不等式可得 $\int(P_n\rho)\log(P_n\rho)\le\int\rho\log\rho$，势能项关于密度的 L¹ 收敛连续，故熵上极限不超过原值；上一题下半连续给相反方向的下极限估计，故相对熵收敛。固定 $n$ 后将阶梯函数在两端外用相邻常值延伸，以非负平滑近似恒等核卷积；除有限跳点外逐点收敛，且值域有共同上界。加上趋于零的正常数、将总质量归一化为一，即严格正光滑密度，仍逐点和 $L^1$ 收敛。$s\log s$ 在固定有界值域连续有界，支配收敛保证势能与熵同时收敛。按每个 $n$ 选择参数使两种误差均小于 $1/n$，即得恢复列。

</div>
<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

对两个有限熵端点分别取恢复概率 $\mu_{i,n}$。$L^1$ 密度收敛推出弱收敛；由紧区间支撑知 $W_2$ 收敛，由分位数等距表示即 $\|Q_{i,n}-Q_i\|_2\to0$。线性插值保留该收敛，且 $\|Q_{0,n}-Q_{1,n}\|_2\to\|Q_0-Q_1\|_2$。将第99章光滑端点的强凸式应用于 $\mu_{i,n}$，右侧各项收敛，左侧由下半连续性其下极限至少为插值极限的熵，得到一般的位移凸性。若有端点熵为无穷，对严格中间参数右端为无穷，不等式自动成立；两端点参数直接按恒等式处理，不使用 $0\cdot\infty$。$\kappa>0$ 时对单个恢复列使用第99章 $W_2^2(\mu_n,\gamma)\le2H(\mu_n\mid\gamma)/\kappa$ 取极限得一般运输界。恢复序列只控制 $L^1$ 密度与熵，并未给出 $\nabla\log\rho_n$ 的能量收敛或有界性，不能凭此把 Fisher 信息相关式自动推广到同一类密度。

</div>

## 第一百零二章

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

分位数函数集合 $\mathcal K$ 在 $L^2(0,1)$ 紧致，亦即区间上概率测度的空间在 $W_2$ 中紧。最小化目标 $H(v)+\|v-x\|^2/(2\tau)$ 下半连续，且测试 $v=Q_\gamma$ 时有限，故有限下确界可由最小化序列的收敛子列及下半连续性达到。不要求初始测度具有有限熵，因为这个测试不使用 $H(x)$。由第101章带参数 $\kappa$ 的位移凸性及平方距离恒等式，目标的强凸系数为 $\kappa+1/\tau>0$。若有两个不同的有限熵极小点，则中点的目标值至多为最小值减去 $(\kappa+1/\tau)\|v-w\|^2/8$，与最小性矛盾，故唯一。

</div>
<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

对 $u=J_\tau x$、有限熵参照 $v$，取 $u_\lambda=u+\lambda(v-u)$ 作为极小化问题的比较点，得到 $0\le H(u_\lambda)-H(u)+(\|u_\lambda-x\|^2-\|u-x\|^2)/(2\tau)$。对 $0<\lambda\le1$ 由带参数 $\kappa$ 的位移凸性上界与平方展开，右边至多
$$
\lambda[H(v)-H(u)-\tfrac\kappa2(1-\lambda)\|v-u\|^2+\tfrac1\tau\langle u-x,v-u\rangle+\tfrac{\lambda}{2\tau}\|v-u\|^2].
$$
除以 $\lambda>0$，令其趋零并移项，得 $H(v)\ge H(u)+\langle x-u,v-u\rangle/\tau+\kappa\|v-u\|^2/2$。若 $H(v)$ 为无穷，不等式自动成立。最后 $2\langle x-u,v-u\rangle=\|u-v\|^2-\|x-v\|^2+\|u-x\|^2$，代入即为离散 EVI。

</div>
<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

写 $u=J_\tau x$、$w=J_\tau y$。上题的变分支撑不等式分别以 $w,u$ 为参照，相加消去熵差得到
$$
0\ge\tfrac1\tau[\langle x-u,w-u\rangle+\langle y-w,u-w\rangle]+\kappa\|u-w\|^2.
$$
整理为 $\langle x-y,u-w\rangle\ge(1+\kappa\tau)\|u-w\|^2$，由 Cauchy–Schwarz 及 $1+\kappa\tau>0$，得 $ \|u-w\|\le\|x-y\|/(1+\kappa\tau)$（$u=w$ 时亦显然）。由于参考概率测度的相对熵为零，且所有目标项非负，当 $x=Q_\gamma$ 时它自身唯一最小，$J_\tau Q_\gamma=Q_\gamma$。对 $\kappa>0$ 的迭代用收缩 $k$ 次即得 $\|x^k-Q_\gamma\|\le(1+\kappa\tau)^{-k}\|x^0-Q_\gamma\|$，借助分位数等距表示改写为 $W_2$。

</div>
<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

设 $\kappa>0$；在变分支撑不等式中取 $v=Q_\gamma$，用 $H(Q_\gamma)=0$，得 $H(u)\le\tau^{-1}\|x-u\|\|u-Q_\gamma\|-\kappa\|u-Q_\gamma\|^2/2\le\|x-u\|^2/(2\kappa\tau^2)$（将二次函数配方）。对 $H(x)$ 有限的输入，离散 EVI 取 $v=x$ 得 $H(x)-H(u)\ge(1/\tau+\kappa/2)\|u-x\|^2$。结合前式得到 $H(x)\ge[1+2\kappa\tau+\kappa^2\tau^2]H(u)$，迭代即给熵的衰减上界 $(1+\kappa\tau)^{-2k}$。后验距离界可由近端映射的收缩估计及三角不等式推出：$(1+\kappa\tau)\|u-Q_\gamma\|\le\|x-Q_\gamma\|\le\|x-u\|+\|u-Q_\gamma\|$，整理得 $\|u-Q_\gamma\|\le\|u-x\|/(\kappa\tau)$。

</div>
<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

设初始熵有限，且 $\tau>0$、$1+\kappa\tau>0$。以 $x^k$ 本身作为变分步的比较点，$H(x^{k+1})+\|x^{k+1}-x^k\|^2/(2\tau)\le H(x^k)$。逐项求和并利用 $H\ge0$，得 $\sum_{k=n}^{m-1}\|x^{k+1}-x^k\|^2\le2\tau H(x^n)\le2\tau H(x^0)$。线性分位插值每段速度为 $(x^{k+1}-x^k)/\tau$，平方时间积分为 $\|x^{k+1}-x^k\|^2/\tau$，累计不超过 $2H(x^0)$。任意 $s<t$ 利用积分速度及 Cauchy–Schwarz 得 $\|X_\tau(t)-X_\tau(s)\|\le\sqrt{2H(x^0)}|t-s|^{1/2}$。值域包含于紧集 $\mathcal K$，因此在有理时间（并含端点）上对任意趋零步长序列作对角收敛子列；有限时间网格及统一连续模保证该子列一致 Cauchy，由完备性得到一致极限。每个时间段分段常值插值与线性插值偏差至多单步长度 $\le\sqrt{2\tau H(x^0)}$，也趋零。该结论仅建立轨道的紧性，不能直接确定极限满足的偏微分方程。

</div>

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

设 $\tau_j>0$、$1+\kappa\tau_j>0$、$\tau_j\to0$ 且 $X_{\tau_j}\to X$ 一致于固定的有限时间区间。由 $\int_0^T\|X_{\tau_j}'\|^2dt\le2H(x^0)$，在 Hilbert 空间 $L^2((0,T);\mathcal H)$ 中选取弱收敛子列，记弱极限 $W$。每个 $t\in[0,T]$ 和 $h\in\mathcal H$ 对应的时间测试函数 $1_{(0,t)}h$ 属于此空间，故
$$
\langle X(t)-x^0,h\rangle=\lim_j\int_0^t\langle X_{\tau_j}',h\rangle dr=\int_0^t\langle W,h\rangle dr.
$$
由于等式对任意 $h$ 成立，故 $X(t)=x^0+\int_0^tW(r)dr$。$W$ Bochner 可积（有限时间上平方可积即足够），故 $X$ 绝对连续且 $X'=W$ 几乎处处。由范数平方的弱下半连续性可得 $\int_0^T\|X'\|^2\le\liminf_j\int_0^T\|X_{\tau_j}'\|^2\le2H(x^0)$。

</div>
<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

设 $s_j=\tau_j\lceil s/\tau_j\rceil$、$t_j=\tau_j\lfloor t/\tau_j\rfloor$。在相应网格区间对离散 EVI 求和，并舍去非负单步距离平方项，左端为端点平方距离差的一半、$\int_{s_j}^{t_j}\kappa\|U_{\tau_j}-v\|^2/2$、$\int_{s_j}^{t_j}H(U_{\tau_j})$ 之和。由 $U_{\tau_j}\to X$ 一致及有界值域，平方距离在时间上一致收敛，乘以任意固定实数 $\kappa$ 后仍一致收敛，故第二项取极限不要求符号条件。端点项也收敛。对任意 $r\in(s,t)$，当指标足够大时属于 $(s_j,t_j)$，由熵的下半连续性可得 $H(X(r))\le\liminf H(U_{\tau_j}(r))$。对非负函数 $1_{(s_j,t_j)}H(U_{\tau_j})$ 应用 Fatou 引理得到 $\int_s^tH(X)\le\liminf_j\int_{s_j}^{t_j}H(U_{\tau_j})$。右侧 $(t_j-s_j)H(v)\to(t-s)H(v)$，完成积分 EVI。

</div>
<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

固定具有有限熵的参照点 $v$ 后，积分 EVI 结合距离平方的绝对连续性及 Lebesgue 微分定理，得到几乎处处成立的不等式 $\langle X',X-v\rangle+\kappa\|X-v\|^2/2+H(X)\le H(v)$。由于 $\mathcal H\times\mathbb R$ 第二可数，子空间 $G$ 也第二可数，从每个与 $G$ 相交的基本开集中选取一个属于 $G$ 的点得到可数稠密子集 $(v_n,H(v_n))$。对这些可数测试除去相应异常零测集的并，连同 $X'$ 不存在的零测集；所得满测集中的每个 $t$ 都满足全部 $v_n$ 的不等式。任取有限熵 $v$，由图像稠密性取 $v_{n_j}\to v$ 且 $H(v_{n_j})\to H(v)$。固定该时刻的 $X,X'$，内积和平方距离连续，右端也收敛，故同一时刻对所有有限熵 $v$ 成立。仅取 $\mathcal K$ 的稠密点不能保证熵右端收敛。

</div>
<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

两条曲线 $X,Y$ 各有共同满测集，使各自的 EVI 可取另一条曲线在该时刻的值为参照。两个满测集的交集仍为满测集，分别令 $v=Y(t),X(t)$ 后相加，得到 $\langle X'-Y',X-Y\rangle+\kappa\|X-Y\|^2\le0$。令 $F=\|X-Y\|^2$，则 $F$ 绝对连续且 $F'+2\kappa F\le0$ 几乎处处，所以 $e^{2\kappa t}F(t)\le F(0)$，开平方即得距离估计。若初值相同则 $F=0$。任意趋零步长列均可由紧性选取一致收敛子列，极限必满足相同初值的 EVI。若离散族不向唯一极限一致收敛，可选一列步长使一致距离至少某个正数，但该序列仍包含一致收敛于同一极限的子列，矛盾。

</div>
<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

在 $\kappa>0$ 时，由第101章可得 $H(v)\ge\kappa\|v-Q_\gamma\|^2/2$，故 $Y(t)=Q_\gamma$ 是常值 EVI 轨道。将上题的距离估计应用于它与 $X$，有 $W_2(\mu_t,\gamma)\le e^{-\kappa t}W_2(\mu_0,\gamma)$。为估计相对熵的衰减，$t>0$ 时令 $k_\tau=\lceil t/\tau\rceil$，则 $U_\tau(t)=x^{k_\tau}$，$k_\tau\tau\to t$。由第102章可得 $H(U_\tau(t))\le(1+\kappa\tau)^{-2k_\tau}H(x^0)$。因为 $k_\tau\log(1+\kappa\tau)\to\kappa t$，再由 $U_\tau(t)\to X(t)$ 及下半连续性，得 $H(X(t))\le e^{-2\kappa t}H(x^0)$，$t=0$ 亦成立。

</div>

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

令 $\xi\in C^1(I)$ 且在两端为零。当 $\epsilon$ 的绝对值充分小时，$T_\epsilon'=1+\epsilon\xi'>0$，且 $T_\epsilon(a)=a,T_\epsilon(b)=b$，因此它是区间到自身的严格递增微分同胚，推前测度仍为区间上的概率测度。推前测度的密度满足 $\rho_\epsilon(T_\epsilon(z))=\rho(z)/(1+\epsilon\xi'(z))$，不要求原密度可微。代入相对熵定义并换元，
$$
H(\mu_\epsilon\mid\gamma)-H(\mu\mid\gamma)=\int[V(z+\epsilon\xi(z))-V(z)-\log(1+\epsilon\xi'(z))]d\mu(z).
$$
原相对熵有限，括号项在参数绝对值充分小的范围内有界，差商亦一致有界：势能差商的绝对值可用 $\|V'\|_\infty\|\xi\|_\infty$ 控制，对数差商则在 $|\epsilon|\|\xi'\|_\infty\le1/2$ 时的绝对值不超过 $2\|\xi'\|_\infty$。使用支配收敛定理得到导数 $\int(V'\xi-\xi')d\mu$。

</div>
<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

因 $T_\epsilon$ 严格递增，推前测度的分位数函数为 $T_\epsilon\circ u=u+\epsilon\xi(u)$，故距离惩罚项在参数零处的导数为 $\tau^{-1}\int_0^1(u-x)\xi(u)ds$。结合上一题的熵变分公式，因为双向变分可行且参数零处为极小值，导数为零。移项即 $\tau^{-1}\int(u-x)\xi(u)=\int(\xi'-V'\xi)d\mu$。当 $\xi=\psi'$，保持端点不动的 $\xi(a)=\xi(b)=0$ 正等价于 Neumann 测试 $\psi'(a)=\psi'(b)=0$，此时右边是 $\int L\psi\,d\mu$。该条件不要求密度导数具有边界迹。

</div>
<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

Taylor 余项在展开中心 $u=x^{k+1}$ 处满足 $|\psi(u)-\psi(x^k)-(u-x^k)\psi'(u)|\le\|\psi''\|_\infty|u-x^k|^2/2$。积分并利用上一题的一阶变分式可得 $\langle\psi,\mu^{k+1}-\mu^k\rangle=\tau\langle L\psi,\mu^{k+1}\rangle+r_k$。从一个网格点到另一个网格点的余项绝对值之和由第102章累积运动能量估计控制为 $\|\psi''\|_\infty\sum_k\|x^{k+1}-x^k\|^2/2\le\tau\|\psi''\|_\infty H(x^0)$。网格时间分别趋向 $s,t$，端点概率和分段常值概率均因分位数函数的一致收敛而在 $W_2$ 中相应收敛；紧区间概率空间上 $\mu\mapsto\int L\psi\,d\mu$ 连续且一致连续，故时间积分收敛于 $\int_s^t\langle L\psi,\mu_r\rangle dr$。两个端点测试积分也收敛，余项趋零，得到所需弱方程。

</div>
<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

对紧支撑光滑空间测试与光滑时间测试作分部积分，弱式给内部 $\partial_t\rho=\rho''+(V'\rho)'$；在所给光滑条件下分布等式即点态等式。令 $J=-\rho'-V'\rho$。对满足 Neumann 边界条件的测试函数 $\psi$，
$$
\int_I L\psi\,\rho=\int_I\psi\,(-J')+[\psi J]_a^b=\int_I\psi\,\partial_t\rho+[\psi J]_a^b.
$$
对弱积分方程取时间导数可知左边等于 $\int\psi\,\partial_t\rho$，于是 $[\psi J]_a^b=0$。令 $y=(z-a)/(b-a)$，测试 $p(y)=3y^2-2y^3$ 的端点导数为零，且两端值 $0,1$；测试 $1-p$ 则取 $1,0$。分别代入得到 $J(b)=J(a)=0$。若反过来已知内部方程与这两个边界条件，以上两次分部积分和时间积分得到弱积分方程，故在该光滑类中等价。

</div>
<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

令 $\psi_n(z)=\cos(n\pi z)$，$n=0,1,\ldots$，其导数两端为零且 $L\psi_n=\psi_n''=-(n\pi)^2\psi_n$。由弱方程得 $a_n(t)-a_n(s)=-(n\pi)^2\int_s^t a_n(r)dr$，因此 $a_n$ 绝对连续并几乎处处满足线性微分方程。使用积分因子得到 $a_n(t)=e^{-(n\pi)^2t}a_n(0)$，包括 $a_0(t)=1$。函数 $z\mapsto\cos(\pi z)$ 为 $[0,1]$ 到 $[-1,1]$ 的连续双射且逆连续。Chebyshev 多项式 $T_n$ 由 $T_0=1,T_1=y,T_{n+1}=2yT_n-T_{n-1}$ 递推，满足 $T_n(\cos\theta)=\cos(n\theta)$ 且次数为 $n$、首项系数非零，故所有余弦矩决定变量 $y=\cos(\pi z)$ 的一切多项式矩。Weierstrass 逼近定理说明这些矩确定 $[-1,1]$ 上全部连续测试积分，继而决定概率测度。通过上述同胚将测度拉回至 $[0,1]$，所以这些矩唯一确定 $\mu_t$。从而获得 $V=0$ 时独立于 EVI 的弱解唯一性证明。

</div>

## 第一百零五章

<div data-mb-solution="ch105-ex01-answer" data-mb-for="ch105-ex01">

$G_t(z)=(4\pi t)^{-1/2}e^{-z^2/(4t)}$ 的周期为 2 的平移求和 $p_t=\sum_kG_t(z+2k)$ 在紧的正时间区间及紧空间区间上，任意有限阶偏导数的尾项由多项式乘 $e^{-c k^2}$ 控制，因而可以逐项求导，所得函数光滑且满足热方程。每项正，$p_t$ 偶且以 2 为周期，在完整周期上积分，换元得到高斯核的全实轴积分为一。核 $K_t(x,y)=p_t(x-y)+p_t(x+y)$ 正且对称。$x$ 导数在零因 $p_t'$ 奇而相消；在一处 $p_t'(1+y)=p_t'(y-1)=-p_t'(1-y)$，亦为零。对核积分得 $\int_{-y}^{1-y}p_t+\int_y^{1+y}p_t$，第一段反射为 $\int_{y-1}^yp_t$，合为长度为 2 的周期区间，积分为一。由对称性可知另一变量方向的积分亦为一。并且 $K_t(x,y)\ge G_t(x-y)\ge (4\pi t)^{-1/2}e^{-1/(4t)}>0$。

</div>
<div data-mb-solution="ch105-ex02-answer" data-mb-for="ch105-ex02">

采用周期为 2 的 Fourier 系数定义，
$$
\widehat p_t(n)=\frac12\int_{-1}^1 p_t(z)e^{-in\pi z}dz
=\frac12\int_{\mathbb R}G_t(z)e^{-in\pi z}dz
=\tfrac12e^{-n^2\pi^2t},
$$
中间等式由各周期内的变量换元得到，因为指数因子对平移 $2k$ 不变。所得系数绝对可和且 Fourier 基完备，故其级数等于 $p_t$。将 $p_t(x-y)+p_t(x+y)$ 的余弦项用 $\cos(A-B)+\cos(A+B)=2\cos A\cos B$ 合并，得 $K_t=1+2\sum_{n\ge1}e^{-n^2\pi^2t}\cos(n\pi x)\cos(n\pi y)$。用 $e_0=1,e_n=\sqrt2\cos(n\pi x)$ 写成 $\sum_{n\ge0}e^{-n^2\pi^2t}e_n(x)e_n(y)$，正交性 $\int e_ne_m=\delta_{nm}$。将两核级数相乘并逐项积分（绝对一致收敛），仅保留 $n=m$，系数乘成 $e^{-n^2\pi^2(t+s)}$，即 $K_{t+s}$。

</div>
<div data-mb-solution="ch105-ex03-answer" data-mb-for="ch105-ex03">

将 $\psi$ 作偶延拓及周期为 2 的延拓，得到一致连续的 $\psi_e$。由镜像核的表示得 $P_t\psi(y)=\int_{-1}^1p_t(y-z)\psi_e(z)dz$，按周期逐段换元可得 $\int_\mathbb R G_t(w)\psi_e(y-w)dw$。利用一致连续性，给定 $\epsilon>0$ 取 $\delta>0$ 使小于 $\delta$ 的平移差一致小于 $\epsilon$。将积分分为两部分得到 $\|P_t\psi-\psi\|_\infty\le\epsilon+2\|\psi\|_\infty\int_{|w|\ge\delta}G_t(w)dw$，尾项以 $w=\sqrt t\,v$ 换元趋零，故一致收敛。对于任意初始概率测度，由 Fubini 定理得 $\int\psi\,d\mu_t=\int P_t\psi\,d\mu_0\to \int\psi\,d\mu_0$，即弱收敛。紧区间上的概率测度的弱收敛等价于 $W_2$ 收敛；正时间核关于时间一致连续，也可推出概率曲线在正时间的 $W_2$ 连续性。

</div>
<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

在正时间 $\rho_t$ 光滑，满足热方程和 Neumann 边界；对 $\psi\in C^2$ 且 $\psi'$ 两端零，通过两次分部积分得 $\partial_t\langle\psi,\mu_t\rangle=\langle\psi'',\mu_t\rangle$。对时间积分得正时间的积分恒等式，由上题的弱初值收敛、$\psi''$ 有界，可令积分下端点趋于零得到弱积分方程。若另一概率曲线也满足弱式，取 $\psi_n=\cos(n\pi x)$，得其矩 $a_n(t)$ 满足 $a_n'(t)=-n^2\pi^2a_n(t)$ 几乎处处并有相同初值（由可测有界的矩函数及积分方程得到绝对连续性），故每时刻 $a_n(t)=a_n(0)e^{-n^2\pi^2t}$。这些矩唯一确定概率测度：$y=\cos(\pi x)$ 是从 $[0,1]$ 到 $[-1,1]$ 的同胚，而 $\cos(n\pi x)=T_n(y)$，Chebyshev 多项式按次数构成多项式基。Weierstrass 逼近定理说明这些矩确定所有连续函数积分，从而确定测度。因此反射热核构造的曲线为唯一概率弱解，第104章有限熵 JKO 极限有相同弱式及初值，故两者相同。

</div>
<div data-mb-solution="ch105-ex05-answer" data-mb-for="ch105-ex05">

固定 $\mu_0=\delta_0$，则 $\rho_t(x)=K_t(x,0)=2p_t(x)$。镜像表示为 $\rho_t(x)=2\sum_{k\in\mathbb Z}(4\pi t)^{-1/2}e^{-(x+2k)^2/(4t)}$。余弦级数为
$$
\rho_t(x)=1+2\sum_{n=1}^\infty e^{-n^2\pi^2t}\cos(n\pi x).
$$
对 $n\ge1$，余弦正交性 $\int_0^1\cos^2(n\pi x)dx=1/2$，故 $\int\rho_t(x)\cos(n\pi x)dx=e^{-n^2\pi^2t}$；零阶矩为一。这与 $a_n(0)=\cos0=1$ 一致。

</div>

## 第一百零六章

<div data-mb-solution="ch106-ex01-answer" data-mb-for="ch106-ex01">

在任一正时间紧区间上密度严格正、有正下界，且相关导数有界，故可在积分号下求导。由热方程和 Neumann 条件，
$$
H'=\int(1+\log\rho)\rho_{xx}=[(1+\log\rho)\rho_x]_0^1-\int\rho_x^2/\rho=-I.
$$
故 $0<s<t$ 时有 $H(t)+\int_s^tI=H(s)$。若初值具有有限熵，利用核 $K_t(x,\cdot)$ 的积分归一化性质和凸函数 $v\log v$ 应用 Jensen 不等式，得到 $H(t)\le H(0)$，因为对 $x$ 积分后核在另一变量方向的积分也为一。另一方面弱初值收敛与熵的下半连续性给出 $H(0)\le\liminf_{t\downarrow0}H(t)$。于是 $H(t)\to H(0)$，令 $s\downarrow0$，因 $I\ge0$ 由单调收敛定理将耗散恒等式延至零时刻。若初值熵无穷，不能得到有限的从零时刻起的熵耗散上界。

</div>
<div data-mb-solution="ch106-ex02-answer" data-mb-for="ch106-ex02">

设 $v=\log\rho$，由热方程 $v_t=v_{xx}+v_x^2$，且在边界处有 $v_x=0$。对 $\int\rho v_x^2$ 求导得到 $\int\rho_{xx}v_x^2+2\int\rho v_x(v_{xxx}+2v_xv_{xx})$。对第一项分部积分，边界项 $\rho_xv_x^2=0$，得到 $-2\int\rho v_x^2v_{xx}$。合并余项得到 $2\int\rho v_xv_{xxx}+2\int\rho v_x^2v_{xx}$。再将 $v_{xxx}$ 分部积分，边界项 $\rho v_xv_{xx}=0$，且 $\rho_x=\rho v_x$，得到 $-2\int\rho(v_{xx})^2-2\int\rho v_x^2v_{xx}$，与相应项相消，所以 $I'=-2\int\rho(v_{xx})^2\le0$。于是 $H''=-I'\ge0$。如果 $I'=0$，由密度的严格正性及连续性可知 $v_{xx}=0$，由端点 $v_x=0$ 得 $v$ 为常数，由质量归一化得到 $\rho=1$。

</div>
<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

令 $a_n=\int\cos(n\pi x)d\mu_0$，在正时间密度表示为 $1+2\sum_{n\ge1}a_ne^{-n^2\pi^2t}\cos(n\pi x)$。由余弦基的正交性，$D(t)=2\sum_{n\ge1}a_n^2e^{-2n^2\pi^2t}$，故对 $t\ge s>0$，逐项比较得 $D(t)\le e^{-2\pi^2(t-s)}D(s)$；若初始密度平方可积，由 Parseval 恒等式可取 $s=0$。初始密度 $1+\epsilon\cos(\pi x)$（$0<|\epsilon|<1$）只有 $a_1=\epsilon/2$ 非零，$D(t)=(\epsilon^2/2)e^{-2\pi^2t}$。此例达到等号且 $D(0)>0$，更大的统一指数必在 $t>s$ 与该恒等式矛盾。故该衰减指数为锐指数。

</div>
<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

非均匀初值必有某个正整数阶的非零余弦矩，否则余弦矩对概率测度的唯一确定性说明它应为均匀测度。令 $n_0$ 为最小的非零余弦矩编号。由精确谱式，$e^{2n_0^2\pi^2t}D(t)=2a_{n_0}^2+2\sum_{n>n_0}a_n^2e^{-2(n^2-n_0^2)\pi^2t}$；对 $t\ge t_0>0$，尾部由可求和的指数列控制，由支配收敛知该和趋零。$w_t=\rho_t-1$ 一致趋零且积分零，由 Taylor 展开 $(1+w_t)\log(1+w_t)=w_t+w_t^2/2+O(|w_t|^3)$，故 $H(t)=D(t)/2+O(\|w_t\|_\infty D(t))$，从而 $H(t)\sim a_{n_0}^2e^{-2n_0^2\pi^2t}$。另外 $\log v\le v-1$ 给 $H(t)\le\int\rho_t(\rho_t-1)=D(t)$，结合谱界仅可推出 $H(t)\le D(s)e^{-2\pi^2(t-s)}$ 而不是 $H(s)$ 为系数的界，因为只知道 $H(s)\le D(s)$，不能用较小的 $H(s)$ 替换右侧。

</div>
<div data-mb-solution="ch106-ex05-answer" data-mb-for="ch106-ex05">

共同部分的密度为 $\min(\rho,1)$，从两个概率测度各扣除此共同部分，所得每个剩余测度的质量为 $m=\frac12\int|\rho-1|$。先对共同部分作恒等耦合，若剩余部分满足 $m>0$，将两个剩余部分分别归一化后作乘积耦合，再乘以 $m$；若 $m=0$ 则两个测度已相同。由区间直径为一知后一部分的平方运输成本不超过 $m$，所以 $W_2^2\le m\le\frac12\sqrt{\int(\rho-1)^2}=\sqrt D/2$（Cauchy–Schwarz）。对 $\rho_0=1+\epsilon\cos(\pi x)$、$|\epsilon|<1$，$D(t)=\epsilon^2e^{-2\pi^2t}/2$，代入得
$$
W_2(\mu_t,dx)^2\le\frac{|\epsilon|}{2\sqrt2}e^{-\pi^2t},\qquad
W_2(\mu_t,dx)\le 2^{-3/4}|\epsilon|^{1/2}e^{-\pi^2t/2}.
$$
该估计为上界，并不主张其达到等号。

</div>

## 第一百零七章

<div data-mb-solution="ch107-ex01-answer" data-mb-for="ch107-ex01">

令 $g=f-\gamma(f)$，$\int g r\,dx=0$。定义 $w'(x)=r(x)^{-1}\int_0^x g(t)r(t)dt$，再积分并选取常数使 $w(0)=0$。因 $r>0$ 且足够光滑，该定义有意义；$(rw')'=gr$，所以 $Lw=r^{-1}(rw')'=g$。在左端点积分为零，在右端点由零均值条件知积分亦为零，故两端 $w'=0$。反之，若方程 $Lw=g$ 具有相应 Neumann 边界，积分 $\int g\,d\gamma=\int(rw')'dx=[rw']_0^1=0$，故零均值是必要相容条件。

</div>
<div data-mb-solution="ch107-ex02-answer" data-mb-for="ch107-ex02">

展开
$$
\int(Lw)^2d\gamma
=\int(w'')^2r\,dx+\int (V')^2(w')^2r\,dx
-\int V'(w'^2)'r\,dx.
$$
第三项分部积分产生的边界项为 $-[V'r(w')^2]_0^1$，由于两端 $w'=0$ 消失，剩余 $\int (V''r+V'r')w'^2dx$。利用 $r'=-V'r$，该项等于 $\int(V''-(V')^2)w'^2d\gamma$。与平方展开式第二项中的 $(V')^2$ 项相消，得到 $\int(Lw)^2d\gamma=\int(w'')^2d\gamma+\int V''(w')^2d\gamma$。若缺少边界条件，不能忽略上述边界项。

</div>
<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

设 $V''$ 在闭区间严格正。由 $g=Lw$、Neumann 边界条件下的分部积分公式和 $g'=f'$，
$$
\operatorname{Var}_\gamma(f)=\int g^2d\gamma=-\int f'w'd\gamma
\le\left(\int(f')^2/V''d\gamma\right)^{1/2}
\left(\int V''(w')^2d\gamma\right)^{1/2}.
$$
由上一题知第二个平方根不超过 $\operatorname{Var}_\gamma(f)^{1/2}$。方差非零时，两边同除以方差的平方根再平方，得到 Brascamp–Lieb 界，方差为零时直接成立。若 $V''\ge\kappa>0$，则右边 $\le\kappa^{-1}\int(f')^2d\gamma$。对于非恒定光滑 $f$，若第一界取等号，则上述 Bochner 恒等式导出的估计必须达到等号，因而 $\int(w'')^2d\gamma=0$。$w''$ 连续、$r>0$，故 $w''=0$，$w'$ 常数且端点零，故 $w'=0$、$g=Lw=0$，矛盾。故光滑非恒定函数不能达到此等号。

</div>
<div data-mb-solution="ch107-ex04-answer" data-mb-for="ch107-ex04">

令 $\bar f=\int_0^1f dx$。加权方差是在所有常数 $c$ 中所取的最小平方误差，因此
$$
\operatorname{Var}_\gamma(f)\le\int(f-\bar f)^2r\,dx
\le r_{\max}\int(f-\bar f)^2dx
\le(r_{\max}/\pi^2)\int(f')^2dx
\le\frac{r_{\max}}{\pi^2r_{\min}}\int(f')^2d\gamma.
$$
无权 Neumann Poincaré 常数可由余弦 Parseval 恒等式与导数的正弦 Bessel 估计得到（第107.4节）；若 $V$ 常，则 $r=1$，取 $f=\cos\pi x$ 的无权均值为零，方差 $1/2$、梯度能量 $\pi^2/2$，故常数 $1/\pi^2$ 为锐常数。一般 $r_{\max}/r_{\min}=e^{\max V-\min V}$，得到谱隙下界 $\pi^2e^{-\operatorname{osc}V}$。

</div>
<div data-mb-solution="ch107-ex05-answer" data-mb-for="ch107-ex05">

设 $D(t)=\int(h_t-1)^2d\gamma$。对于光滑热流 $\partial_t h=Lh$，两端导数为零且质量为一，对时间求导并作分部积分得到 $D'=2\int(h-1)Lh\,d\gamma=-2\int(h')^2d\gamma\le-2\lambda_0D$，其中 $\lambda_0$ 是本章任一谱隙下界（方差恰 $D$）。乘以积分因子得 $D(t)\le e^{-2\lambda_0(t-s)}D(s)$。若 $V=x^2/2$，有 $V''=1$，曲率下界 $\kappa=1$；又 $\operatorname{osc}(V)=1/2$，第二个下界 $\pi^2e^{-1/2}>1$（例如 $\pi>3,e^{1/2}<2$），故第二个下界较大，可取 $\lambda_0=\pi^2e^{-1/2}$。

</div>

## 第一百零八章

<div data-mb-solution="ch108-ex01-answer" data-mb-for="ch108-ex01">

$r$ 具有严格正下界和有限上界，故 $a(u,v)=\int(uv+u'v')d\gamma$ 给出与通常 $H^1$ 等价的 Hilbert 内积。对 $f\in L^2(\gamma)$，$v\mapsto\langle f,v\rangle_\gamma$ 有界，由 Riesz 表示定理存在唯一 $Kf$ 使 $a(Kf,v)=\langle f,v\rangle_\gamma$。取 $v=Kf$ 得 $\|Kf\|_\mathcal V\le\|f\|_\gamma$。以 $Kf,Kg$ 互为测试函数，得 $\langle f,Kg\rangle_\gamma=\langle Kf,g\rangle_\gamma$，故算子自伴；$\langle f,Kf\rangle_\gamma=a(Kf,Kf)\ge0$，若 $Kf=0$，则 $f$ 与稠密子空间 $H^1$ 正交，故 $f=0$。紧性来自单位球的像在 $H^1$ 有界；一维绝对连续代表满足 $\|u\|_\infty\le\|u\|_2+\|u'\|_2$、$|u(x)-u(y)|\le\|u'\|_2|x-y|^{1/2}$，由 Arzelà–Ascoli 定理，在 $C([0,1])$中相对紧，因而在 $L^2(\gamma)$ 相对紧。

</div>
<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

$K$ 为正、单射的紧自伴算子，故存在正交归一特征基 $\phi_j$ 在 $L^2(\gamma)$ 完备，$\mu_j>0$ 且 $\mu_j\le1$。令 $\lambda_j=\mu_j^{-1}-1$，由特征值方程 $K\phi_j=\mu_j\phi_j$ 得到 $\int\phi_j'v' d\gamma=\lambda_j\int\phi_jv d\gamma$。对区间内部紧支撑的测试函数，分布方程 $(r\phi_j')'=-\lambda_jr\phi_j$ 的右边连续（$\phi_j\in H^1\subset C$），故 $r\phi_j'\in C^1$，由密度严格正可得 $\phi_j\in C^2$。对一般测试函数分部积分，边界项 $[r\phi_j'v]_0^1=0$，两端的测试函数值可独立指定，故 $\phi_j'(0)=\phi_j'(1)=0$。因此 $L\phi_j=-\lambda_j\phi_j$。若 $u\in\mathcal V$ 与所有 $\phi_j$ 在能量内积下正交，则 $0=a(u,\phi_j)=(1+\lambda_j)\langle u,\phi_j\rangle_\gamma$，由于全部 $L^2$ Fourier 系数为零， $u=0$，因此特征函数有限线性组合构成的子空间在 $\mathcal V$ 稠密。由 $H^1$ 连续嵌入 $C$、光滑函数一致稠密于 $C$，该子空间亦在 $C$ 中一致稠密。

</div>
<div data-mb-solution="ch108-ex03-answer" data-mb-for="ch108-ex03">

利用系数为 $\tau>0$ 的加权能量内积构造线性预解算子 $J_\tau f=u$，使 $\int uv\,d\gamma+\tau\int u'v'd\gamma=\int fv\,d\gamma$。若 $f\ge0$，取 $v=u_-\in H^1$，左端为 $-\int u_-^2d\gamma-\tau\int(u_-')^2d\gamma$，右端非负，故 $u_-=0$。取 $v=1$ 则 $\int u\,d\gamma=\int f\,d\gamma$。以特征函数作测试得到 $J_\tau$ 乘子 $(1+\tau\lambda_j)^{-1}$，故对 $t>0$，$(J_{t/N})^N f$ 的谱乘子趋于 $e^{-\lambda_jt}$ 且不超过一。Parseval 恒等式及支配收敛定理说明离散近似在 $L^2(\gamma)$ 中收敛至 $P_t f$。非负锥关于范数闭，故 $P_t$ 保非负；由常数函数的零特征值知质量守恒；$t=0$ 时恒等算子显然也有这些性质。因此对于 $L^2$ 中的非负质量归一化初值 $h_0$，$P_th_0$ 同样为非负质量一的相对密度。

</div>
<div data-mb-solution="ch108-ex04-answer" data-mb-for="ch108-ex04">

质量一使 $h_0$ 的常数特征系数为一，故
$$
\|P_th_0-1\|_\gamma^2=\sum_{j\ge1}e^{-2\lambda_jt}|\langle h_0,\phi_j\rangle_\gamma|^2
\le e^{-2\lambda_1t}\|h_0-1\|_\gamma^2 .
$$
零特征值只对应常数，因为 $\lambda=0$ 的弱特征方程取 $v=\phi$ 就得导数平方积分零。每个与正特征值对应的特征函数均为零均值，由上一章 Poincaré 不等式得 $\lambda_j\ge\lambda_0^{\rm lb}>0$。最小正特征值存在（预解算子 $K$ 紧，其每个非零特征值重数有限、正特征值 $\mu_j$ 趋零，故 $\lambda_j=\mu_j^{-1}-1$ 趋于无穷）。取初始相对密度 $h_0=1+\epsilon\phi_1$，$\phi_1$ 连续有界且零均值，故充分小非零 $\epsilon$ 保证正且质量一，误差平方正好 $\epsilon^2 e^{-2\lambda_1t}$，故该统一衰减指数为锐指数。

</div>
<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

对 $C^2$ 测试 $\psi$ 且 $\psi'$ 两端零，由分部积分得到 $\langle L\psi,\phi_j\rangle_\gamma=-\lambda_j\langle\psi,\phi_j\rangle_\gamma$。对 $h_v=P_vh_0$ 的有限谱部分和，可以对各项指数求导并积分，得 $\langle h_t,\psi\rangle_\gamma-\langle h_s,\psi\rangle_\gamma=\int_s^t\langle h_v,L\psi\rangle_\gamma dv$ 相应的有限和恒等式。截断误差在非负时间上的 $L^2(\gamma)$ 范数由初值相应的谱尾范数控制，故一致趋零，故可取极限得到完整弱积分方程。对任一满足同一弱方程的概率曲线，以 $\phi_j$ 作测试函数，得各矩 $c_j(t)=\int\phi_jd\mu_t$ 满足 $c_j(t)-c_j(s)=-\lambda_j\int_s^t c_j(v)dv$，由有界可测矩函数满足积分方程，知其在有限时间区间绝对连续且几乎处处满足线性微分方程，故唯一确定为 $c_j(t)=e^{-\lambda_jt}c_j(0)$。特征函数有限线性组合构成的子空间在连续函数中一致稠密，若两个概率测度所有这些矩相同则其所有连续测试函数的积分相同，从而测度相同。平方可积非负初值的熵有限，因为 $z\log z\le z^2$ 对 $z\ge1$ 且负部有界，故第103、104章的 JKO 极限存在并满足同一弱式，由唯一性等于谱半群曲线。

</div>

## 第一百零九章

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

写 $f=\sum_j c_j\phi_j$，由 $\sum_j|c_j|^2<\infty$，对任意 $t>0,k\ge0$，由于函数 $(1+\lambda)^{2k+1}e^{-2t\lambda}$ 在非负轴有界，
$$
\sum_j(1+\lambda_j)^{2k+1}|c_j|^2e^{-2\lambda_jt}<\infty .
$$
因此按谱乘子定义的 $u_k=L^kP_tf$ 属于能量空间 $H^1$，且有限谱部分和在此范数收敛。有限谱部分和满足 $\int u_k'v'd\gamma=-\int u_{k+1}v\,d\gamma$，取极限后等式仍成立。故 $(ru_k')'=ru_{k+1}$ 在分布意义成立，右端连续，因此 $ru_k'$ 连续可微，故 $u_k\in C^2$；对于一般 $H^1$ 测试函数，分部积分得到 $[ru_k'v]_0^1=0$，所以两端导数为零。因 $u_k''=u_{k+1}+V'u_k'$，且每个 $u_k$ 都先有 $C^2$ 正则性，光滑 $V'$ 允许对全部函数逐次提升正则性，得到任意阶空间正则性。谱乘子逐项时间求导在紧正时间区间内由类似加权估计一致控制，得到 $\partial_t^jP_tf=u_j$；空间光滑性和相应连续性也随微分方程提升。因此可以在任意正时间作经典微分及分部积分。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

令 $h_t=P_th$、$q=\log h_t$，则 $L(e^q)=e^q(Lq+(q')^2)$，故 $q_t=Lq+(q')^2$。质量保持且 $h_t'=0$ 在两端，由分部积分，
$$
\frac d{dt}\operatorname{Ent}_\gamma(h_t)
=\int(1+\log h_t)Lh_t\,d\gamma=-\int\frac{(h_t')^2}{h_t}d\gamma=-\mathcal I_\gamma(h_t).
$$
再微分 $\mathcal I=\int h_t(q')^2d\gamma$，
$$
\mathcal I'=-2\int h_t(q')^2q''d\gamma+2\int h_tq'(Lq)'d\gamma+4\int h_t(q')^2q''d\gamma .
$$
第一项使用 $h_tL$ 的分部积分，其边界因 $h_t'=0$ 消失。另有 $(Lq)'=Lq'-V''q'$；对 $Lq'$ 分部积分，边界项 $[rh_tq'q'']_0^1=0$，所以
$$
\int h_tq'Lq'\,d\gamma=-\int h_t(q')^2q''d\gamma-\int h_t(q'')^2d\gamma.
$$
代入并抵消含 $(q')^2q''$ 的项，得到 $\mathcal I'=-2\int h_t[(q'')^2+V''(q')^2]d\gamma$。

</div>

<div data-mb-solution="ch109-ex03-answer" data-mb-for="ch109-ex03">

在 $V''\ge\kappa>0$ 且 $h\in H^1$ 具有严格正下界时，曲率下界给 $\mathcal I'(t)\le-2\kappa\mathcal I(t)$，故 $\mathcal I(P_th)\le e^{-2\kappa t}\mathcal I(h)$，先在正时间成立，再由初值在 $H^1$ 的连续性及共同正下界传递至零。由谱隙下界，$P_th$ 在 $L^2$ 收敛于常数 $M$，保持非负性及上下界使熵也趋零。在时间上积分 $\operatorname{Ent}'=-\mathcal I$，
$$
\operatorname{Ent}_\gamma(h)=\int_0^\infty\mathcal I_\gamma(P_th)dt
\le\frac{\mathcal I_\gamma(h)}{2\kappa}.
$$
对 $f\in H^1$，取 $h_\epsilon=f^2+\epsilon$，此函数严格正、有界且属于 $H^1$，故
$$
\operatorname{Ent}_\gamma(f^2+\epsilon)\le
\frac1{2\kappa}\int\frac{4 f^2(f')^2}{f^2+\epsilon}d\gamma
\le\frac2\kappa\int(f')^2d\gamma .
$$
因一维嵌入 $H^1\subset C(I)$，$f$ 有界，$\epsilon\to0$ 时熵收敛（$0\log0=0$），得到完整的不等式；零函数情形直接成立。

</div>

<div data-mb-solution="ch109-ex04-answer" data-mb-for="ch109-ex04">

在 $V''\ge\kappa>0$ 时，对具有共同严格正下界和有限上界的 $H^1$ 相对概率密度，熵–Fisher 界作用于每个 $h_t$ 给 $\mathcal I_\gamma(h_t)\ge2\kappa\operatorname{Ent}_\gamma(h_t)$，所以熵耗散产生 $\operatorname{Ent}'\le-2\kappa\operatorname{Ent}$，积分得
$$
\operatorname{Ent}_\gamma(P_th)\le e^{-2\kappa t}\operatorname{Ent}_\gamma(h).
$$
Fisher 恒等式同样给 $\mathcal I'(t)\le-2\kappa\mathcal I(t)$，因此 $\mathcal I_\gamma(P_th)\le e^{-2\kappa t}\mathcal I_\gamma(h)$。

若初值仅非负、质量一且平方可积，用光滑函数在 $L^2$ 中逼近后取正部（仍属 $H^1$），加趋于零的正数再按质量归一化，得到正且有上下界的 $H^1$ 初值 $h_n\to h$ 于 $L^2$。半群为 $L^2$ 收缩，故 $P_th_n\to P_th$。任意一列非负 $L^2$ 收敛函数有统一 $L^2$ 范数界，而 $|u\log u|/u^2\to0$ 在无穷端，故截去大值部分可将所有熵的尾积分一致控制为任意小；零值附近有 $0\log0=0$ 的连续性，截断后的有界连续函数积分依测度收敛，故熵连续。取 $n\to\infty$ 得一般平方可积初值的熵衰减，未假定此类 $h$ 有初始 Fisher 信息。

</div>

<div data-mb-solution="ch109-ex05-answer" data-mb-for="ch109-ex05">

$V(x)=\kappa(x-1/2)^2/2$ 意味 $V''=\kappa$ 恒定，因此
$$
\mathcal I'(t)=-2\int h_t(q'')^2d\gamma-2\kappa\mathcal I(t),
\qquad
(e^{2\kappa t}\mathcal I(t))'=-2e^{2\kappa t}\int h_t(q'')^2d\gamma\le0.
$$
于是 $\mathcal I(P_th)\le e^{-2\kappa t}\mathcal I(h)$。若只知 $V''\ge-K$，则
$$
\mathcal I'(t)\le 2K\int h_t(q')^2d\gamma=2K\mathcal I(t),
$$
所以 $\mathcal I(P_th)\le e^{2Kt}\mathcal I(h)$。该有限时间增长上界不在无穷时间可积，不能直接通过熵耗散积分证明全局对数 Sobolev 界。

</div>

## 第一百一十章

<div data-mb-solution="ch110-ex01-answer" data-mb-for="ch110-ex01">

由正性可得 $|P_tf|\le P_t|f|$。对有限 $1\le p<\infty$，凸函数 $|u|^p$ 为可数仿射支撑线的逐点上确界，而正性和保持常数函数把每条仿射下界 $|f|^p\ge af+b$ 传递成 $P_t|f|^p\ge aP_tf+b$，在相应可数满测集交集上取支撑线上确界，故 $|P_tf|^p\le P_t|f|^p$。积分与质量守恒给 $L^p$ 收缩，再由有界函数稠密性延拓。

对具有 $0<c\le f\le C<\infty$ 的初值，$u_t=P_tf$ 有共同正上下界。记 $p=p(t)$、$Z=\int u_t^p d\gamma$。求导后用 Neumann 分部积分，
$$
Z'=p'\int u_t^p\log u_t d\gamma-p(p-1)\int u_t^{p-2}(u_t')^2d\gamma .
$$
再计算 $(p^{-1}\log Z)'=Z'/(pZ)-p'\log Z/p^2$，将前一式第一项与最后一项合并为 $p'\operatorname{Ent}_\gamma(u_t^p)/(p^2Z)$。因此
$$
\frac d{dt}\log\|u_t\|_{p(t)}
=\frac{p'}{p^2Z}\operatorname{Ent}_\gamma(u_t^p)-\frac{p-1}Z\int u_t^{p-2}(u_t')^2d\gamma .
$$

</div>

<div data-mb-solution="ch110-ex02-answer" data-mb-for="ch110-ex02">

将对数 Sobolev 作用于 $u_t^{p/2}$ 给 $\operatorname{Ent}(u_t^p)\le p^2/(2\kappa)\int u_t^{p-2}(u_t')^2 d\gamma$。应用前题导数公式，选 $p'=2\kappa(p-1)$，则导数非正。因此 $q(t)=1+(p_0-1)e^{2\kappa t}$ 时 $\|P_tf\|_{q(t)}\le\|f\|_{p_0}$。取 $p_0=3,q=9$，方程 $8=2e^{2\kappa t}$ 得 $t=(\log4)/(2\kappa)$，等号时间或更长时间均充分（概率范数随指数非递减）。

一般初值先取非负有界函数加 $\epsilon>0$，保持常数函数给加量的传播，加量趋零后界仍成立；带符号输入用 $|P_tf|\le P_t|f|$。最后取有界截断逼近 $L^3$ 初值，超收缩不等式用于差值给输出在 $L^9$ 中 Cauchy，而原 $L^3$ 收缩确定相同的输出极限，故不等式延拓。

</div>

<div data-mb-solution="ch110-ex03-answer" data-mb-for="ch110-ex03">

给定 $\kappa>0$，假设 $\|P_tf\|_{1+e^{2\kappa t}}\le\|f\|_2$。若 $f$ 光滑、正且 Neumann，由 Neumann 分部积分，$Lf$ 的谱系数为 $-\lambda_j\langle f,\phi_j\rangle_\gamma$，故 $f$ 属于谱定义域且 $\partial_tP_tf|_{0}=Lf$ 于 $L^2$，有共同正上下界，使范数右导数可用前式在 $0$ 处计算。因 $p(0)=2,p'(0)=2\kappa$，右导数非正给
$$
0\ge\frac{\kappa\operatorname{Ent}_\gamma(f^2)}{2\int f^2d\gamma}
-\frac{\int (f')^2d\gamma}{\int f^2d\gamma},
$$
从而 $\operatorname{Ent}_\gamma(f^2)\le(2/\kappa)\int(f')^2d\gamma$。任意实 $H^1$ 的 $f$ 由光滑 Neumann 的有限谱部分和 $f_j$ 逼近，先以 $\sqrt{f_j^2+\epsilon^2}$ 应用正初值结论，导数平方不超过 $(f_j')^2$；让 $\epsilon\to0$，再让 $j\to\infty$，利用一维 $H^1$ 嵌入一致范数及熵连续性，得到全部 $H^1$ 的结论。

</div>

<div data-mb-solution="ch110-ex04-answer" data-mb-for="ch110-ex04">

中心化 $Y=F-\gamma(F)$，令 $M(s)=\int e^{sY}d\gamma,H=\log M$，故 $H(0)=H'(0)=0$。Lipschitz 界 $|F'|\le K$ 几乎处处，将 LSI 用于 $e^{sY/2}$，得到
$$
M(s)(sH'(s)-H(s))=\operatorname{Ent}_\gamma(e^{sY})\le s^2K^2M(s)/(2\kappa).
$$
故对 $s>0$，$(H(s)/s)'\le K^2/(2\kappa)$，从零积分并利用 $H(s)/s\to0$，得到 $H(s)\le s^2K^2/(2\kappa)$。对 $-Y$ 重复，得到负参数同界。指数 Markov 不等式给
$$
\gamma(Y\ge b)\le\exp(-sb+s^2K^2/(2\kappa)).
$$
若 $K>0$ 且 $b>0$，取 $s=\kappa b/K^2$ 得 $\exp(-\kappa b^2/(2K^2))$；对 $-Y$ 同样估计并相加，得双侧界 $2e^{-\kappa b^2/(2K^2)}$。若 $K=0$，变量恒定，中心化后正阈值尾概率为零。中心化正是将积分常数 $H'(0)$ 消去。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

令 $G\in H^1$、$\gamma(G)=0$、$f=1+\epsilon G$，并要求 $|\epsilon|$ 充分小，则 $\int f^2=1+\epsilon^2\int G^2$。因为 $G$ 有界，可以一致展开
$$
(1+\epsilon G)^2\log((1+\epsilon G)^2)
=2\epsilon G+3\epsilon^2G^2+O_G(|\epsilon|^3).
$$
积分后首项为零，而 $\gamma(f^2)\log\gamma(f^2)=\epsilon^2\int G^2+O_G(\epsilon^4)$。故 $\operatorname{Ent}_\gamma(f^2)=2\epsilon^2\int G^2+O_G(|\epsilon|^3)$。对数 Sobolev 右端为 $2\epsilon^2\int(G')^2/\kappa$，除以 $2\epsilon^2$ 再取极限得 $\operatorname{Var}_\gamma(G)\le\kappa^{-1}\int(G')^2d\gamma$。去掉常数即可覆盖一般 $G$。

此外对 Lipschitz $F$，$H(s)=\log\int e^{s(F-\gamma(F))}d\gamma$ 在零处展开为 $\operatorname{Var}_\gamma(F)s^2/2+O(s^3)$。Herbst 界 $H(s)\le K^2s^2/(2\kappa)$ 迫使 $\operatorname{Var}_\gamma(F)\le K^2/\kappa$，与能量 Poincaré 在 $|F'|\le K$ 时的结果一致。

</div>

## 第一百一十一章

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

写 $M=\int g\,d\mu$。若 $M>0$，直接展开
$$
\int D_a(g)d\mu=\int g\log g\,d\mu-M\log a-M+a
=\operatorname{Ent}_\mu(g)+D_a(M).
$$
因为 $D_a(M)=a[(M/a)\log(M/a)-M/a+1]\ge0$ 且在 $a=M$ 时恰零，故下确界等于熵。若 $M=0$，由 $g\ge0$ 得 $g=0$ 几乎处处，$\operatorname{Ent}_\mu(g)=0$ 且 $\int D_a(g)d\mu=a$，令 $a\downarrow0$ 得同样结论。非负性在 $g=0$ 时仍成立，故其比较不需要 $\log0$ 的非法运算。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

对 $\nu=w\mu$、$0<m\le w\le M_1<\infty$，由前题非负性，
$$
\operatorname{Ent}_\nu(f^2)\le M_1\operatorname{Ent}_\mu(f^2)
\le M_1 C\int|\nabla f|^2d\mu\le\frac{M_1}{m}C\int|\nabla f|^2d\nu .
$$
若 $w=e^{-W}/\int e^{-W}d\mu$，可取比值 $M_1/m=e^{\operatorname{osc}W}$。

若 $V''\ge-K$、$K\ge0$，对任意 $\kappa>0$ 令 $\widetilde V=V+(K+\kappa)(x-1/2)^2/2$，则 $\widetilde V''\ge\kappa$，其概率有常数 $2/\kappa$。原概率相对它的扰动势 $W=V-\widetilde V$ 的振荡为 $(K+\kappa)/8$，因此比较常数为 $C(\kappa)=2e^{(K+\kappa)/8}/\kappa$。其对数导数 $1/8-1/\kappa$ 在 $\kappa=8$ 由负变正，故最小估计为 $e^{1+K/8}/4$，并非断言原势最优常数。

</div>

<div data-mb-solution="ch111-ex03-answer" data-mb-for="ch111-ex03">

令 $G(y)=\int g(x,y)d\mu(x)$。由 Fubini 定理展开两项，
$$
\int\operatorname{Ent}_\mu(g(\cdot,y))d\nu(y)+\operatorname{Ent}_\nu(G)
=\int g\log g\,d(\mu\otimes\nu)-(\int g)\log(\int g),
$$
即乘积熵，因 $\int G\log G$ 两次相消。

假设两因子的概率测度关于 Lebesgue 测度具有有界密度，且 $f$ 为乘积欧氏域上的 Lipschitz 函数。对 $g=f^2$，设 $u_\epsilon=(G+\epsilon^2)^{1/2}$。用 Hilbert 范数的反三角不等式知 $u_\epsilon$ Lipschitz；由 Lipschitz 差商的支配与 Fubini，几乎处处
$$
\nabla_yu_\epsilon=
\frac{\int f\nabla_y f\,d\mu}{\sqrt{G+\epsilon^2}},
\quad |\nabla_yu_\epsilon|^2\le\frac{G\int|\nabla_y f|^2d\mu}{G+\epsilon^2}
\le\int|\nabla_y f|^2d\mu .
$$
故对 $\nu$ 应用 LSI 得 $\operatorname{Ent}_\nu(G+\epsilon^2)\le C_\nu\int|\nabla_yf|^2d(\mu\otimes\nu)$；令 $\epsilon\downarrow0$，有限有界区间内熵连续，得 $\operatorname{Ent}_\nu(G)$ 的同一估计。熵分解的第一项逐截面应用 $\mu$ 的 LSI，最后两项相加得到区分坐标的乘积不等式。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

对 $d$ 个因子归纳使用第3题，得
$$
\operatorname{Ent}_{\mu}(f^2)\le\sum_iC_i\int|\partial_i f|^2d\mu
\le C_{\max}\int|\nabla f|^2d\mu,\qquad C_{\max}=\max_iC_i .
$$
若各因子的正有限常数具有统一上界，即可选取维数无关的对数 Sobolev 常数。设 $Y=F-\mu(F)$，$F$ 对欧氏距离 Lipschitz 常数 $K$，则 $|\nabla F|\le K$ 几乎处处。令 $M(s)=\mu(e^{sY})$、$H=\log M$。对 $e^{sY/2}$ 用 LSI：
$$
sH'-H=\operatorname{Ent}_\mu(e^{sY})/M
\le C_{\max}K^2s^2/4.
$$
对 $s>0$ 积分 $(H/s)'\le C_{\max}K^2/4$，初值极限 $H'(0)=0$，故 $H(s)\le C_{\max}K^2s^2/4$。对 $b>0$、$K>0$，在指数 Markov 不等式中取 $s=2b/(C_{\max}K^2)$，得单尾 $\le e^{-b^2/(C_{\max}K^2)}$；改用 $-Y$ 并相加，双尾至多 $2e^{-b^2/(C_{\max}K^2)}$。$K=0$ 时中心化变量恒零，直接处理。

</div>

<div data-mb-solution="ch111-ex05-answer" data-mb-for="ch111-ex05">

参考独立乘积测度具有 LSI 常数 $C_{\max}$。若 $\pi=e^{-W}\mu/\mu(e^{-W})$，归一化因子抵消密度上下界之比，故 $\pi$ 的 LSI 常数不超过 $C_{\max}e^{\operatorname{osc}W}$。对 $K$-Lipschitz 欧氏观测重复第4题的指数参数计算，得到
$$
\pi(|F-\pi(F)|\ge b)\le
2\exp\!\left(-\frac{b^2}{C_{\max}e^{\operatorname{osc}W}K^2}\right)
$$
（$K>0$、$b>0$）。必须使用 $\pi$ 下的均值作中心化；$K=0$ 时正阈值的尾概率为零。若 $C_{\max}$ 与 $\operatorname{osc}W$ 均独立于 $d$，该估计才维数无关；若振荡随 $d$ 线性增长，损失因子呈指数增长，不能宣称相同的维数无关集中。

</div>

## 第一百一十二章

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

对 Lipschitz 常数 $L_\varphi$，选 $y=x$ 给 $Q_t\varphi\le\varphi(x)$；对全部 $y$ 由 $\varphi(y)\ge\varphi(x)-L_\varphi|x-y|$，并对距离的二次式配方，得 $Q_t\varphi\ge\varphi(x)-tL_\varphi^2/2$。故零时间一致收敛。

展开 $Q_tQ_s\varphi(x)$ 为对 $z,y\in K$ 的联合最小化 $\varphi(y)+|z-y|^2/(2s)+|x-z|^2/(2t)$。固定 $x,y$，关于 $z$ 的二次函数极小点为 $z=(sx+ty)/(s+t)\in K$（凸性），最小值 $|x-y|^2/(2(t+s))$，故再对 $y$ 最小化得到 $Q_{s+t}\varphi(x)$。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

在 $t\ge\delta>0$，每个候选函数 $G_y(x,t)=\varphi(y)+|x-y|^2/(2t)$ 的空间 Lipschitz 常数 $\le\operatorname{diam}(K)/\delta$，时间导数绝对值 $\le\operatorname{diam}(K)^2/(2\delta^2)$。因此全体候选的最小值 $Q_t\varphi$ 具有相同 Lipschitz 控制，Rademacher 定理给 $(x,t)$ 内部几乎处处可微。在任一可微点选极小点 $y_*$，$G_{y_*}-Q\varphi\ge0$ 且该点取零，故在该点两者微分相同，得到
$$
\nabla Q_t\varphi=(x-y_*)/t,\qquad \partial_t Q_t\varphi=-|x-y_*|^2/(2t^2).
$$
因此 $\partial_tQ_t\varphi=-|\nabla Q_t\varphi|^2/2$ 几乎处处成立；此法不需要唯一极小点。概率密度绝对连续，且立方体边界为零测集，所以可在下一题积分中使用该等式。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

记 $a=\kappa t,u_t=Q_t\varphi,Z=\int e^{au_t}d\mu$。在紧正时间区间，时间与空间 Lipschitz 界及正归一化积分的下界保证 $Z,H$ 绝对连续，并可在几乎每个时刻对积分求导。计算
$$
Z'=\int e^{au_t}(a'u_t+a\partial_tu_t)d\mu,\qquad
H'=\frac{a'}{a^2Z}\operatorname{Ent}_\mu(e^{au_t})
+\frac1Z\int e^{au_t}\partial_tu_t\,d\mu .
$$
将 LSI 应用于 $e^{au_t/2}$，得 $\operatorname{Ent}_\mu(e^{au_t})\le (a^2/(2\kappa))\int e^{au_t}|\nabla u_t|^2d\mu$。Hamilton–Jacobi 恒等式给第二项为 $-\int e^{au_t}|\nabla u_t|^2d\mu/(2Z)$，而 $a'=\kappa$，两项合并至多零。由于 $H$ 在紧正时间区间绝对连续，故全正时间非递增。零时间 $u_t\to\varphi$ 一致有界，$Z=1+\kappa t\int u_td\mu+O(t^2)$，故 $H(t)\to\int\varphi d\mu$。取 $t=1$ 得指数积分界。若 $\varphi$ 仅连续，用 Lipschitz 势一致逼近，因 $\|Q_1\varphi-Q_1\psi\|_\infty\le\|\varphi-\psi\|_\infty$ 及指数积分的有界连续性，同样成立。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

相对熵有限时，熵变分给 $\int\kappa Q_1\varphi\,d\nu-\log\int e^{\kappa Q_1\varphi}d\mu\le\operatorname{Ent}(\nu|\mu)$。由上一题的指数积分界可得对全部连续 $\varphi$，
$$
\int Q_1\varphi\,d\nu-\int\varphi d\mu\le\kappa^{-1}\operatorname{Ent}(\nu|\mu).
$$
取源点 $y$、目标点 $x$ 的成本 $c(x,y)=|x-y|^2/2$。Kantorovich 对偶为 $\sup\{\int u\,d\nu+\int v\,d\mu:u(x)+v(y)\le c(x,y)\}$，固定 $v=-\varphi$ 后，最大连续可行 $u$ 为 $Q_1\varphi$。于是该对偶最优值即左边对 $\varphi$ 的上确界；由于成本前因子 $1/2$，其值为 $W_2^2/2$。从而 $W_2(\mu,\nu)^2\le(2/\kappa)\operatorname{Ent}(\nu|\mu)$。右侧熵无穷时不等式自动成立。若给定的 LSI 常数记为 $C$（即 $C\int|\nabla f|^2$），若 $0<C<\infty$，取 $\kappa=2/C$，可得运输熵不等式的常数 $C$。

</div>

<div data-mb-solution="ch112-ex05-answer" data-mb-for="ch112-ex05">

设各一维概率 $\mu_i\propto e^{-V_i}dx_i$、$V_i''\ge\kappa>0$。由第109章各有 LSI 常数 $2/\kappa$，张量化给乘积测度 $\mu$ 同一常数。第4题即得 $W_2(\mu,\nu)^2\le 2\operatorname{Ent}(\nu|\mu)/\kappa$，没有维数依赖。

若 $\pi=e^{-W}\mu/\int e^{-W}d\mu$，并且 $\operatorname{osc}W<\infty$，有界扰动给 $\pi$ 的 LSI 常数 $C_\pi=(2/\kappa)e^{\operatorname{osc}W}$，因此
$$
W_2(\pi,\nu)^2\le C_\pi\operatorname{Ent}(\nu|\pi).
$$
运输距离中的参考测度与相对熵中的参考测度均应取扰动后的 $\pi$。只要统一曲率下界 $\kappa$ 有维数无关正下界、扰动振荡有维数无关上界，后者常数才保持维数无关；不满足这些条件时该估计不能保证维数无关性。

</div>

## 第一百一十三章

<div data-mb-solution="ch113-ex01-answer" data-mb-for="ch113-ex01">

对任一概率耦合 $\pi$，Cauchy–Schwarz 给 $\int d(x,y)d\pi\le(\int d(x,y)^2d\pi)^{1/2}$，对平方成本取下确界得到 $W_1\le W_2$（可取平方成本的近似最优或紧空间最优耦合）。故 $W_2^2\le2CH$ 推出 $W_1^2\le2CH$。对于连续 $h$，熵变分给 $H(\nu|\mu)\ge\nu h-\log\mu e^h$，故 $\nu h-H(\nu|\mu)\le\log\mu e^h$ 对所有 $\nu$。选 $Z=\mu e^h>0$，令 $d\nu_h=e^h d\mu/Z$，则 $H(\nu_h|\mu)=\int(h-\log Z)d\nu_h=\nu_h h-\log Z$，从而该上界在 $\nu_h$ 达到。这证明熵的对偶变分公式，不需要假设 $\mu$ 具有 Lebesgue 密度。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

设 $T_1(C)$ 成立，对 1-Lipschitz 的 $g$ 与 $\lambda\ge0$，熵的对偶变分公式及 Lipschitz 对偶给
$$
\log\mu e^{\lambda(g-\mu g)}
=\sup_\nu(\lambda(\nu g-\mu g)-H)
\le\sup_\nu(\lambda W_1-W_1^2/(2C))
\le C\lambda^2/2.
$$
负 $\lambda$ 用 $-g$ 处理。反之假设这一 Laplace 界，对每个 $\lambda>0$，熵变分给 $\lambda(\nu g-\mu g)\le H+C\lambda^2/2$；取 1-Lipschitz 函数的上确界得到 $\lambda W_1\le H+C\lambda^2/2$。若 $W_1>0$、$H<\infty$，选 $\lambda=W_1/C$ 得 $W_1^2\le2CH$。其余情形自动满足。若实际 Lipschitz 常数为 $L>0$，则标准化后 $\log\mu e^{\lambda(g-\mu g)}\le CL^2\lambda^2/2$。由 Markov 对 $\lambda>0$ 有 $\mu\{g-\mu g\ge r\}\le e^{-\lambda r+CL^2\lambda^2/2}$，取 $\lambda=r/(CL^2)$（$r=0$ 时使用平凡界），得 $e^{-r^2/(2CL^2)}$，对 $-g$ 同理，将两侧尾概率上界相加得到双侧尾界。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

连续成本 $d(x,y)^2/2$ 的对偶用两个连续势 $u(x),v(y)$ 满足 $u(x)+v(y)\le d(x,y)^2/2$，对偶目标为 $\nu u+\mu v$。设 $v=-\varphi$，每个 $y$ 给 $u(x)\le\varphi(y)+d(x,y)^2/2$，所以最大的连续可行 $u$ 恰为 $Q\varphi$（连续性来自紧性及一致连续）。故
$$
W_2(\nu,\mu)^2/2=\sup_\varphi(\nu Q\varphi-\mu\varphi).
$$
若满足 $T_2(C)$，则对任意 $\nu$、$\varphi$，$\nu Q\varphi/C-H\le\mu\varphi/C$；用熵的对偶变分公式取 $\nu$ 上确界，得 $\log\mu e^{Q\varphi/C}\le\mu\varphi/C$。反过来若该指数界成立，熵变分给 $\nu Q\varphi/C-\log\mu e^{Q\varphi/C}\le H$，结合上界得 $\nu Q\varphi-\mu\varphi\le CH$。对连续势取上确界即 $W_2^2/2\le CH$。在这些证明中目标测度是 $\nu$，源测度和指数积分参考均为 $\mu$，势 $-\varphi$ 在源坐标。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

对于两坐标的平方和成本，$Q_1Q_2=Q_2Q_1=Q$，因为逐坐标极小化与同时对两变量求最小值相同。假设两个因子同满足 $T_2(C)$。固定 $x_2$，先用第一因子的指数界给 $\int e^{Q_1Q_2\varphi(\cdot,x_2)/C}d\mu_1\le e^{\int Q_2\varphi(y_1,x_2)d\mu_1(y_1)/C}$，再对 $x_2$ 积分。令 $\bar\varphi(y_2)=\int\varphi(y_1,y_2)d\mu_1(y_1)$，对任意固定 $z_2$ 有 $Q_2\varphi(y_1,x_2)\le\varphi(y_1,z_2)+d_2(x_2,z_2)^2/2$；积分消去 $y_1$ 后对 $z_2$ 取最小，得 $\int Q_2\varphi(y_1,x_2)d\mu_1(y_1)\le Q_2\bar\varphi(x_2)$。于是
$$
\int e^{Q\varphi/C}d(\mu_1\otimes\mu_2)
\le\int e^{Q_2\bar\varphi/C}d\mu_2
\le e^{\int\bar\varphi\,d\mu_2/C}
=e^{\int\varphi\,d(\mu_1\otimes\mu_2)/C}.
$$
用题3即得乘积 $T_2(C)$，归纳可处理有限多因子。各因子常数为 $C_i$ 时先统一放宽到 $\max C_i$。若距离平方为 $\sum_i a_i d_i^2$ 且各 $a_i>0$，则单个距离改为 $\sqrt{a_i}d_i$ 使其平方 Wasserstein 成本乘 $a_i$，熵不变，常数变为 $a_iC_i$，再张量化给 $\max_i a_i C_i$。

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

$\nu=(1-p,p)$ 与 $\mu=(1/2,1/2)$ 任一耦合的两个异点权重之差为 $p-1/2$（符号取决于坐标次序），其和至少 $|p-1/2|$。在同点先耦合 $\min(p,1/2)$ 和 $\min(1-p,1/2)$，剩余异点质量正好等于差的绝对值。因此因异点距离恒一，$W_1=|p-1/2|$，$W_2^2=|p-1/2|$。相对熵 $H(p)=p\log(2p)+(1-p)\log(2(1-p))$ 在 $1/2$ 处值和一阶导数均为零，二阶导 $H''(p)=1/[p(1-p)]\ge4$，故 $H(p)\ge2(p-1/2)^2$（端点由连续性延拓）。于是 $W_1^2\le H(p)/2$，即 $T_1(1/4)$；Taylor 展开给 $H(p)=2(p-1/2)^2+o((p-1/2)^2)$，使任何更小的 $C$ 违背邻近 $1/2$ 的运输式。因此该常数锐。同一展开下 $W_2^2/H(p)\sim1/(2|p-1/2|)\to\infty$，故没有任何有限 $T_2$ 常数。

</div>

## 第一百一十四章

<div data-mb-solution="ch114-ex01-answer" data-mb-for="ch114-ex01">

若 $\mu(A)>0$，则 $d\mu_A/d\mu=1_A/\mu(A)$，所以 $H(\mu_A|\mu)=\log(1/\mu(A))$。对 $\mu(A),\mu(B)>0$，任意 $\mu_A,\mu_B$ 耦合的点对都在 $A\times B$ 几乎处处，故平方成本至少 $d(A,B)^2$。由 Wasserstein 三角和 $T_2(C)$，
$$
d(A,B)\le W_2(\mu_A,\mu_B)\le W_2(\mu_A,\mu)+W_2(\mu,\mu_B)
\le\sqrt{2C\log(1/\mu(A))}+\sqrt{2C\log(1/\mu(B))}.
$$
取 $B=\{x:d(x,A)\ge r\}$，其距 $A$ 至少 $r$。若 $\mu(A)\ge1/2$ 且 $\mu(B)>0$，上式给 $(r-\sqrt{2C\log2})_+\le\sqrt{2C\log(1/\mu(B))}$。平方并取指数即 $\mu(B)\le e^{-(r-\sqrt{2C\log2})_+^2/(2C)}$。若 $\mu(B)=0$ 显然成立。这个推导保留了从两条件概率分别到参考概率的三角项，因而出现固定平移而不是把半数质量误当作整体质量。

</div>

<div data-mb-solution="ch114-ex02-answer" data-mb-for="ch114-ex02">

对乘积空间 $K^n$ 与 $d_n^2=\sum_i d_i^2$，第113章张量化给 $\mu^{\otimes n}$ 与单因子相同的 $T_2(C)$，故题1原样应用，得所有半数质量集合 $A$ 在所有维数上相同的尾界 $e^{-(r-\sqrt{2C\log2})_+^2/(2C)}$。对经验测度 $L_n(X),L_n(Y)$，取耦合 $\frac1n\sum_{i=1}^n\delta_{(x_i,y_i)}$，其两个边缘分别为两经验测度，平方成本为 $n^{-1}\sum_i d(x_i,y_i)^2=d_n(X,Y)^2/n$。最优成本不超过这个值，故
$$
W_2(L_n(X),L_n(Y))\le d_n(X,Y)/\sqrt n .
$$
由 Wasserstein 三角不等式，到任一固定概率 $\nu$ 的距离差绝对值不超过两经验测度的距离，因此 $X\mapsto W_2(L_n(X),\nu)$ 连续且 Lipschitz 常数 $\le1/\sqrt n$，相关典型集合均 Borel。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

令 $H(\nu|\mu)=H<\infty$，取 $r=d\nu/d\mu$ 的非负 Borel 代表（在无穷值的 $\mu$ 零测集上改为零）。$\nu$ 几乎处处有 $0<r<\infty$，且 $\int\log r\,d\nu=H$。负部 $\int_{r<1}r(-\log r)d\mu\le1/e$（因为实函数 $t(-\log t)$ 在 $[0,1]$ 上最大为 $1/e$），故正部由有限熵也有限，$\log r\in L^1(\nu)$。对任意 $\epsilon,\delta>0$，令
$$
A_n=\{W_2(L_n(X),\mu)\le\epsilon\},\quad B_n^0=\{W_2(L_n(X),\nu)\le\epsilon\}.
$$
经验 Wasserstein 相合性在两种独立样本下分别给 $\mu^n(A_n)\to1,\nu^n(B_n^0)\to1$。强大数定律用于 $\log r$ 又给 $\frac1n\sum_i\log r(x_i)\to H$ 于 $\nu$ 的独立样本几乎处处。取 $B_n=B_n^0\cap\{\text{各 }r(x_i)\text{ 正且有限，}\sum_i\log r(x_i)\le n(H+\delta)\}$，两事件概率皆趋一，故 $\nu^n(B_n)\to1$。由于乘积概率的密度为 $\prod_i r(x_i)$（由矩形集合上的积分验证，再用单调类定理），在 $B_n$ 上它不超过 $e^{n(H+\delta)}$。于是
$$
\nu^n(B_n)=\int_{B_n}\prod_i r(x_i)d\mu^n(X)\le e^{n(H+\delta)}\mu^n(B_n)
$$
即所需指数下界。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

只考虑 $H<\infty$、$W=W_2(\nu,\mu)>0$，其余情形结论自动。任取 $0<\epsilon<W/2$、$\delta>0$，取题3的集合 $A_n,B_n$。对于 $X\in B_n,Y\in A_n$，由题2的坐标耦合及三角不等式，
$$
W\le W_2(\nu,L_n(X))+W_2(L_n(X),L_n(Y))+W_2(L_n(Y),\mu)
\le2\epsilon+d_n(X,Y)/\sqrt n .
$$
故 $d_n(X,A_n)\ge\sqrt n(W-2\epsilon)$。当 $n$ 充分大时 $\mu^n(A_n)\ge1/2$，由统一集中假设得
$$
e^{-n(H+\delta)}\nu^n(B_n)
\le\mu^n(B_n)
\le b\exp(-(\sqrt n(W-2\epsilon)-a)_+^2/(2C)).
$$
当 $n$ 大时 $\nu^n(B_n)>0$，取对数移项并除以 $n$，得
$$
\frac{(\sqrt n(W-2\epsilon)-a)_+^2}{2Cn}
\le H+\delta+\frac{\log b-\log\nu^n(B_n)}n .
$$
左边因 $a$ 固定、$W-2\epsilon>0$，极限是 $(W-2\epsilon)^2/(2C)$，右边附加项趋零（$b$ 固定且 $\nu^n(B_n)\to1$）。于是 $(W-2\epsilon)^2\le2C(H+\delta)$。令两个任意小参数趋零得 $W^2\le2CH$。这证明反向且保持高斯二次指数所对应的常数，即使原集中含固定平移和乘法系数。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

在两点乘积空间中 $d_n(X,Y)^2$ 就是两个向量不同坐标的数目。取偶数 $n$，$A_n=\{S_n\le n/2\}$（$S_n=\sum_i x_i$），由二项对称性 $\mu^n(A_n)\ge1/2$。若 $S_n(X)\le n/2$，距集合为零；若 $S_n(X)>n/2$，每翻转一个坐标至多使 $S_n$ 降一，故至少需 $S_n(X)-n/2$ 次翻转，且将该数目的坐标一改成零即可达到 $A_n$，所以
$$
d_n(X,A_n)^2=(S_n(X)-n/2)_+ .
$$
二项中心极限定理知 $(S_n-n/2)/(\sqrt n/2)\Rightarrow G\sim N(0,1)$。阈值一是极限分布连续点，因此 $\mu^n\{S_n-n/2\ge\sqrt n/2\}\to\mathbb P(G\ge1)>0$。在该事件上 $d_n(X,A_n)\ge n^{1/4}/\sqrt2$，于是此距离阈值的尾概率有正下极限。如果所有积维数适用任何固定 $C>0,a\ge0,b\ge1$ 的高斯型尾界，则该概率至多 $b\exp(-(n^{1/4}/\sqrt2-a)_+^2/(2C))\to0$，矛盾。故两点概率虽满足一次运输熵，但关于平方和距离不具有维数无关高斯集中。

</div>

## 第一百一十五章

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

在第115.1节的假设下取 $\epsilon>0$，定义 $Q_C(\epsilon g)(x)=\inf_y(\epsilon g(y)+|x-y|^2/(2C))$。它因 $g$ 有界而处于 $[-\epsilon\|g\|_\infty,\epsilon\|g\|_\infty]$（上界采用 $y=x$），且由把候选写成 $y=x+h$ 获得 Lipschitz 常数 $\epsilon L$。逐点 $Q_C(\epsilon g)(x)-\epsilon g(y)\le|x-y|^2/(2C)$。对边际为 $\nu,\mu$ 的耦合积分，对耦合成本取下确界并应用 $T_2(C)$，
$$
\nu Q_C(\epsilon g)-\epsilon\mu g\le W_2^2/(2C)\le H(\nu|\mu).
$$
令 $q=Q_C(\epsilon g)$、$Z=\mu e^q$，取 $\nu(dx)=e^{q(x)}\mu(dx)/Z$。其密度上下有界，故有有限二阶矩，熵为 $\nu q-\log Z$。将它代入，$\nu q$ 两边抵消，得 $\log Z\le\epsilon\mu g$。证明仅用了耦合定义和显式指数倾斜，不需要先证明非紧空间中的运输对偶定理。

</div>

<div data-mb-solution="ch115-ex02-answer" data-mb-for="ch115-ex02">

在 $\epsilon>0$ 且 $g$ 满足第115.1节测试条件时，因 $g$ 有界连续、代价二次增长，极小点存在，记为 $x+h$。与 $y=x$ 比较，$|h|^2/(2C)\le\epsilon(g(x)-g(x+h))\le\epsilon L|h|$，故 $|h|\le2C\epsilon L$。Taylor 公式与有界 Hessian 给
$$
\epsilon g(x+h)+|h|^2/(2C)
=\epsilon g(x)+\epsilon\nabla g(x)\cdot h+|h|^2/(2C)+O(\epsilon^3)
$$
一致于 $x$。中间二次部分配方为 $|h+C\epsilon\nabla g(x)|^2/(2C)-C\epsilon^2|\nabla g(x)|^2/2$，故得到下界；代入候选 $h=-C\epsilon\nabla g(x)$ 得到反向上界，余项具有相同阶。于是 $Q_C(\epsilon g)=\epsilon g-C\epsilon^2|\nabla g|^2/2+O(\epsilon^3)$ 一致成立。取指数，利用 $g$ 及导数有界积分：
$$
\mu e^{Q_C(\epsilon g)}=1+\epsilon\mu g+\epsilon^2(\mu g^2-C\mu|\nabla g|^2)/2+O(\epsilon^3).
$$
这里 $\mu g^2$ 指 $\int g^2d\mu$。再用 $\log(1+z)=z-z^2/2+O(z^3)$，
$$
\log\mu e^{Q_C(\epsilon g)}=\epsilon\mu g+\epsilon^2(\mu g^2-(\mu g)^2-C\mu|\nabla g|^2)/2+O(\epsilon^3).
$$
由第一题，其上界为 $\epsilon\mu g$，两侧减去一阶项、除以 $\epsilon^2/2$、令正 $\epsilon\to0$，得到 $\operatorname{Var}_\mu g\le C\mu|\nabla g|^2$。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

$h=(1+\epsilon g)^2=1+2\epsilon g+\epsilon^2g^2$。有界 $g$ 使 $\epsilon$ 小时 $h$ 一致趋近于一。用 $(1+z)\log(1+z)=z+z^2/2+O(z^3)$ 得
$$
\mu(h\log h)=2\epsilon\mu g+3\epsilon^2\mu g^2+O(\epsilon^3),\quad
(\mu h)\log(\mu h)=2\epsilon\mu g+\epsilon^2\mu g^2+2\epsilon^2(\mu g)^2+O(\epsilon^3).
$$
相减给熵 $2\epsilon^2\operatorname{Var}_\mu g+O(\epsilon^3)$；对数 Sobolev 右侧为 $2C\epsilon^2\int|\nabla g|^2d\mu$，故蕴涵 Poincaré。仅有 $T_1$ 则不足以推出该不等式：均匀两点概率的有限熵概率测度集中于两点，$W_1=|p-1/2|$，且 $H(p)\ge2(p-1/2)^2$（因为 $H''(p)=1/(p(1-p))\ge4$），对 $p=0,1$ 由连续性传递熵界，所以 $T_1(1/4)$ 成立。取 $g(x)=\cos(\pi x)$，有 $g(0)=1,g(1)=-1$，方差为一，$g'(0)=g'(1)=0$，故任何环境梯度能量常数都不可能控制方差。这并不排除该离散空间上定义其他梯度和 Poincaré 不等式。

</div>

<div data-mb-solution="ch115-ex04-answer" data-mb-for="ch115-ex04">

设 $F$ 为有界实值 $C^2$ 函数，且其一、二阶导数均有界。记 $m(y)=\int F(x,y)d\mu_1(x)$、$m_0=\int m(y)d\mu_2(y)$。则 $F-m_0=(F-m)+(m-m_0)$；第一项在固定 $y$ 下对 $x$ 积分为零，故混合内积为零。由此
$$
\operatorname{Var}_{\mu_1\otimes\mu_2}F
=\int\operatorname{Var}_{\mu_1}F(\cdot,y)d\mu_2(y)+\operatorname{Var}_{\mu_2}m.
$$
第一项至多 $C_1\int|\nabla_xF|^2d(\mu_1\otimes\mu_2)$。第二项至多 $C_2\int|\nabla_y m|^2d\mu_2$，而由有界导数可在积分号下求导，得 $\nabla_y m=\int\nabla_yF\,d\mu_1$，由 Jensen 不等式得其平方范数至多 $\int|\nabla_yF|^2d\mu_1$。于是分块能量界成立。将前 $n-1$ 个坐标当作一个因子、最后一个当作另一因子，并对前因子保留每块 $C_i$ 的能量界，归纳得到 $\operatorname{Var}F\le\sum_i C_i\int|\nabla_i F|^2$，故乘积常数至多 $\max_i C_i$。测试函数若只依赖第 $i$ 块，其方差与总能量等于该块的原方差、原能量，所以积测度的任一 Poincaré 常数都必须不小于每个 $C_i^*$。对上界取各因子最优常数的任意逼近再趋极限，即证积测度最优常数恰为最大。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

设 $g,\Phi$ 满足第115.4节的假设。$g\circ\Phi$ 有界，因为 $g$ 有界；其梯度 $D\Phi^T(\nabla g)\circ\Phi$ 有界，Hessian 中两项分别由 $D\Phi$ 两次乘以 $\nabla^2g$ 以及 $\nabla g$ 乘 $\nabla^2\Phi$ 形成，都有界。故属于 Poincaré 不等式的测试函数类。推前公式及链式法则给
$$
\operatorname{Var}_{\Phi_\#\mu}g=\operatorname{Var}_\mu(g\circ\Phi)
\le C\int|D\Phi^T\nabla g(\Phi)|^2d\mu
\le CL^2\int|\nabla g|^2d(\Phi_\#\mu).
$$
对于 $x\mapsto ax+b$，$a\ne0$，$L=|a|$，有 $C_{\Phi_\#\mu}^*\le a^2 C_\mu^*$；逆映射 $y\mapsto(y-b)/a$ 对应 Lipschitz 常数 $1/|a|$，得 $C_\mu^*\le a^{-2}C_{\Phi_\#\mu}^*$。合并即精确等式，特别 $a=1$ 的平移保持常数。

</div>

## 第一百一十六章

<div data-mb-solution="ch116-ex01-answer" data-mb-for="ch116-ex01">

设 $Z=g-\mu g$、$M(t)=\mu e^{tZ}$。对有界且一二阶导数有界的光滑 $g$，$e^{tZ/2}$ 属于测试函数类，梯度为 $(t/2)e^{tZ/2}\nabla g$，因而
$$
M(t)-M(t/2)^2\le Ct^2L^2M(t)/4=aM(t).
$$
$a=CL^2t^2/4<1$，故取对数有 $\log M(t)\le2\log M(t/2)-\log(1-a)$。归纳 $m$ 步得到
$$
\log M(t)\le 2^m\log M(t/2^m)+\sum_{j=0}^{m-1}2^j[-\log(1-a/4^j)].
$$
由于 $\mu Z=0$ 且 $Z$ 有界，当 $v\to0$ 时 $M(v)=1+O(v^2)$，故 $\log M(v)=O(v^2)$，首项趋于零。对于 $z\in[0,a]$，$-\log(1-z)\le z/(1-a)$，求和 $\sum 2^j a/((1-a)4^j)=2a/(1-a)$。当 $L>0$ 且 $|t|\le1/(\sqrt C L)$，$a\le1/4$，该上界 $\le CL^2t^2$。若 $L=0$，中心化函数为零。

对无界 Lipschitz $g$，因有限一阶矩 $|g(x)|\le |g(0)|+L|x|$ 可积。截断 $g_R=\max(-R,\min(R,g))$ 仍为 $L$-Lipschitz，卷积逼近得到有界、导数至二阶有界的光滑函数 $g_{R,\eta}$，Lipschitz 常数不增，卷积半径 $\eta\downarrow0$ 时一致收敛至 $g_R$。指数矩估计先推广至 $g_R$。随 $R\uparrow\infty$，$|g_R|\le |g|$、$\mu g_R\to\mu g$，故由 Fatou 引理得 $\mu e^{t(g-\mu g)}\le e^{CL^2t^2}$ 于同一参数范围。

</div>

<div data-mb-solution="ch116-ex02-answer" data-mb-for="ch116-ex02">

若 $L=0$，函数恒定，直接得到所求尾界。否则记 $v=CL^2>0$。对 $t\in[0,1/\sqrt v]$，由指数 Markov 不等式得 $\mu(g-\mu g\ge r)\le e^{-tr+vt^2}$。该二次多项式的无约束最小点为 $t=r/(2v)$，因此 $r\le2\sqrt v$ 可取该值，得到 $e^{-r^2/(4v)}$；若 $r>2\sqrt v$，取端点 $t=1/\sqrt v$，指数为 $1-r/\sqrt v\le-r/(2\sqrt v)$。按这两段，最小值对应的指数衰减项分别是 $r^2/(4v)$ 和 $r/(2\sqrt v)$。负偏差应用 $-g$，相加得到双侧尾概率上界。对于有限独立乘积，张量化保证相同常数 $C$；在积空间的欧氏度量下 $L$-Lipschitz 函数对整个梯度的统一界为 $L$（可先截断并作光滑卷积逼近），因此 $v=CL^2$ 不额外乘以维数。有限一阶矩也由各因子的有限一阶矩推出。在 $r=0$ 时右侧等于二，仍为上界。

</div>

<div data-mb-solution="ch116-ex03-answer" data-mb-for="ch116-ex03">

按未来坐标积分定义 $G_i$，因为 $F$ 各坐标 Lipschitz，$G_i$ 对第 $i$ 块有同一常数 $L_i$；由有限一阶矩可积。由于独立，固定前序坐标后 $D_i=G_i-\int G_i d\mu_i$ 恰是关于 $\mu_i$ 的中心化变量。因此在各因子具有有限一阶矩及有限正常数的假设下，当 $A=\max_i\sqrt{C_i}L_i>0$、$|t|\le1/A$，第一题给 $\mathbb E(e^{tD_i}\mid X_1,\ldots,X_{i-1})\le e^{C_i L_i^2t^2}$；若 $L_i=0$，$D_i=0$。逐步积分掉最后一项，其余项的指数在给定过去时已知，乘上这一界后递推，得到
$$
\mathbb E e^{t\sum_i D_i}\le\prod_i e^{C_iL_i^2t^2}=e^{Vt^2}.
$$
由相邻项相消可得 $\sum_iD_i=F-\mathbb E F$。当 $r\le2V/A$，取 $t=r/(2V)$ 得指数 $-r^2/(4V)$；否则取 $t=1/A$，指数 $-r/A+V/A^2\le-r/(2A)$。对负偏差改变符号，得到所需的双边界。这里 $V>0$ 由 $A>0$ 保证；若所有 $L_i=0$ 则 $F$ 常数。条件期望计算涉及非负指数，逐步合成同时证明最终指数矩有限。

</div>

<div data-mb-solution="ch116-ex04-answer" data-mb-for="ch116-ex04">

先取第115章的测试函数 $g$，令 $h=g-g(0)$，对 $\int_0^\infty h^2e^{-x}dx$ 分部积分，边界在零点为零，在无穷由有界性趋零，得 $2\int_0^\infty hh'e^{-x}dx$。Cauchy–Schwarz 后若积分非零，除以其平方根，平方得 $\int_0^\infty h^2e^{-x}\le4\int_0^\infty h'^2e^{-x}$；零时结论直接成立。负轴替换 $x=-y$ 同理。两边相加除以二，方差不超过关于常中心 $g(0)$ 的平方偏差，完成常数四的上界。

奇函数 $g_R$ 的均值零、除零测的折点外导数为 $\tfrac12 e^{|x|/2}\mathbf1_{|x|<R}$。固定 $R$ 后用光滑卷积逼近使函数一致收敛、导数在非折点收敛且全局有界，$\mu$ 对 Lebesgue 绝对连续，所以可用于常数下界。利用奇性及密度，
$$
\begin{aligned}
\operatorname{Var}_\mu g_R
&=\int_0^R(e^{x/2}-1)^2e^{-x}dx
+(e^{R/2}-1)^2\int_R^\infty e^{-x}dx\\
&=R-3+4e^{-R/2}-e^{-R}+1-2e^{-R/2}+e^{-R}
=R-2+2e^{-R/2},\\
\mu|g_R'|^2&=\int_0^R\frac14 e^x e^{-x}dx=R/4.
\end{aligned}
$$
二者之比 $4-8(1-e^{-R/2})/R\to4$，故任何小于四的常数均不满足不等式，最优常数等于四。

</div>

<div data-mb-solution="ch116-ex05-answer" data-mb-for="ch116-ex05">

由对称性 $\mu X=0$、$X(x)=x$ 为 1-Lipschitz。对 $r\ge0$，$\mu(|X|\ge r)=\int_r^\infty e^{-x}dx=e^{-r}$。而
$$
\mu e^{tX}=\frac12\int_0^\infty e^{-(1-t)x}dx+\frac12\int_0^\infty e^{-(1+t)x}dx.
$$
若 $|t|<1$，它等于 $\tfrac12(1/(1-t)+1/(1+t))=(1-t^2)^{-1}$；否则至少一段积分发散。假设 $T_1(C')$ 成立，任取有界 1-Lipschitz $f$，用指数倾斜概率 $\nu\propto e^{tf}\mu$（密度有界且有有限二阶矩），有 $t(\nu f-\mu f)\le |t| W_1$。因 $H\ge W_1^2/(2C')$，熵代入给
$$
\log\mu e^{t(f-\mu f)}=t(\nu f-\mu f)-H(\nu|\mu)
\le \sup_{s\ge0}(|t|s-s^2/(2C'))=C't^2/2 .
$$
取 $f_R$ 为坐标 $x$ 的有界对称截断，$\mu f_R=0$，随 $R\to\infty$ 用 Fatou 得 $\mu e^{tX}\le e^{C't^2/2}$ 对任意实 $t$，与 $t=1$ 发散矛盾。另一方面 $T_2$ 蕴涵 $T_1$（$W_1\le W_2$），所以它也不可能。尾概率本身也直接排除统一的全尺度平方指数上界，因为 $e^{-r}$ 衰减慢于任何 $e^{-c r^2}$。

</div>

## 第一百一十七章

<div data-mb-solution="ch117-ex01-answer" data-mb-for="ch117-ex01">

固定 $u\in(m,b)$。令 $F_u(x)=\int_m^{\min(x,u)}w(t)^{-1}dt=W(\min(x,u))$，则 $F_u(m)=0$ 且在 $x<u$ 导数为 $w^{-1}$，在 $x>u$ 为零。因此
$$
\int_m^b |F_u'|^2w=\int_m^u w^{-1}=W(u),\qquad
\int_m^b |F_u|^2v\ge\int_u^b W(u)^2v=W(u)^2V(u).
$$
$W(u)$ 严格正且有限，故任一满足 Hardy 不等式的常数至少为 $W(u)V(u)$。对 $u$ 取上确界得到 $C_H\ge B$。若 $B=\infty$，则这些测试函数的平方积分与能量之比可任意大，说明不存在有限统一 Hardy 常数。该测试不要求 $\int_m^b w^{-1}$ 或 $W(b)$ 有限，因为只在固定有界子区间上积分。

</div>

<div data-mb-solution="ch117-ex02-answer" data-mb-for="ch117-ex02">

假设 $B<\infty$，$F$ 满足第117.1节的端点绝对连续条件、有限能量且 $F(m)=0$。对 $x>m$ 写 $F(x)=\int_m^x F' dt$，Cauchy–Schwarz 对权 $w\sqrt W$ 给
$$
|F(x)|^2\le \int_m^x |F'|^2w\sqrt W\,dt\int_m^x(w\sqrt W)^{-1}dt
=2\sqrt{W(x)}\int_m^x |F'|^2w\sqrt W\,dt
$$
（$W'=1/w$，从 $m$ 处取极限，第二积分等于 $2\sqrt{W(x)}$）。若 $I(t)=\int_t^b\sqrt{W(x)}v(x)dx$，用 $\sqrt{W(x)}=\sqrt{W(t)}+\int_t^x W'/(2\sqrt W)$ 并交换非负积分，
$$
I(t)=\sqrt{W(t)}V(t)+\int_t^b\frac{W'(u)}{2\sqrt{W(u)}}V(u)du
\le \frac B{\sqrt{W(t)}}+\frac B2\int_t^b\frac{W'}{W^{3/2}}du
\le\frac{2B}{\sqrt{W(t)}}.
$$
最后一项从 $t$ 到任一 $z<b$ 的积分为 $2(W(t)^{-1/2}-W(z)^{-1/2})$，故上界无需假定端点的倒权积分是否发散。最后将首式乘 $v(x)$ 积分，用 Tonelli 与尾积分界，
$$
\int |F|^2v\le2\int |F'|^2w\sqrt W I(t)dt\le4B\int |F'|^2w .
$$
若右侧有限，亦同时保证左侧有限；若 $v$ 几乎处处零，结论平凡。

</div>

<div data-mb-solution="ch117-ex03-answer" data-mb-for="ch117-ex03">

中位点 $m$ 由密度连续正且总质量一保证唯一，左右半区质量均 $1/2$。方差是常数中心平方误差的最小值，故 $\operatorname{Var}_\mu f\le\int|f-f(m)|^2d\mu$。对右半区取 $w=v=\rho$ 和 $F=f-f(m)$，第二题给常数 $4B_+$；左半区反射给 $4B_-$。相加即
$$
\operatorname{Var}_\mu f\le4\max(B_+,B_-)\int |f'|^2d\mu .
$$
反向，固定右侧 $x>m$，取左半区为零、右半区为 $F_x(t)=\int_m^{\min(t,x)}\rho^{-1}$ 的测试函数。其支撑质量至多 $1/2$，所以 $(\int F_xd\mu)^2\le(1/2)\int F_x^2d\mu$。于是方差至少为 $\tfrac12\int F_x^2d\mu$，又由第一题其平方范数对能量的比值至少为 $V(x)W(x)$，故任何 Poincaré 常数至少为 $V(x)W(x)/2$。同样左半区给 $B_-/2$。所以 $\tfrac12\max(B_+,B_-)\le C_P\le4\max(B_+,B_-)$。必要性证明中的 $1/2$ 来自减去均值平方，而非 Hardy 不等式的估计误差。如果左右任一乘积上确界无穷，即不存在有限 $C_P$。

</div>

<div data-mb-solution="ch117-ex04-answer" data-mb-for="ch117-ex04">

必要性测试函数只有在 $[m,x]$（或反向紧区间）内变化，在该区间 $\rho$ 连续严格正，故 $1/\rho$ 有界，测试函数可在整个实线上延拓为有界 Lipschitz 函数。卷积光滑概率核使函数一致收敛，导数在除了折点 $m,x$ 之外逐点收敛，因为在各个剩余区间原导数连续；卷积导数范数一致有界。因此对 $\mu$ 由支配收敛定理传递方差及平方导数积分。故只对有界光滑测试假定的 Poincaré 不等式，仍必须给相同的必要条件。

若 $Y=cX+d$（$c>0$），$\widetilde\rho(y)=c^{-1}\rho((y-d)/c)$，$\widetilde m=cm+d$。对应右尾 $\widetilde T(cx+d)=T(x)$，倒权积分
$$
\int_{\widetilde m}^{cx+d}\frac{dy}{\widetilde\rho(y)}
=c^2\int_m^x\frac{du}{\rho(u)} .
$$
左右同样，故 $\widetilde B_\pm=c^2B_\pm$。直接将测试函数 $g(Y)$ 写为 $f(X)=g(cX+d)$，方差相同而 $f'(x)=c g'(cx+d)$，得 $\widetilde C_P\le c^2 C_P$；反向以逆仿射变换得到反向不等式，故 $\widetilde C_P=c^2 C_P$。对于负比例的仿射变换，两侧指标交换而最优常数仍乘 $c^2$。

</div>

<div data-mb-solution="ch117-ex05-answer" data-mb-for="ch117-ex05">

均匀 $(0,1)$ 的中位点为 $1/2$，右侧乘积 $(1-x)(x-1/2)$ 是开口向下二次多项式，导数 $3/2-2x$ 在 $x=3/4$ 为零，该处值为 $1/16$。反射给 $B_-=1/16$。所以 $1/32\le C_P\le1/4$；由第107章 Neumann–Wirtinger 不等式和余弦测试函数的等号情形得到 $C_P=1/\pi^2$，位于该范围内。对于 $\rho(x)=\tfrac12 e^{-|x|}$，中位点为零，右侧 $V(x)=e^{-x}/2$，$W(x)=2(e^x-1)$，其乘积 $1-e^{-x}$ 单调趋一，故 $B_+=1$，左侧同为一。第三题给 $1/2\le C_P\le4$。第116章已严格得到双边指数分布最优常数为四：使用 $g_R(x)=\operatorname{sgn}(x)(e^{\min(|x|,R)/2}-1)$，平方范数与能量之比趋于四，配合积分分部的上界。因而 $C_P=4B_*$ 的上界在该例达到；若一般性中把四替换为任意更小的常数，则此例不满足所得不等式。

</div>

## 第一百一十八章

<div data-mb-solution="ch118-ex01-answer" data-mb-for="ch118-ex01">

对严格正的内部密度，$\log\rho$ 凹，所以任意固定 $t>0$ 的等长增量 $\log\rho(x+t)-\log\rho(x)$（两点在区间内）随 $x$ 非增，可从凹函数的局部绝对连续、几乎处处导数非增及沿区间积分得到。在 $x+t$ 超出右端时比值 $\rho(x+t)/\rho(x)=0$，仍保持非增。取指数后积分，
$$
T(x)/\rho(x)=\int_0^\infty\frac{\rho(x+t)}{\rho(x)}dt
$$
非增，故风险率 $h_+(x)=\rho(x)/T(x)$ 非减。反射得到 $h_-(x)=\rho(x)/F(x)$ 非增。因为 $F(m)=T(m)=1/2$，可取 $h_*=2\rho(m)$，并有 $\rho(x)/T(x)\ge h_*$ 对 $x\ge m$，$\rho(x)/F(x)\ge h_*$ 对 $x\le m$。因此
$$
T(m+r)\le T(m)e^{-h_*r}=\tfrac12e^{-h_*r},\quad
F(m-r)\le F(m)e^{-h_*r}=\tfrac12e^{-h_*r}
$$
由积分 $\frac{d}{dr}\log T(m+r)\le-h_*$ 与 $\frac{d}{dr}\log F(m-r)\le-h_*$ 得出（超出支撑则直接为零）。两尾相加即 $\mu(|X-m|\ge r)\le e^{-h_* r}$。

</div>

<div data-mb-solution="ch118-ex02-answer" data-mb-for="ch118-ex02">

对局部绝对连续的 $f$，右侧 $|f(x)-f(m)|\le\int_m^x|f'|$，乘密度并交换非负积分得 $\int_m^b|f-f(m)|d\mu\le\int_m^b|f'|T(t)dt\le h_*^{-1}\int_m^b|f'|d\mu$，左侧用 $F(t)$ 同理。于是得到全区间一级不等式。进一步假设 $f\in L^2(\mu)$ 且 $\int |f'|^2d\mu<\infty$，取 $g=f-f(m)$，将其用于 $g^2$（$g^2(m)=0$）且用 Cauchy–Schwarz，
$$
\int g^2d\mu\le 2 h_*^{-1}\int |g||g'|d\mu\le 2 h_*^{-1}\|g\|_2\|g'\|_2.
$$
若 $\|g\|_2>0$，除以 $\|g\|_2$ 并平方得到 $\int g^2d\mu\le4h_*^{-2}\int|g'|^2d\mu$；零范数时同样成立。方差不超过 $\int g^2$，故 $C_P\le4/h_*^2$。

为确定集合形式的常数，在不改变质量的情况下合并有限并区间间的零长度空隙，并忽略端点单点。选原集合或相对补集的有限区间代表 $A$，使中位点不在其任何分量的内部。右侧分量 $(u,v)$ 质量 $\le T(u)\le \rho(u)/h_*$，左端 $u\ge m$ 为内部边界端点；左侧分量同理质量 $\le F(v)\le\rho(v)/h_*$。选取的端点互不重复，且属于原集合及补集共有的相对边界。故边界量 $\ge h_*\mu(A)\ge h_*\min\{\mu(E),1-\mu(E)\}$。半区间 $(a,m)$ 的边界量为 $\rho(m)$、质量 $1/2$，商为 $2\rho(m)=h_*$，得到在有限并区间类上的最优 Cheeger 常数。

</div>

<div data-mb-solution="ch118-ex03-answer" data-mb-for="ch118-ex03">

对于右侧 $t\ge m$，第一题给 $\rho(t)\ge h_*T(t)$，故倒权积分 $\int_m^x\rho^{-1}\le h_*^{-1}\int_m^x T^{-1}$。因为 $(1/T)'=\rho/T^2\ge h_*/T$，继续得
$$
\int_m^x\rho^{-1}\le h_*^{-2}(T(x)^{-1}-T(m)^{-1}) .
$$
乘 $T(x)$，右尾乘积 $\le h_*^{-2}(1-2T(x))\le h_*^{-2}$。左侧反射同理。因此 $B_*\le h_*^{-2}$，再用上一章 $C_P\le4B_*$ 即 $C_P\le4/h_*^2$。Laplace 密度 $\rho(x)=e^{-|x|}/2$ 在中位点零处取值 $1/2$，所以 $h_*=1$，上一章已计算 $B_*=1$，第116章得到 $C_P=4$，三项上界相等。不能由该特例推出任意对数凹分布均有 $B_*=h_*^{-2}$。

</div>

<div data-mb-solution="ch118-ex04-answer" data-mb-for="ch118-ex04">

拉伸指数密度 $\rho_q\propto e^{-|x|^q}$ 关于零对称，尾乘积的归一化常数抵消。对 $q>0$，当 $x\to\infty$，$x^{1-q}e^{-x^q}\to0$、$x^{1-q}e^{x^q}\to\infty$。求两个候选的导数，
$$
\begin{aligned}
\left(q^{-1} x^{1-q}e^{-x^q}\right)'&=e^{-x^q}(-1+(1-q)x^{-q}/q),\\
\left(q^{-1} x^{1-q}e^{x^q}\right)'&=e^{x^q}(1+(1-q)x^{-q}/q).
\end{aligned}
$$
原尾积分导数为 $-e^{-x^q}$，原倒密度积分导数为 $e^{x^q}$，故两个比值均可应用 L'Hôpital 法则得到渐近等价式。相乘 $V(x)W(x)\sim x^{2(1-q)}/q^2$。它随 $x\downarrow0$ 趋零，在有限中间区间连续，所以 $q>1$ 时右端渐近零、$q=1$ 时趋一，均有有限上确界；$q<1$ 时趋无穷。左端对称，上一章判据给正谱隙当且仅当 $q\ge1$。
对于 $\rho(x)=C(1+|x|)^{-\alpha}$、$\alpha>1$，$V(x)=C(1+x)^{1-\alpha}/(\alpha-1)$，$W(x)=C^{-1}((1+x)^{\alpha+1}-1)/(\alpha+1)$，所以乘积为
$$
\frac{(1+x)^2-(1+x)^{1-\alpha}}{(\alpha-1)(\alpha+1)}\longrightarrow+\infty .
$$
故无有限 Poincaré 常数；即使 $\alpha>3$ 时二阶矩有限，也不改变结论。

</div>

<div data-mb-solution="ch118-ex05-answer" data-mb-for="ch118-ex05">

靠近零端，$(1-x)^{\gamma-1}$ 有上下正常数界，故 $\rho(x)\asymp x^{\alpha-1}$，$\int_0^x\rho\asymp x^\alpha$，$\rho^{-1}\asymp x^{1-\alpha}$。固定足够小的 $d>0$，分解倒权积分为 $\int_x^d+\int_d^m$（取 $d<m$），第二项有限，而第一项至多常数乘
$$
\int_x^d t^{1-\alpha}dt=
\begin{cases}
(d^{2-\alpha}-x^{2-\alpha})/(2-\alpha),&\alpha\ne2,\\
\log(d/x),&\alpha=2 .
\end{cases}
$$
因此左端乘积分别为 $O(x^\alpha)$（$\alpha<2$）、$O(x^2(1+|\log x|))$（$\alpha=2$）、$O(x^2)$（$\alpha>2$），均趋零。靠近 $m$ 倒权积分趋零，剩余内部紧区间连续有界。所以 $B_-<\infty$。右端令 $u=1-x$，将参数 $\alpha$ 换成 $\gamma$ 并重复，即得 $B_+<\infty$。上一章于是给有限环境梯度 Poincaré 常数。若 $\alpha>1$，密度在零端趋零；若 $\gamma>1$，密度在一端趋零；其有限谱隙并不取决于密度全区间有统一正下界。这个判定并不计算锐常数。

</div>

## 第一百一十九章

<div data-mb-solution="ch119-ex01-answer" data-mb-for="ch119-ex01">

设 $u,v\ge0$ 且至少一个严格正，令 $m=(u+v)/2>0$，两个测试值为 $h_1,h_2$，约束 $(e^{h_1}+e^{h_2})/2\le1$。当 $u,v>0$ 时取 $e^{h_1}=u/m$、$e^{h_2}=v/m$，指数积分恰为一，线性测试值为

$$
\frac12 u\log(u/m)+\frac12 v\log(v/m)=\operatorname{Ent}_\mu(H).
$$

对其他任何测试，使用权重 $u/(2m),v/(2m)$ 的 Jensen 不等式，得到其积分不大于上述熵。若恰有一个值为零，例如 $u=0,v>0$，取 $e^{h_1}=\varepsilon$、$e^{h_2}=2-\varepsilon$，令 $\varepsilon\downarrow0$，上确界为 $(v/2)\log2$，仍等于熵。若两值均零，定义和测试积分都为零。

</div>

<div data-mb-solution="ch119-ex02-answer" data-mb-for="ch119-ex02">

设 $B_{\log}<\infty$ 且 $f$ 局部绝对连续、导数能量有限。对右半区有 $V_+\le1/2$，故 $V_+W_+\le B_{\log}/\log4$；左半区同理。由两权 Hardy 不等式，应用于在中位点为零的 $g$，并将左右能量相加，得到

$$
\|g\|_{L^2(\mu)}^2\le\frac{4 B_{\log}}{\log4}\int |f'|^2w<\infty.
$$

局部绝对连续函数的点值 $f(m)$ 有限，$f=g+f(m)$。由于 $\mu$ 为概率，三角不等式给

$$
\|f\|_2\le |f(m)|+\left(\frac{4 B_{\log}}{\log4}\int |f'|^2w\right)^{1/2}.
$$

由此有限能量蕴涵平方可积。不能给 $f$ 本身一个完全不依赖常数中心的同类范数界，因为任意常值函数的能量为零。

</div>

<div data-mb-solution="ch119-ex03-answer" data-mb-for="ch119-ex03">

令尾区质量 $V\in(0,1/2)$。测试 $h$ 在左半区、右半区非尾部分、尾区分别取 $\log(1/2),0,\log(1+1/(4V))$，指数积分为

$$
\frac12\cdot\frac12+\left(\frac12-V\right)+V+\frac14=1.
$$

而 $F_x=0$ 于左半区，在右半区非尾部分相乘的测试函数值为零，在尾区值为 $W_+(x)$，故测试积分精确为 $V W_+(x)^2\log(1+1/(4V))$。如果只令 $h=c>0$ 于尾区，其余为零，则指数积分为 $1-V+Ve^c>1$，不是允许的变分测试。负值选在测试函数为零的区域，即可构造在尾部取正值的有效变分测试函数而不产生负贡献。

</div>

<div data-mb-solution="ch119-ex04-answer" data-mb-for="ch119-ex04">

伸缩后的概率密度为 $\widetilde\rho(y)=\rho((y-d)/k)/k$，中位点为 $km+d$。取 $y=kx+d$，左右对应尾质量不变，倒密度积分例如

$$
\int_{km+d}^{kx+d}\frac{du}{\widetilde\rho(u)}
=k^2\int_m^x\frac{dt}{\rho(t)}.
$$

故 $\widetilde B_{\log}=k^2 B_{\log}$。对于新变量函数 $h(y)$，令 $f(x)=h(kx+d)$；熵保持不变，但原坐标能量为 $k^2\int|h'|^2d\widetilde\mu$。原最优常数给新常数不大于 $k^2 C_{\rm LS}$。反向使用逆变换得到反向界，所以精确相等，包括常数无穷的情形。

</div>

<div data-mb-solution="ch119-ex05-answer" data-mb-for="ch119-ex05">

中位点为 $1/2$，右半区令 $v=1-x\in(0,1/2)$，则 $W=x-1/2=1/2-v$，左右对称。因此

$$
B_{\log}=\sup_{0<v<1/2}v(1/2-v)\log(2/v).
$$

代入 $v=1/4$ 得下界 $\log8/16$。上界使用 $1/2-v\le1/2$，而 $v\log(2/v)$ 的导数为 $\log(2/v)-1>0$ 于 $0<v<1/2$，故该项不超过 $(\log4)/2$。因此 $B_{\log}\le\log4/4<\infty$。判据说明均匀分布有有限对数 Sobolev 常数，且 $\log8/128\le C_{\rm LS}\le25\log4$；并不主张这些数值为最优常数。

</div>

## 第一百二十章

<div data-mb-solution="ch120-ex01-answer" data-mb-for="ch120-ex01">

右侧 $V=e^{-x}/2$，$W=2(e^x-1)$，因此

$$
V(x)\log(2/V(x))W(x)=(1-e^{-x})(x+\log4)\to+\infty .
$$

对数 Sobolev 不等式不成立。但 $V(x)W(x)=1-e^{-x}$ 的上确界为 $1$，左右对称，第117章 Poincaré 判据仍给有限常数。两者的差正是小概率尾区中发散的对数因子。

</div>

<div data-mb-solution="ch120-ex02-answer" data-mb-for="ch120-ex02">

由阈值 $\gamma\ge2-\alpha$，这里最小 $\gamma=3/2$。取 $\omega=(1+|x|)^{3/2}$，内在坐标是

$$
r(x)=\operatorname{sgn}(x)\,4[(1+|x|)^{1/4}-1].
$$

对称性使 $\mu r=0$（它可积），故内在坐标满足 $\mu(|r(X)|\ge t)\le2e^{-t^2/C}$。当 $|x|\to\infty$，$|r(x)|^2\sim16 |x|^{1/2}$；于是原变量尾概率不超过 $2e^{-c |x|^{1/2}}$ 对充分大的 $|x|$ 成立。这与密度的拉伸指数幂吻合，但没有得到原变量单位欧氏 Lipschitz 函数的高斯集中。

</div>

<div data-mb-solution="ch120-ex03-answer" data-mb-for="ch120-ex03">

这里 $\kappa=3$，因此 $\kappa+1=4$。对幂权 $\gamma<4$ 的判据首项为 $(1+x)^{2-\gamma}\log(1+x)/(4-\gamma)$。$\gamma=2$ 时与 $\log x/2$ 同阶，发散，故不成立；$\gamma=5/2$ 时为 $O(x^{-1/2}\log x)$，趋零，故成立。第三种权重恰为临界二次幂的 $\eta=1$ 对数补偿，由正文临界判据，乘积趋向 $1/(\kappa-1)=1/2$，于是上确界有限、对数 Sobolev 成立。中位点附近和有限内区均由正连续权重保证无发散。

</div>

<div data-mb-solution="ch120-ex04-answer" data-mb-for="ch120-ex04">

在 $x\downarrow0$，$\rho(x)\asymp x^{-1/2}$，故 $V_-(x)\asymp x^{1/2}$，倒密度近端为 $\rho(x)^{-1}\asymp x^{1/2}$，可积，故 $W_-(x)\asymp1$。左判据与 $x^{1/2}|\log x|$ 同阶，趋零。右端置 $h=1-x\downarrow0$，$\rho(x)\asymp h^2$，故 $V_+(x)\asymp h^3$，而倒密度积分近端与 $\int_h^{h_0} t^{-2}dt\asymp h^{-1}$ 同阶。因此右判据与 $h^2|\log h|$ 同阶，亦趋零。两个中位点半区中其他部分均有界，从而得到具有有限常数的无附加权重对数 Sobolev 不等式。

</div>

<div data-mb-solution="ch120-ex05-answer" data-mb-for="ch120-ex05">

取 $r(0)=0$、$\omega=(1+|x|)^2\log(e+|x|)$（第120.2节已证有限加权对数 Sobolev 常数）。在 $x>0$，内在坐标导数为 $r'(x)=1/[(1+x)\sqrt{\log(e+x)}]$，而 $2\sqrt{\log x}$ 的导数为 $1/(x\sqrt{\log x})$（$x>1$）。导数比趋一、两函数都趋于无穷（用导数渐近等价及比较发散积分），所以 L'Hôpital 给 $r(x)\sim2\sqrt{\log x}$。负半轴由对称性得 $|r(x)|\sim2\sqrt{\log |x|}$。幂尾密度下此坐标可积、均值为零；加权对数 Sobolev 及 Herbst 方法推出 $\mu(|r(X)|\ge t)\le2e^{-t^2/C}$。因此对任意固定 $0<c<4/C$，充分大的 $R$ 有

$$
\mu(|X|\ge R)\le2\exp(-r(R)^2/C)\le2R^{-c}.
$$

所得估计为幂尾界而非原坐标高斯集中，且此衰减指数未必等于分布的精确幂尾指数。

</div>

## 第一百二十一章

<div data-mb-solution="ch121-ex01-answer" data-mb-for="ch121-ex01">

设本质上下界为 $a,b$。方差是常数中心平方偏差的最小值，故

$$
\operatorname{Var}f\le\int\left(f-\frac{a+b}2\right)^2d\mu
\le\frac{(b-a)^2}4=\frac{\operatorname{Osc}(f)^2}4.
$$

若概率空间由两个各半概率的点组成，且函数值分别为 $a,b$，其均值就是中点，两个平方偏差均为 $(b-a)^2/4$，于是等号成立。该常数因此在一般有界随机变量类中为最优常数。

</div>

<div data-mb-solution="ch121-ex02-answer" data-mb-for="ch121-ex02">

取分位点 $a_{\varepsilon_-},b_{\varepsilon_+}$，其外尾分别质量 $\varepsilon_-,\varepsilon_+$。总外尾贡献至多 $(\varepsilon_-+\varepsilon_+)\operatorname{Osc}^2=\varepsilon\operatorname{Osc}^2$。左右中心区分别应用截断 Hardy 得

$$
\beta_*(\varepsilon)\le4\max\left(
\sup_{\substack{x>m\\V_+(x)\ge\varepsilon_+}}V_+(x)W_+(x),
\sup_{\substack{x<m\\V_-(x)\ge\varepsilon_-}}V_-(x)W_-(x)
\right)
$$

（此处 $0<\varepsilon_-,\varepsilon_+<1/2$，确保中心两半区非空）。若某侧的截断乘积上确界严格大于另一侧，可考虑向该侧增加误差预算：它的上确界不增，而另一侧的上确界不减，是否严格改善需比较这两个函数。对于对称分布，两侧函数相同且关于预算非增；任何分配至少有一侧预算不超过 $\varepsilon/2$，故等分使该最大值最小。非对称情形不必以等分为最优。

</div>

<div data-mb-solution="ch121-ex03-answer" data-mb-for="ch121-ex03">

测试函数 $f_x$ 在 $y\le m$ 为零，$m<y<x$ 导数为 $1/(\rho(y)W_+(x))$，而 $y\ge x$ 恒为一。因此其能量为

$$
\int_m^x\frac1{\rho(y)W_+(x)^2}dy=\frac1{W_+(x)}.
$$

尾区占质量 $V_+(x)$ 且函数值一，从而 $\int f_x^2d\mu\ge V_+(x)$。非零区不超过质量 $1/2$，故 $\mu f_x\le(\mu f_x^2)^{1/2}/\sqrt2$，方差至少 $V_+(x)/2$。弱不等式中的误差是振幅平方的乘积；通过归一化，$\varepsilon\operatorname{Osc}(f_x)^2=\varepsilon$ 恰成为与尾概率同尺度的固定项。若不归一化，所有项都会同乘以 $W_+(x)^2$；归一化能直接看出选择 $V_+(x)\ge4\varepsilon$ 的原因。

</div>

<div data-mb-solution="ch121-ex04-answer" data-mb-for="ch121-ex04">

$\kappa=2$ 时有

$$
H(v)=\frac{(2v)^{-2}-2v}{(2-1)(2+1)}
=\frac1{12v^2}-\frac{2v}{3}.
$$

由双侧截断界，$\beta_*(\varepsilon)\asymp\varepsilon^{-2}$。若 $\kappa=5$，公式中的指数 $2/(\kappa-1)=1/2$，故 $\beta_*(\varepsilon)\asymp\varepsilon^{-1/2}$。两个幂次均由尾概率分位换元得到，不是由单一的密度下降指数直接等同而来。

</div>

<div data-mb-solution="ch121-ex05-answer" data-mb-for="ch121-ex05">

若 $\beta_*(\varepsilon)\le C$ 对所有充分小的 $\varepsilon$ 成立，则固定有界测试 $f$，令 $\varepsilon\downarrow0$，振幅误差趋零，有 $\operatorname{Var}f\le C\mathcal E(f)$。对于平方可积的有限能量局部绝对连续函数，取截断 $f_j=\max(-j,\min(f,j))$。有 $f_j\to f$ 于 $L^2(\mu)$（支配收敛），且 $\mathcal E(f_j)\le\mathcal E(f)$，由截断链式法则可知。故 $\operatorname{Var}f=\lim_j\operatorname{Var}f_j\le C\mathcal E(f)$。反向普通 Poincaré 成立显然可取 $\beta_*(\varepsilon)$ 一致有界。因此弱系数在小误差时是否有界，恰刻画普通谱隙。

</div>

## 第一百二十二章

<div data-mb-solution="ch122-ex01-answer" data-mb-for="ch122-ex01">

设 $f$ 有界实值且 $a\le f\le b$ 几乎处处，$\lambda>0$；对预解极小点 $v$ 作截断 $\tilde v=\max(a,\min(v,b))$，每点离 $f$ 的距离不增加，同时 $|\tilde v'|\le|v'|$ 几乎处处，故整个极小目标不增。由严格凸极小问题的唯一性，$v=\tilde v$ 几乎处处，即 $J_\lambda$ 保留区间约束。有限次迭代仍保留，且满足区间约束的函数集合在 $L^2$ 中闭，所以对 $t>0$ 由 $J_{t/n}^n\to P_t$ 强收敛传递约束；$t=0$ 为恒等算子。取 $a,b$ 为原函数本质上下界即振幅不增。

此外常函数 $1$ 属于形式域且与所有形式域测试函数的能量双线性形式值均为零；由形式表示，$1\in D(A)$、$A1=0$。所以 $P_t1=1$，由自伴性，$\mu(P_tf)=\langle P_tf,1\rangle=\langle f,P_t1\rangle=\mu f$。

</div>

<div data-mb-solution="ch122-ex02-answer" data-mb-for="ch122-ex02">

设 $O=\operatorname{Osc}f>0$、$v(t)=V(t)/O^2$，当 $v>0$ 选择误差 $\varepsilon=v/2$，得 $v'\le-v/\beta(v/2)$。若 $\beta(\varepsilon)\le C\varepsilon^{-\gamma}$，则

$$
v'\le-\frac{v^{1+\gamma}}{C2^\gamma},\qquad
(v^{-\gamma})'=-\gamma v^{-\gamma-1}v'\ge \frac{\gamma}{C2^\gamma}.
$$

对正时刻 $s<t$ 积分，得到 $v(t)^{-\gamma}\ge v(s)^{-\gamma}+\gamma(t-s)/(C2^\gamma)$。利用原半群在零时刻连续，且当 $v(0)>0$ 时可令 $s\downarrow0$，得

$$
v(t)\le\left(v(0)^{-\gamma}+\frac{\gamma t}{C2^\gamma}\right)^{-1/\gamma}.
$$

若 $v(0)=0$，中心化函数在 $L^2$ 中为零，半群一直为零；若中途归零，之后同样为零。由 $v(0)\le1/4$，得到统一的 $(1+t)^{-1/\gamma}$ 界。

</div>

<div data-mb-solution="ch122-ex03-answer" data-mb-for="ch122-ex03">

对 $t\ge1$ 考虑以下大时间估计。$\kappa=2$ 时弱常数指数为 $\gamma=2/(\kappa-1)=2$。上界给方差 $\le C O^2(1+t)^{-1/2}$。在振幅一的统一测试类中，选上一章尾部测试点 $x\asymp\sqrt t$，则尾质量 $\asymp x^{-1}\asymp t^{-1/2}$、$V_+(x)W(x)\asymp x^2\asymp t$，故谱 Jensen 下界同阶。因此 $D(t)\asymp (1+t)^{-1/2}$。

$\kappa=5$ 时 $\gamma=1/2$，上界指数 $1/\gamma=2$；相同的截断位置 $x\asymp\sqrt t$ 产生尾质量 $x^{-4}\asymp t^{-2}$，指数因子仍有正的统一下界，故统一方差量级为 $(1+t)^{-2}$。

</div>

<div data-mb-solution="ch122-ex04-answer" data-mb-for="ch122-ex04">

若 $\alpha=1/2$，第121章弱常数为 $\beta_*(\varepsilon)\asymp[\log(1/\varepsilon)]^2$，即 $\gamma=2$。上界的时间指数为 $1/(1+\gamma)=1/3$，故统一有 $\operatorname{Var}(P_tf)\le C O^2e^{-ct^{1/3}}$。下界中 $VW\asymp x^{2-2\alpha}=x$，而 $V_+(x)\asymp x^{1/2}e^{-\sqrt x}$，所以要平衡 $\sqrt x$ 和 $t/x$，取 $x(t)\asymp t^{2/3}$。这两者都与 $t^{1/3}$ 同阶，给 $D(t)\ge c'e^{-C't^{1/3}}$，确定了拉伸指数中的幂 $1/3$。

</div>

<div data-mb-solution="ch122-ex05-answer" data-mb-for="ch122-ex05">

令 $g=f_x-\mu f_x$，记 $W(x)=W_+(x)$，谱测度 $\sigma$ 的总质量 $V_0=\|g\|_2^2\ge V_+(x)/2$，第一矩 $\int\lambda d\sigma=\mathcal E(g,g)=1/W(x)$。归一化为概率 $\sigma/V_0$，对凸函数 $e^{-2t\lambda}$ 应用 Jensen 不等式：

$$
\operatorname{Var}(P_tf_x)
=V_0\int e^{-2t\lambda}d(\sigma/V_0)
\ge V_0\exp\big(-2t/(W(x)V_0)\big)
\ge\frac{V_+(x)}2\exp\big(-4t/(W(x)V_+(x))\big).
$$

最后一步使用 $V_0$ 的下界同时控制前因子以及指数的分母。对幂尾和拉伸指数下界，$x$ 随 $t$ 选择，所以测试函数 $f_{x(t)}$ 也随时间改变。由此可排除比所得尺度更快的统一振幅算子衰减，但对某个固定函数，它的谱测度可能远离零因而衰减更快；甚至常函数方差恒零。不能将两种量词混淆。

</div>

## 第一百二十三章

<div data-mb-solution="ch123-ex01-answer" data-mb-for="ch123-ex01">

对固定非零形式域函数 $f$，函数 $r\mapsto(\|f\|_2^2-r\mathcal E(f))/\|f\|_1^2$ 为仿射且斜率非正，所以其上确界 $\beta_*$ 非增。对 $0\le\theta\le1$，每个仿射函数在 $\theta r+(1-\theta)s$ 的值等于其在 $r,s$ 的加权和，取上确界后不超过 $\theta\beta_*(r)+(1-\theta)\beta_*(s)$，即凸性。常数函数 $f=1$ 有能量零、两个范数均为一，故 $\beta_*\ge1$。谱测度给

$$
\|f\|_2^2=\int(1-e^{-t\lambda})\,d\nu_f+\langle f,P_tf\rangle
\le t\mathcal E(f)+\|P_t\|_{1\to\infty}\|f\|_1^2.
$$

用 $1-e^{-t\lambda}\le t\lambda$ 与 Hölder 得最后一步；若算子范数为无穷，不等式仍以扩展实数解释。对非零形式域测试取上确界即 $\beta_*(t)\le\|P_t\|_{1\to\infty}$。

</div>

<div data-mb-solution="ch123-ex02-answer" data-mb-for="ch123-ex02">

设 $f$ 为非零形式域函数，$d>0$、$K\ge1$；以 $a=\|f\|_1^2$ 归一化 $u=\|f\|_2^2/a$、$e=\mathcal E(f)/a$。超 Poincaré 给 $u\le re+Kr^{-d/2}$ 对 $0<r\le1$ 成立。若 $u\ge2K$，取 $r=(2K/u)^{2/d}$，得 $u^{1+2/d}\le2(2K)^{2/d}e$；否则 $u^{1+2/d}\le(2K)^{2/d}u$。合并即 $u^{1+2/d}\le C(e+u)$。乘 $a^{1+2/d}$ 得

$$
\|f\|_2^{2+4/d}\le C(\mathcal E(f)+\|f\|_2^2)\|f\|_1^{4/d}.
$$

反之由该式得 $e\ge C^{-1}u^{1+2/d}-u$。给定 $0<r\le1$，若 $u^{2/d}\ge2C/r$，则 $e\ge(2/r-1)u\ge u/r$；否则 $u<(2C/r)^{d/2}$。故对所有 $u$，$u\le re+(2C/r)^{d/2}$，乘以 $a$ 即恢复超 Poincaré，且 $\beta_*(r)\le (2C)^{d/2}r^{-d/2}$。两个方向未改变次数 $d/2$。

</div>

<div data-mb-solution="ch123-ex03-answer" data-mb-for="ch123-ex03">

对非零 $f\in L^1\cap L^2$，令 $v(t)=\|P_tf\|_2^2/\|f\|_1^2$。在 $t>0$，由谱定理求导得 $v'=-2\mathcal E(P_tf)/\|f\|_1^2\le0$，且收缩性给 $\|P_tf\|_1\le\|f\|_1$。如果 $v\ge2K$，超 Poincaré 中选 $r=(2K/v)^{2/d}$ 可得

$$
v'\le-cv^{1+2/d},\qquad c=(2K)^{-2/d}.
$$

当 $v(t)>2K$ 时，非增性使整个 $(0,t]$ 上均在阈值以上。因此 $(v^{-2/d})'\ge2c/d$，从任意 $s\in(0,t)$ 积分，丢弃非负的初始逆幂再让 $s\downarrow0$，得 $v(t)\le(2ct/d)^{-d/2}$。否则 $v(t)\le2K$。故

$$
\|P_t\|_{1\to2}\le\max(\sqrt{2K},(2ct/d)^{-d/4}).
$$

先在 $L^1\cap L^2$ 得此界，再稠密延拓；由对称性对偶得到同样的 $2\to\infty$ 界。分解 $P_t=P_{t/2}P_{t/2}$，其 $1\to\infty$ 范数不超过上述 $1\to2$ 范数在 $t/2$ 的平方，故为 $C(1+t^{-d/2})$，短时幂次为 $d/2$。

</div>

<div data-mb-solution="ch123-ex04-answer" data-mb-for="ch123-ex04">

令 $I$ 长度为 $h$、$f_I=h^{-1}\int_I f$。由 Jensen 不等式得 $|f(x)-f_I|^2\le h^{-1}\int_I|f(x)-f(y)|^2dy$，而绝对连续代表满足 $|f(x)-f(y)|^2\le|x-y|\int_I|f'|^2\le h\int_I|f'|^2$。对 $x$ 积分得

$$
\int_I|f-f_I|^2\le h^2\int_I|f'|^2.
$$

在各等长子区间常数部分和差值正交，所以 $\|f\|_2^2\le h^2\mathcal E(f)+h^{-1}\sum_j|\int_{I_j} f|^2\le h^2\mathcal E(f)+k\|f\|_1^2$。取 $k=\lceil r^{-1/2}\rceil$，则 $h^2\le r$；当 $r\le1$，$k\le r^{-1/2}+1\le2r^{-1/2}$，得到要求的最优系数上界。

</div>

<div data-mb-solution="ch123-ex05-answer" data-mb-for="ch123-ex05">

三角函数在两侧各有长度 $\ell$ 的支撑，对每侧以距中心的距离 $s$ 积分：$\|f_\ell\|_1=2\int_0^\ell(1-s/\ell)ds=\ell$，$\|f_\ell\|_2^2=2\int_0^\ell(1-s/\ell)^2ds=2\ell/3$，导数绝对值在支撑两侧为 $1/\ell$，故能量 $2\ell/\ell^2=2/\ell$。取 $\ell=\sqrt{6r}$ 对 $0<r\le1/24$，函数支撑在区间内，能量测试给

$$
\beta_*(r)\ge\frac{2\ell/3-2r/\ell}{\ell^2}=\frac1{3\sqrt{6r}}.
$$

由第四题上界，$\beta_*(r)\asymp r^{-1/2}$，并由多项式等价定理得 $\|P_t\|_{1\to\infty}\lesssim t^{-1/2}$。而第一题的谱不等式给 $\|P_t\|_{1\to\infty}\ge\beta_*(t)\gtrsim t^{-1/2}$，所以不能将短时幂次 $1/2$ 降低而仍保持常数一致。

</div>

## 第一百二十四章

<div data-mb-solution="ch124-ex01-answer" data-mb-for="ch124-ex01">

对非零实值形式域函数 $f$，令 $w=\|f\|_2^2>0$、$a=\|f\|_1^2$，用 $\nu=f^2\mu/w$ 作概率。则 $\int \sqrt w/|f|\,d\nu=\sqrt{a/w}$，由 Jensen 不等式得 $\int\log(\sqrt w/|f|)d\nu\le\tfrac12\log(a/w)$。乘 $-2w$ 即 $\operatorname{Ent}_\mu(f^2)\ge w\log(w/a)$，熵正无穷时结论仍成立。LSI $\operatorname{Ent}(f^2)\le C\mathcal E(f)$ 因而给 $e=\mathcal E(f)/a\ge (u/C)\log u$，其中 $u=w/a\ge1$。函数 $H(u)=u-(r/C)u\log u$ 严格凹，$H'(u)=1-(r/C)(1+\log u)$。若 $0<r\le C$，唯一最大点 $e^{C/r-1}$ 在定义域内，其值为 $(r/C)e^{C/r-1}$；若 $r>C$，在 $[1,\infty)$ 上导数负，最大值 $H(1)=1$。对所有测试取上确界得到相应的 $\beta_*(r)$ 上界。

</div>

<div data-mb-solution="ch124-ex02-answer" data-mb-for="ch124-ex02">

设 $\alpha_t=e^{-t}$、$\sigma_t^2=1-\alpha_t^2$。合成两次 Mehler 时，在固定 $x$ 处得到 $\alpha_s(\alpha_t x+\sigma_t Y)+\sigma_s Z$，其中 $Y,Z$ 独立标准正态。均值为 $\alpha_{s+t}x$，方差 $\alpha_s^2\sigma_t^2+\sigma_s^2=1-\alpha_{s+t}^2$，所以具有单次 $P_{s+t}$ 的同分布，半群律成立。若初值 $X$ 亦标准正态且独立，$\alpha_tX+\sigma_tY$ 的均值零、方差一，故 $\gamma$ 不变。正态对 $(X,\alpha_tX+\sigma_tY)$ 的协方差为

$$
\begin{pmatrix}1&\alpha_t\\\alpha_t&1\end{pmatrix},
$$

交换坐标后仍是同一中心联合正态，故 $\int f P_tg\,d\gamma=\int g P_tf\,d\gamma$。最后对光滑且 $g'$ 有界的 $g$，可支配求导得到 $(P_tg)'(x)=\alpha_t\int g'(\alpha_t x+\sigma_ty)d\gamma(y)=e^{-t}P_tg'(x)$。

</div>

<div data-mb-solution="ch124-ex03-answer" data-mb-for="ch124-ex03">

令 $g_t=P_tg$，初值有正下界、有限上界和有界前两阶导数。半群保持给定上下界及总质量，且 $\partial_tg_t=g_t''-xg_t'$。固定紧正时间区间，时间导数由可积的 $C(1+|x|)$ 控制且对数有界；因总质量不变，对熵求导只剩 $\int(1+\log g_t)\partial_tg_t\,d\gamma$；高斯分部积分给

$$
\frac d{dt}\operatorname{Ent}_\gamma(g_t)=-\int\frac{|g_t'|^2}{g_t}\,d\gamma .
$$

有界性和高斯尾保证截断边界消失，正下界保证分母不趋零。导数交换下，用 Cauchy–Schwarz 将 $P_tg'$ 写成 $P_t[(g'/\sqrt g)\sqrt g]$，得 $|g_t'|^2/g_t\le e^{-2t}P_t(|g'|^2/g)$。积分并用不变性，Fisher 信息不超过初值的 $e^{-2t}$ 倍。Mehler 表示和有界收敛定理给 $g_t$ 趋于常数均值，熵趋零，且初始时刻由有界支配收敛得到熵的连续性，故从零到无穷积分耗散式得 $\operatorname{Ent}_\gamma(g)\le\tfrac12\int |g'|^2/g\,d\gamma$。取 $g=f^2+\varepsilon$，$f\in C_c^\infty$，有 $|g'|^2/g\le4|f'|^2$；令 $\varepsilon\downarrow0$ 得所求 $\operatorname{Ent}_\gamma(f^2)\le2\int |f'|^2d\gamma$。一般形式域用截断、光滑卷积逼近并取几乎处处收敛子列，熵由 $s\log s\ge-1/e$ 和 Fatou 下半连续，能量通过形式范数收敛，故同一常数适用。

</div>

<div data-mb-solution="ch124-ex04-answer" data-mb-for="ch124-ex04">

完成平方 $e^{sx}e^{-x^2/2}=e^{s^2/2}e^{-(x-s)^2/2}$，积分得到 $\int e^{sx}d\gamma=e^{s^2/2}$。因此 $f_\lambda=e^{\lambda x}$ 有 $\|f_\lambda\|_1^2=e^{\lambda^2}$、$\|f_\lambda\|_2^2=e^{2\lambda^2}$，且 $f_\lambda'=\lambda f_\lambda$ 给能量 $\lambda^2e^{2\lambda^2}$，均有限。令 $v=\lambda^2\ge0$，超 Poincaré 最优系数至少为 $(1-rv)e^v$，其导数为 $(1-r-rv)e^v$。当 $0<r\le1$，最大点 $v=1/r-1$，对应最大值 $r e^{1/r-1}$；当 $r>1$，最大为 $v=0$ 时的一。这个下界与 LSI 给出的上界联合说明 $\log\beta_*(r)$ 的量级为 $r^{-1}$，但不足以确定最佳指数系数。

</div>

<div data-mb-solution="ch124-ex05-answer" data-mb-for="ch124-ex05">

把 $f_\lambda=e^{\lambda x}$ 代入 Mehler 表示，用标准正态的矩母函数，得 $P_tf_\lambda(x)=e^{\lambda e^{-t}x+\lambda^2(1-e^{-2t})/2}$。于是

$$
\|P_tf_\lambda\|_2^2=e^{\lambda^2(1-e^{-2t})+2\lambda^2 e^{-2t}}
=e^{\lambda^2(1+e^{-2t})}.
$$

除以 $\|f_\lambda\|_1^2=e^{\lambda^2}$ 得 $e^{\lambda^2 e^{-2t}}$。每个有限 $t>0$ 都有 $e^{-2t}>0$，令 $\lambda$ 趋无穷给比例无上界，故 $1\to2$ 算子范数无穷。由于概率空间 $\|h\|_2\le\|h\|_\infty$，$1\to\infty$ 亦不能有界。标量方程 $v'=-(2/C)v\log v$ 对 $v>0$ 作换元 $y=\log v$，得到 $y'=-(2/C)y$，所以 $y(t)=y(0)e^{-2t/C}$，$v(t)=v(0)^{e^{-2t/C}}$。任意有限时间的指数严格正，故此微分比较本身不能给与 $v(0)$ 无关的上界；上面的 Mehler 计算进一步确证在该具体半群中统一范数估计确实不存在。

</div>

## 第一百二十五章

<div data-mb-solution="ch125-ex01-answer" data-mb-for="ch125-ex01">

取非零 $f\in L^1\cap L^2$，令 $u(t)=\|P_tf\|_2^2/\|f\|_1^2$。由谱定理在 $t>0$ 求导 $u'(t)=-2\mathcal E(P_tf)/\|f\|_1^2$。再用 $L^1$ 压缩及超 Poincaré，有 $u(t)\le r\mathcal E(P_tf)/\|f\|_1^2+\beta(r)$。若 $u(t)>U$，取 $r=r(u(t))$ 且 $\beta(r(u(t)))\le u(t)/2$，得 $u'\le-u/r(u)$。因为 $u$ 非增，在 $(0,t]$ 全程超过 $U$；函数 $\Psi(v)=\int_v^\infty r(w)/w\,dw$ 的导数为 $-r(v)/v$，所以

$$
\frac{d}{ds}\Psi(u(s))\ge1\quad(0<s\le t).
$$

积分从 $s$ 至 $t$，用 $\Psi(u(s))\ge0$ 得 $\Psi(u(t))\ge t-s$，令 $s\downarrow0$ 即所求。若 $t\ge\Psi(U)$ 则 $u(t)>U$ 不可能；若 $t<\Psi(U)$ 则 $u(t)\le\Psi^{-1}(t)$。当 $u(t)\le U$ 时自然满足上界。以此统一控制 $\|P_tf\|_2^2/\|f\|_1^2$，稠密延拓至 $L^1$；通过自伴对偶以及半群 $P_t=P_{t/2}P_{t/2}$，给 $\|P_t\|_{1\to\infty}\le\|P_{t/2}\|_{1\to2}^2\le C(t/2)$，因而实现超有界性。

</div>

<div data-mb-solution="ch125-ex02-answer" data-mb-for="ch125-ex02">

若 $\beta(r)\le Kr^{-d/2}$ 对 $0<r\le1$，取 $U=2K$、$r(v)=(2K/v)^{2/d}$，代入有 $\beta(r(v))\le v/2$。直接求积分：

$$
\Psi(v)=(2K)^{2/d}\int_v^\infty w^{-1-2/d}dw
=\frac d2(2K)^{2/d}v^{-2/d}.
$$

因此 $\Psi^{-1}(t)=[(d/2)(2K)^{2/d}/t]^{d/2}=2K(d/(2t))^{d/2}$，在适用的短时间内 $\|P_t\|_{1\to2}^2\lesssim t^{-d/2}$，其算子范数为 $O(t^{-d/4})$。半群分解给 $\|P_t\|_{1\to\infty}\lesssim t^{-d/2}$。当 $t\ge\Psi(U)$ 时使用阈值 $U$ 的常数界。合并写成 $C(1+t^{-d/2})$，与第123章从 Nash 微分不等式得出的次数一致。

</div>

<div data-mb-solution="ch125-ex03-answer" data-mb-for="ch125-ex03">

令 $U=2A_0e^B$、$r(v)=(B/\log(v/(2A_0)))^{1/\alpha}$。对 $v\ge U$，$r(v)\le1$，而代入假设给 $\beta(r(v))\le A_0 e^{\log(v/(2A_0))}=v/2$。作 $y=\log(w/(2A_0))$ 得

$$
\Psi(v)=B^{1/\alpha}\int_{\log(v/(2A_0))}^\infty y^{-1/\alpha}dy
=\frac{\alpha B^{1/\alpha}}{1-\alpha}
[\log(v/(2A_0))]^{-(1-\alpha)/\alpha}.
$$

设 $C_\alpha=\alpha B^{1/\alpha}/(1-\alpha)$，则反函数由方程 $t=C_\alpha(\log(v/(2A_0)))^{-(1-\alpha)/\alpha}$ 给

$$
\Psi^{-1}(t)=2A_0\exp((C_\alpha/t)^{\alpha/(1-\alpha)}).
$$

因此统一 $1\to2$ 范数平方在短时间受上述量控制，再用 $t/2$ 的半群分解，把常数调整即得 $\|P_t\|_{1\to\infty}\le C_1 e^{C_2 t^{-\alpha/(1-\alpha)}}$，且大于阈值的时间用常数控制。

</div>

<div data-mb-solution="ch125-ex04-answer" data-mb-for="ch125-ex04">

当 $\alpha=1$，上述选择化成 $r(v)=B/\log(v/(2A_0))$，故

$$
\int_v^\infty\frac{r(w)}w\,dw
=B\int_{\log(v/(2A_0))}^\infty\frac{dy}{y}=\infty.
$$

所以从 $u' \le -u\log(u/(2A_0))/B$ 这一比较界，不能得到与任意大的初始 $u$ 无关的有限时间上界。对应等号方程以 $w=\log(u/(2A_0))$ 换元，$w'=-w/B$，有限时间仍给 $w(t)=w(0)e^{-t/B}$，随初值增大而增大。这仅说明取这样的准则上界时，标量积分方法不能提供统一范数估计；某个具体半群可能同时满足更强的多项式上界，仍然具有超有界性。第124章的高斯指数测试确实给一个不具超有界性的具体例子，但这个否定例需要独立计算，不能仅由上述积分发散推出。

</div>

<div data-mb-solution="ch125-ex05-answer" data-mb-for="ch125-ex05">

令 $y=\log(v/(2A_0))$ 且取足够大的 $v$，$r(v)=D/[y(\log y)^p]$，$D\ge2^pB$。则

$$
\log(e/r(v))=1-\log D+\log y+p\log\log y\ge\tfrac12\log y .
$$

因而 $B/(r(v)[\log(e/r(v))]^p)\le 2^pBy/D\le y$，所以 $\beta(r(v))\le A_0e^y=v/2$。计算

$$
\Psi(v)=D\int_y^\infty\frac{ds}{s(\log s)^p}
=\frac{D}{p-1}(\log y)^{1-p}
$$

当且仅当 $p>1$ 时积分有限。解 $\Psi(v)=t$，得 $\log y=[D/((p-1)t)]^{1/(p-1)}$，进一步 $v=2A_0\exp(\exp([D/((p-1)t)]^{1/(p-1)}))$。把 $t$ 替换成 $t/2$，并处理阈值以上时间的常数界，即得 $\|P_t\|_{1\to\infty}\le C_1\exp(\exp(C_2t^{-1/(p-1)}))$。当 $p=1$，积分变为 $\int ds/(s\log s)$，代换 $\log s$ 后为对数发散，故该积分比较不能提供有限短时界。

</div>

## 第一百二十六章

<div data-mb-solution="ch126-ex01-answer" data-mb-for="ch126-ex01">

当 $B(t)=\|P_t\|_{1\to\infty}<\infty$，对 $f\in L^1\cap L^2$，$\|P_{t/2}f\|_2^2=\langle f,P_tf\rangle\le B(t)\|f\|_1^2$，故 $\|P_{t/2}\|_{1\to2}\le\sqrt{B(t)}$，对偶给 $\|P_{t/2}\|_{2\to\infty}\le\sqrt{B(t)}$。在 $L^2(\mu)$ 可分的假设下取标准正交基 $(e_j)$，对任意有限有理（复情形有理实、虚部）系数组合，几乎处处

$$
|\sum_{j=1}^n c_j P_{t/2}e_j(x)|\le\sqrt{B(t)}(\sum_{j=1}^n |c_j|^2)^{1/2}.
$$

这些组合可数，去掉共同零测集后所有组合同时成立。固定点 $x$，系数在有限维稠密，故所有系数均满足；取单位系数上确界得到 $\sum_{j=1}^n|P_{t/2}e_j(x)|^2\le B(t)$，无限维时再令 $n\to\infty$，有限维时直接对全基求和。由于 $\mu(X)=1$，积分和 Tonelli 给 $\sum_j\|P_{t/2}e_j\|_2^2\le B(t)$，这就是概率归一化发挥作用之处。故 $P_{t/2}$ 为 Hilbert–Schmidt 算子，而 $P_t=P_{t/2}^*P_{t/2}$ 的迹等于此平方 Hilbert–Schmidt 范数，得 $\operatorname{Tr}(P_t)\le B(t)$。

</div>

<div data-mb-solution="ch126-ex02-answer" data-mb-for="ch126-ex02">

在 $t>0$ 且 $B(t)<\infty$ 的假设下，令 $E_\lambda=\mathbf1_{[0,\lambda]}(A)$。若 $\xi_j$ 为其像中的单位向量，谱定理给

$$
\langle \xi_j,P_t\xi_j\rangle=\int_0^\lambda e^{-t a}d\nu_{\xi_j}(a)\ge e^{-t\lambda}.
$$

对该子空间任意有限标准正交族 $\{\xi_1,\ldots,\xi_m\}$，因 $P_t$ 正且迹类，这些对角项之和至多热迹，于是 $m e^{-t\lambda}\le B(t)$。若子空间无限维便可取得任意大的 $m$，矛盾；故其维数有限，取全部基得 $N_A(\lambda)\le e^{t\lambda}B(t)$。现在 $R_\lambda=(I+A)^{-1}E_\lambda$ 为有限秩算子，谱定理在补频带 $(\lambda,\infty)$ 给

$$
\|(I+A)^{-1}-R_\lambda\|\le\sup_{a>\lambda}(1+a)^{-1}=(1+\lambda)^{-1}.
$$

于是预解由有限秩算子在范数下逼近，故紧。这个证明不需要假设热半群已知具有具体的积分核。

</div>

<div data-mb-solution="ch126-ex03-answer" data-mb-for="ch126-ex03">

若 $B(t)\le Ct^{-d/2}$ 对 $0<t\le1$，在计数界中令 $t=1/\lambda$（$\lambda\ge1$），得 $N_A(\lambda)\le eC\lambda^{d/2}$。若特征值按重数排列，则 $j\le N_A(\lambda_j)$，给大 $j$ 的下界 $\lambda_j\ge c j^{2/d}$。若 $B(t)\le C_0e^{C_1t^{-\delta}}$，其中 $C_0,C_1,\delta>0$，则 $\log N_A(\lambda)\le\log C_0+t\lambda+C_1t^{-\delta}$ 对非零计数成立。函数 $g(t)=t\lambda+C_1t^{-\delta}$ 的导数为 $\lambda-\delta C_1t^{-(\delta+1)}$，二阶导数为正，故充分大 $\lambda$ 时最小点在 $0<t\le1$ 内的 $t_*=(\delta C_1/\lambda)^{1/(1+\delta)}$。代入得

$$
g(t_*)=[(\delta C_1)^{1/(1+\delta)}+C_1(\delta C_1)^{-\delta/(1+\delta)}]\lambda^{\delta/(1+\delta)}.
$$

故 $N_A(\lambda)\le C_0\exp(C_2\lambda^{\delta/(1+\delta)})$。两者均仅为计数上界；没有逆向局部热核估计等额外输入，不能将其视为精确的 Weyl 渐近。

</div>

<div data-mb-solution="ch126-ex04-answer" data-mb-for="ch126-ex04">

由生成函数及高斯矩母函数，

$$
\int e^{ux-u^2/2}e^{vx-v^2/2}d\gamma(x)=e^{uv}.
$$

在固定紧参数邻域内被积函数及其任意有限阶导数由多项式乘 $e^{C|x|}$ 控制，高斯测度下可积。因此取 $u,v$ 导数后在零参数评价，右侧只有同阶项非零，得 $\int H_nH_m d\gamma=n!\mathbf1_{\{n=m\}}$。各 $H_n$ 首一恰 $n$ 次，故张成所有多项式。若 $f\in L^2(\gamma)$ 与之全部正交，整函数 $F(z)=\int f(x)e^{zx}d\gamma(x)$ 的各阶零点导数皆零（整性由 Cauchy–Schwarz 和高斯指数矩得出：当 $|z|\le R$ 时，任意固定阶 $k$ 导数的被积函数由可积的 $|f(x)||x|^k e^{R|x|}$ 控制），所以恒零。其虚轴取值是 $L^1(dx)$ 函数 $f(x)e^{-x^2/2}/\sqrt{2\pi}$ 的 Fourier 变换，唯一性给 $f=0$。故 $H_n/\sqrt{n!}$ 是完备标准正交基。

由 Mehler 表示，

$$
P_t(e^{zx-z^2/2})=
e^{ze^{-t}x-z^2/2}\int e^{z\sqrt{1-e^{-2t}}\,y}d\gamma(y)
=e^{ze^{-t}x-z^2e^{-2t}/2}.
$$

对 $z$ 作 $n$ 阶导数并在零处取值，高斯指数矩控制交换微分，得 $P_tH_n=e^{-nt}H_n$。由 $t^{-1}(P_tH_n-H_n)\to-nH_n$ 在 $L^2(\gamma)$ 中成立，故 $H_n\in D(A)$ 且非负生成元在对应基向量上的特征值为 $n$。

</div>

<div data-mb-solution="ch126-ex05-answer" data-mb-for="ch126-ex05">

上一题证明 $A$ 具有完备标准正交特征基，其特征值恰为非负整数 $n=0,1,\ldots$，所以

$$
\operatorname{Tr}(P_t)=\sum_{n=0}^\infty e^{-nt}=\frac1{1-e^{-t}}\sim\frac1t\quad(t\downarrow0).
$$

预解的特征值为 $(1+n)^{-1}$，截去 $0,\ldots,N$ 以外的坐标后，预解近似误差不超过 $(N+2)^{-1}$，所以紧。另一方面取 $f_\lambda=e^{\lambda x}$，Mehler 给 $P_t f_\lambda(x)=\exp(\lambda e^{-t}x+\lambda^2(1-e^{-2t})/2)$。由高斯矩母函数，$\|P_t f_\lambda\|_2^2/\|f_\lambda\|_1^2=e^{\lambda^2 e^{-2t}}$。对每个固定有限 $t>0$ 令 $\lambda\to\infty$，该比例趋于无穷，故 $\|P_t\|_{1\to2}=\infty$。若 $1\to\infty$ 有界则因 $\mu$ 为概率也必有 $1\to2$ 有界，故不具有超有界性。这说明即使紧预解和热迹的多项式量级完全成立，也不足以反向推出有限的短时 $1\to\infty$ 界。

</div>


## 第一百二十七章

[返回本章](127_spectral_profile_faber_krahn_super_poincare_truncation.md)

<div data-mb-solution="ch127-ex01-answer" data-mb-for="ch127-ex01">

若 $f$ 的非零集合测度至多 $s$，则在该集合上用 Cauchy–Schwarz 得 $\|f\|_1^2\le s\|f\|_2^2$。由超 Poincaré，

$$
(1-s\beta(r))\|f\|_2^2\le r\mathcal E(f).
$$

对非零函数除以 $r\|f\|_2^2$，再对所有这类函数取下确界，得到 $\Lambda(s)\ge(1-s\beta(r))/r$。当测试族为空时，下确界规定为 $+\infty$，同一结论依然成立。若对所有 $r>0$ 的 $\beta(r)$ 有限，给任意 $M>0$，取 $r=1/(2M)$，再使 $s\le1/(2\beta(r))$。便有 $\Lambda(s)\ge 1/(2r)=M$。因 $M$ 任意，$\Lambda(s)\to+\infty$。

</div>

<div data-mb-solution="ch127-ex02-answer" data-mb-for="ch127-ex02">

对非零形式域 $f$，$L=\|f\|_1>0$。设 $b=L/s$，$g=(|f|-b)_+$、$h=\min(|f|,b)$。由正规收缩性质，$g$ 属于形式域且 $\mathcal E(g)\le\mathcal E(f)$；Markov 不等式给 $\mu(g\ne0)\le\|f\|_1/b=s$。若 $0<\Lambda(s)<\infty$，则 $g\ne0$ 时 $\Lambda(s)\|g\|_2^2\le\mathcal E(g)\le\mathcal E(f)$，$g=0$ 时同样成立。如果 $\Lambda(s)=+\infty$ 而 $g$ 非零，则该 $g$ 有有限能量且满足支撑条件，必给一个有限 Rayleigh 商，矛盾；所以 $g=0$。

另一方面 $h^2\le b|f|$，故 $\|h\|_2^2\le L^2/s$。由 $|f|=g+h$，

$$
\|f\|_2^2\le2\|g\|_2^2+2\|h\|_2^2
\le\frac{2}{\Lambda(s)}\mathcal E(f)+\frac2s L^2.
$$

对于无穷轮廓按零倒数解释；零函数则直接满足。这个估计建立了从小集合能量回到全局超 Poincaré 的方向。

</div>

<div data-mb-solution="ch127-ex03-answer" data-mb-for="ch127-ex03">

假设 $0<r\le1$ 有 $\beta(r)\le Kr^{-\alpha}$，选 $0<s\le(2K)^{-1}$ 且 $r=(2Ks)^{1/\alpha}\le1$。则 $s\beta(r)\le1/2$，第1题给

$$
\Lambda(s)\ge\frac1{2r}=\frac12(2K)^{-1/\alpha}s^{-1/\alpha}.
$$

反之若 $\Lambda(s)\ge c s^{-1/\alpha}$ 对 $0<s\le s_0$，给 $r>0$ 令 $s=\min(s_0,(cr/2)^\alpha)$。因为 $s\le(cr/2)^\alpha$，所以 $\Lambda(s)\ge2/r$。第2题得到超 Poincaré 可取

$$
\beta(r)=2/s=2\max(s_0^{-1},(2/(cr))^\alpha)
\le2/s_0+2(2/(cr))^\alpha.
$$

当 $r\le1$，可吸收入 $C r^{-\alpha}$。取 $\alpha=d/2$，谱轮廓指数为 $-1/\alpha=-2/d$，而第123章对应的热平滑指数为 $-d/2$。这里使用的是两种不同自变量 $s$ 与 $t$，二者幂指数并不直接相等。

</div>

<div data-mb-solution="ch127-ex04-answer" data-mb-for="ch127-ex04">

若对足够小的 $r>0$ 有 $\beta(r)\le e^{C/r}$，选 $s$ 足够小而令 $r=C/\log(1/(2s))$。则 $s\beta(r)\le s e^{C/r}=1/2$，所以

$$
\Lambda(s)\ge\frac{1}{2C}\log(1/(2s)).
$$

在 $s\downarrow0$ 时，这下界可比于 $\log(1/s)$。反向假设对 $0<s\le s_0<1$ 有 $\Lambda(s)\ge c\log(1/s)$，给任意 $r>0$ 令 $s=\min(s_0,e^{-2/(cr)})$，得 $\Lambda(s)\ge2/r$ 及

$$
\beta(r)\le2/s\le2/s_0+2e^{2/(cr)}.
$$

对小 $r$，可用调整常数的方式写成 $\beta(r)\le e^{C'/r}$。若轮廓确实上下可比于 $\log(1/s)$，则其积分至少为正常数倍

$$
\int_0^{s_0}\frac{ds}{s\log(1/s)}
=\int_{\log(1/s_0)}^\infty\frac{dv}{v},
$$

其中 $v=\log(1/s)$，结果发散。这说明该充分条件不适用，而不能独自判断超有界性是否成立。

</div>

<div data-mb-solution="ch127-ex05-answer" data-mb-for="ch127-ex05">

令 $L=\|f\|_1$、$u(t)=\|P_tf\|_2^2/L^2$，谱定理给 $-u'=2\mathcal E(P_tf)/L^2$。只要 $u\ge4/s_0$，令 $s=4/u$。由于 $L^1$ 压缩，代入第2题得

$$
u\le \frac{2\mathcal E(P_tf)}{L^2\Lambda(4/u)}+\frac u2,
\quad\text{故}\quad -u'\ge\tfrac12 u\Lambda(4/u).
$$

$u$ 单调非增；若 $u(t)>4/s_0$，此前也在此范围，可由正时间 $\varepsilon$ 积起，再令 $\varepsilon\to0$，得到

$$
t/2\le\int_{u(t)}^{u(0)}\frac{dw}{w\Lambda(4/w)}
\le\int_0^{4/u(t)}\frac{dv}{v\Lambda(v)}=J(4/u(t)).
$$

在该区间导数严格负；在任意紧的正时间子区间，谱定理给出连续导数，故可对可测被积函数作单调换元，最后令起始时间趋零。若 $u(t)$ 低于阈值，则直接用阈值界。故在 $0<t<2J(s_0)$ 两种情形统一给 $u(t)\le4/J^{-1}(t/2)$。利用概率空间上的 $L^2$ 至 $L^1$ 连续嵌入，稠密延拓所得 $L^1\to L^2$ 算子与原半群一致，乘以其自伴对偶的 $L^2\to L^\infty$ 界即得 $\|P_{2t}\|_{1\to\infty}\le4/J^{-1}(t/2)$。如果小尺度 $\Lambda(s)=c s^{-1/\alpha}$，则

$$
J(s)=\frac{\alpha}{c}s^{1/\alpha},\qquad
J^{-1}(t/2)=(ct/(2\alpha))^\alpha,
$$

所以短时上界为 $4(2\alpha/(ct))^\alpha$，幂次正是 $t^{-\alpha}$。更长时间用 Markov 压缩及半群性质保持某个有限上界。

</div>

## 第一百二十八章

[返回本章](128_infinite_bernoulli_noise_super_poincare_noncompact_spectrum.md)

<div data-mb-solution="ch128-ex01-answer" data-mb-for="ch128-ex01">

对有限 $S,T$，$w_Sw_T=w_{S\triangle T}$。当 $S\ne T$ 时至少有一个独立均匀符号的期望为零，故内积为零；$S=T$ 时恒一，范数一。在任意前 $n$ 坐标的 $2^n$ 维函数空间，这给恰 $2^n$ 个独立基向量。柱函数稠密于全 $L^2$，故并集给标准正交基。

噪声中各 $\varepsilon_i$ 独立、$\mathbb E\varepsilon_i=e^{-t}$，因此 $P_tw_S=w_S\prod_{i\in S}\mathbb E\varepsilon_i=e^{-t|S|}w_S$。生成元为 $Aw_S=|S|w_S$。翻转第 $i$ 个符号使 $w_S$ 在 $i\in S$ 时变号，否则不变。因此 $D_i w_S=\mathbf1_{i\in S}w_S$。由 Parseval 再交换非负求和，

$$
\sum_{i\ge1}\|D_if\|_2^2
=\sum_{i\ge1}\sum_{S:i\in S}|\widehat f(S)|^2
=\sum_S |S||\widehat f(S)|^2=\mathcal E(f).
$$

去掉 $S=\varnothing$ 的常数项后，每个权至少一，故 $\mathcal E(f)\ge\operatorname{Var}f$。单坐标 $x_i=w_{\{i\}}$ 的方差及能量均为一，所以最佳谱隙恰为一。

</div>

<div data-mb-solution="ch128-ex02-answer" data-mb-for="ch128-ex02">

二点函数值 $u,v$，$m=(u^2+v^2)/2$。若 $u=v$，熵与能量均为零（包含 $m=0$ 情形）。否则 $\log q\le q-1$ 给

$$
\operatorname{Ent}(f^2)=\tfrac12\sum_{z\in\{u,v\}}z^2\log(z^2/m)
\le\frac{\mathbb E f^4-m^2}{m}
=\frac{(u^2-v^2)^2}{2(u^2+v^2)}
\le(u-v)^2.
$$

这包含有零值的情形（按连续约定）。二点形式能量 $\mathcal E(f)=(u-v)^2/4$，故常数四有效。

对两个乘积因子，以 $h(y)=\|F(\cdot,y)\|_{L^2(\mu_1)}$，展开熵的积分定义得到

$$
\operatorname{Ent}(F^2)
=\int\operatorname{Ent}_{\mu_1}(F(\cdot,y)^2)d\mu_2+\operatorname{Ent}_{\mu_2}(h^2).
$$

因 Hilbert 范数反三角不等式，$|h(y)-h(y^{(i)})|^2\le\int |F(x,y)-F(x,y^{(i)})|^2d\mu_1$，所以 $\mathcal E_{\mu_2}(h)$ 受第二组坐标的 $F$ 能量控制；第一项逐 $y$ 使用第一组能量。于是若两因子均有常数四，合并仍为常数四，由二点情况归纳证任意有限维。

无限维时取柱条件期望 $f_n$，其 Walsh 展开只保留前 $n$ 坐标内的项，故 $f_n\to f$ 且 $\mathcal E(f_n)\to\mathcal E(f)$，$L^2$ 收敛后可择 a.e. 收敛子列。$q\log q\ge-1/e$ 保证 Fatou 应用于熵的第一积分项，第二项因 $L^2$ 范数收敛而连续，得到 $\operatorname{Ent}(f^2)\le\liminf\operatorname{Ent}(f_n^2)\le4\mathcal E(f)$。

</div>

<div data-mb-solution="ch128-ex03-answer" data-mb-for="ch128-ex03">

对非零 $f$，$u=\|f\|_2^2/\|f\|_1^2\ge1$。用第124章已证熵下界及本章 LSI，$\mathcal E(f)\ge\frac14\|f\|_2^2\log u$，因此 $\beta_*(r)\le\sup_{u\ge1}u(1-r\log u/4)$。对 $0<r\le4$，驻点 $u_*=\exp(4/r-1)$ 在允许区域内；二阶导数 $-r/(4u)$ 为负，所以最大值为 $(r/4)e^{4/r-1}$。当 $r\ge4$，函数在 $u\ge1$ 非增，最大值为一。

对柱集指标 $f_n$，$\|f_n\|_1=2^{-n}$、$\|f_n\|_2^2=2^{-n}$。翻转前 $n$ 个坐标之一，仅当剩余 $n-1$ 个都为正时才使指标差的绝对值为一；该事件概率 $2^{-(n-1)}$。因此每项 $\|D_i f_n\|_2^2=2^{-n-1}$，总能量 $n2^{-n-1}$。超 Poincaré 最优系数测试得

$$
\beta_*(r)\ge
(2^{-n}-rn2^{-n-1})/2^{-2n}
=2^n(1-rn/2).
$$

取 $n=\lfloor1/r\rfloor$、$0<r\le1$，则 $1-rn/2\ge1/2$，$\beta_*(r)\ge 2^{\lfloor1/r\rfloor-1}$。于是 $\log\beta_*(r)\ge(1/r-2)\log2$，和上界合并得当 $r$ 足够小时，上下为正常数倍 $1/r$。

</div>

<div data-mb-solution="ch128-ex04-answer" data-mb-for="ch128-ex04">

小支撑 $\mu(f\ne0)\le s$ 给 $\|f\|_1^2\le s\|f\|_2^2$，因此 $u\ge 1/s$；由第2题 LSI 和熵下界，

$$
\frac{\mathcal E(f)}{\|f\|_2^2}\ge\tfrac14\log u\ge\tfrac14\log(1/s).
$$

取下确界得下界。再取 $n=\lceil\log_2(1/s)\rceil$，柱集测度 $2^{-n}\le s$，其指标能量与平方范数之比为 $n/2$（第3题），故 $\Lambda(s)\le\tfrac12\lceil\log_2(1/s)\rceil$。当 $s$ 小时这显示 $\Lambda(s)$ 双侧可比于 $\log(1/s)$。因此

$$
\int_0^{s_0}\frac{ds}{s\Lambda(s)}
\gtrsim\int_0^{s_0}\frac{ds}{s\log(1/s)}=\infty
$$

对足够小 $s_0>0$ 成立（换元 $v=\log(1/s)$）。上一章的积分充分条件并未被满足，不能从中推出超有界性。

</div>

<div data-mb-solution="ch128-ex05-answer" data-mb-for="ch128-ex05">

有限 $n$ 时，第 $i$ 坐标的转移概率为 $(1+e^{-t}x_i y_i)/2$，相对于均匀概率测度的密度为 $(1+e^{-t}x_i y_i)$。独立性给全密度为这些因子之积，最大值 $(1+e^{-t})^n$ 在 $x=y$ 达到。任何输入 $f$，积分绝对值至多最大密度乘 $\|f\|_1$；取 $f$ 为某个点的指标除以其测度 $2^{-n}$，则其 $L^1$ 范数一、输出在该点达到最大密度。因此有限维算子范数恰为 $(1+e^{-t})^n$。

无限维取 $2^n\mathbf1_{B_n}$，范数一且输出在正测度柱集 $B_n$ 上等于有限维的同一最大值。固定 $t>0$ 有 $e^{-t}>0$，放大 $n$ 使该值无界，故 $L^1\to L^\infty$ 范数无穷。

最后 $x_i$ 两两标准正交，均为特征值一的特征函数。预解在它们上的像为 $x_i/2$，任意两者距离 $\sqrt2/2$，不能选收敛子列，故非紧。对于正算子 $P_t$，其迹（允许无穷）至少为任意有限正交组中对角元素之和；取前 $n$ 个 $x_i$，该和为 $ne^{-t}$，故迹无穷。也就是说，有限超 Poincaré 常数与有限谱重数并不是同一性质。

</div>


## 第一百二十九章

[返回本章](129_weighted_bernoulli_noise_compactness_heat_product.md)

<div data-mb-solution="ch129-ex01-answer" data-mb-for="ch129-ex01">

对有限 $S$，加权坐标噪声的独立性给

$$
P_t w_S(x)=w_S(x)\prod_{i\in S}\mathbb E\varepsilon_i
=e^{-t\sum_{i\in S}a_i}w_S(x).
$$

因此 $Aw_S=\lambda_Sw_S$，而 $D_iw_S=\mathbf1_{i\in S}w_S$。由 Parseval 和交换非负级数，

$$
\sum_{i\ge1}a_i\|D_if\|_2^2
=\sum_S\left(\sum_{i\in S}a_i\right)|\widehat f(S)|^2=\mathcal E(f).
$$

对非空 $S$，$\lambda_S\ge a_*=\inf_i a_i$，所以 $\mathcal E(f)\ge a_*\operatorname{Var}f$。反向取单坐标 $w_{\{i\}}$，方差为一、能量为 $a_i$；最优谱隙不能大于每个 $a_i$，因而恰为 $a_*$。若 $a_*>0$，同样能量比较给 $\mathcal E(f)\ge a_*\sum_i\|D_i f\|_2^2$，所以加权形式域包含在非加权形式域中。第128章的维数无关不等式给 $\operatorname{Ent}(f^2)\le4\sum_i\|D_i f\|_2^2\le4\mathcal E(f)/a_*$，完成所述结论。

</div>

<div data-mb-solution="ch129-ex02-answer" data-mb-for="ch129-ex02">

若 $a_i\to\infty$，任给 $R<\infty$，集合 $I_R=\{i:a_i\le R\}$ 有限。若 $\lambda_S\le R$，所有 $i\in S$ 满足 $a_i\le R$，故 $S\subset I_R$；最多有 $2^{|I_R|}$ 个子集。所以谱投影保留 $\lambda_S\le R$ 为有限秩。预解的剩余尾部范数至多 $(1+R)^{-1}$，固定 $t>0$ 的热算子尾部范数至多 $e^{-tR}$，均趋零，因此两者是有限秩算子的范数极限，紧。

若 $a_i$ 不趋于无穷，取不同索引 $i_k$ 和有限 $R$ 使 $a_{i_k}\le R$。正交单坐标 $w_{\{i_k\}}$ 经预解变成 $(1+a_{i_k})^{-1}w_{\{i_k\}}$，像两两正交且范数至少 $(1+R)^{-1}$，像序列任意两项距离至少 $\sqrt2/(1+R)$。故没有收敛子列，预解非紧。经 $P_t$ 的像类似，范数至少 $e^{-tR}$。因此每个正时间热算子也非紧，完成两个充要条件的证明。

</div>

<div data-mb-solution="ch129-ex03-answer" data-mb-for="ch129-ex03">

$P_t$ 正自伴，在 Walsh 基的对角谱值为 $e^{-t\lambda_S}$，故迹允许无穷地等于 $\sum_{S\text{ 有限}}e^{-t\lambda_S}$。限制到前 $n$ 个指标，所有 $2^n$ 个子集各贡献所选坐标指数项的乘积，展开二项式乘积得到

$$
Z_n(t)=\sum_{S\subset\{1,\ldots,n\}}e^{-t\sum_{i\in S}a_i}
=\prod_{i=1}^n(1+e^{-ta_i}).
$$

每个有限子集最终在某个前缀中出现，非负求和的单调性给 $Z(t)=\lim_n Z_n(t)$。令 $x_i=e^{-ta_i}\in(0,1)$，由 $1/(1+x)$ 的积分界得 $x_i/2\le\log(1+x_i)\le x_i$。因此 $\log Z_n(t)=\sum_{i\le n}\log(1+x_i)$ 有界当且仅当 $\sum_i x_i$ 有限；取极限即得所需指数求和充要条件。

</div>

<div data-mb-solution="ch129-ex04-answer" data-mb-for="ch129-ex04">

有限 $n$ 坐标噪声独立，二点转移概率从 $x_i$ 到 $y_i$ 为 $(1+e^{-ta_i}x_i y_i)/2$，相对于均匀概率测度的密度为倍数 $1+e^{-ta_i}x_i y_i$，积密度为 $\prod_{i\le n}(1+e^{-ta_i}x_i y_i)$。最大值在 $x=y$ 取得，等于 $Z_n(t)$。故算子范数至多 $Z_n(t)$，而以某单点的指标除以其测度作输入，恰在该点达到此值，故范数等于 $Z_n(t)$。

无限维取归一化柱集指标 $2^n\mathbf1_{\{x_1=\cdots=x_n=1\}}$，其 $L^1$ 范数一，输出在这一正测度集合上达到 $Z_n(t)$，所以 $B(t)\ge\sup_nZ_n(t)=Z(t)$。若该值无穷，结论成立。若有限，则任意柱函数由足够大的有限前缀可知 $\|P_t f\|_\infty\le Z(t)\|f\|_1$。柱函数在 $L^1$ 中稠密，且 $L^\infty$ 完备，故该界给从全 $L^1$ 到 $L^\infty$ 的延拓，范数不超过 $Z(t)$。延拓在 $L^1$ 中与 Markov 收缩算子一致，因为概率空间上 $L^\infty$ 收敛蕴涵 $L^1$ 收敛，所以这个上界对真实 $P_t$ 成立。与下界结合得 $B(t)=Z(t)$。

</div>

<div data-mb-solution="ch129-ex05-answer" data-mb-for="ch129-ex05">

对于 $a_i=i^\gamma$、$\gamma>0$，速率趋于无穷，故预解紧。对任意 $t>0$，$e^{-ti^\gamma}$ 由单调积分比较和换元 $u=tx^\gamma$ 知级数收敛，所以所有正时间热迹及 $B(t)$ 有限。

对于 $a_i=\log(i+1)$，同样趋于无穷而预解紧；指数和为 $\sum(i+1)^{-t}$，恰在 $t>1$ 收敛（$t=1$ 为调和型发散）。所以仅 $t>1$ 的热迹及平滑范数有限，不满足任意正时间超有界性。

对于 $a_i=\log\log(i+e^e)$，速率趋于无穷而预解紧，但 $\sum_i(\log(i+e^e))^{-t}$ 对所有 $t>0$ 发散：因为固定 $t$ 时 $t\log\log(i+e^e)\le\frac12\log i$ 对大 $i$ 成立，项至少 $i^{-1/2}$。故没有任何有限正时间的超有界性或有限热迹。

三个例子都具有严格正的速率下确界，按第1题都满足对数 Sobolev，因此都满足指数型超 Poincaré。尽管这一共同性质成立，实际的平滑时间范围彼此不同，说明 LSI 不能独自区分它们。

</div>

## 第一百三十章

[返回本章](130_weighted_bernoulli_spectral_count_exponential_tilt.md)

<div data-mb-solution="ch130-ex01-answer" data-mb-for="ch130-ex01">

令 $\kappa=1/\gamma$、$h=t^\kappa$、$F(x)=\log(1+e^{-x^\gamma})$。有 $t i^\gamma=(hi)^\gamma$，所以 $h\log Z(t)=h\sum_iF(hi)$。因 $F$ 连续非增可积，右矩形和夹在 $\int_h^\infty F$ 与 $\int_0^\infty F$ 之间。$h\to0$ 后两端同趋 $C_\gamma=\int_0^\infty F$，得到 $\log Z(t)\sim C_\gamma t^{-\kappa}$。

换 $u=x^\gamma$ 后，$C_\gamma=\kappa\int_0^\infty u^{\kappa-1}\log(1+e^{-u})du$。对正 $u$，展开对数交错级数，且

$$
\sum_{k\ge1}\frac{\kappa}{k}\int_0^\infty u^{\kappa-1}e^{-ku}du
=\Gamma(1+\kappa)\sum_{k\ge1} k^{-1-\kappa}<\infty .
$$

故逐项积分由绝对可和保证。得到

$$
C_\gamma=\Gamma(1+\kappa)\sum_{k\ge1}(-1)^{k-1}k^{-1-\kappa}
=\Gamma(1+\kappa)(1-2^{-\kappa})\zeta(1+\kappa).
$$

最后一步从 $\sum k^{-1-\kappa}$ 减去两次偶数项即可。积分和级数常数均严格正。

</div>

<div data-mb-solution="ch130-ex02-answer" data-mb-for="ch130-ex02">

各能量不超过 $E$ 的状态在热迹中贡献 $e^{-t\lambda_S}\ge e^{-tE}$，故 $N(E)e^{-tE}\le Z(t)$。由此 $\log N(E)\le tE+\log Z(t)$。当 $E$ 大而选 $t=(\kappa C_\gamma/E)^{1/(\kappa+1)}$ 时，该 $t\to0$，它使近似上界中的导数 $E-\kappa C_\gamma t^{-\kappa-1}$ 恰为零；近似函数二阶导数为正，故唯一极小。

记 $\rho=\kappa/(\kappa+1)$、$C=C_\gamma$。代入 $t$ 后有

$$
tE=(\kappa C)^{1/(\kappa+1)}E^\rho,\quad
Ct^{-\kappa}=C^{1/(\kappa+1)}\kappa^{-\rho}E^\rho.
$$

二者相加为 $(1+\kappa)C^{1/(\kappa+1)}\kappa^{-\rho}E^\rho$。第1题的 $\log Z(t)$ 渐近传递到所选 $t$，故 $\limsup\log N(E)/E^\rho$ 不超过上述系数。

</div>

<div data-mb-solution="ch130-ex03-answer" data-mb-for="ch130-ex03">

以 $Z(t)$ 归一化 $\mathbb P_t(S)=e^{-t\lambda_S}/Z(t)$。对前 $n$ 个坐标指定包含配置 $\xi_i\in\{0,1\}$，其概率为

$$
\frac{\prod_{i\le n}e^{-t i^\gamma\xi_i}\ \prod_{i>n}(1+e^{-t i^\gamma})}
{\prod_{i\ge1}(1+e^{-t i^\gamma})}
=\prod_{i\le n}\frac{e^{-t i^\gamma\xi_i}}{1+e^{-t i^\gamma}}.
$$

这证明有限前缀中每个坐标独立，成功概率 $q_i=1/(1+e^{t i^\gamma})$，从而整个序列独立。$\sum_i i^{2\gamma}e^{-t i^\gamma}$、$\sum_i i^\gamma e^{-t i^\gamma}$ 都收敛，故部分能量和在 $L^2$ 中收敛（尾二阶矩等于尾方差及尾均值平方之和，都趋零）。均值和方差得

$$
m(t)=\sum_i i^\gamma q_i,\qquad v(t)=\sum_i i^{2\gamma}q_i(1-q_i).
$$

令 $h=t^\kappa$，可知 $t^{1+\kappa}m(t)$、$t^{2+\kappa}v(t)$ 分别为函数 $x^\gamma/(1+e^{x^\gamma})$、$x^{2\gamma}e^{x^\gamma}/(1+e^{x^\gamma})^2$ 的 Riemann 和。它们连续，尾部分别由最终单调的 $x^\gamma e^{-x^\gamma}$、$x^{2\gamma}e^{-x^\gamma}$ 支配且可积。先截到紧区间再用尾积分一致估计，证明 Riemann 和趋有限积分。第一积分由 $-\kappa xF'(x)$ 表示，分部积分且 $xF(x)$ 两端趋零，得 $\kappa\int F=\kappa C_\gamma$；第二积分有限。故

$$
m(t)\sim\kappa C_\gamma t^{-\kappa-1},\qquad v(t)=O(t^{-\kappa-2}),
\quad v(t)/m(t)^2=O(t^\kappa)\to0.
$$

</div>

<div data-mb-solution="ch130-ex04-answer" data-mb-for="ch130-ex04">

固定 $0<\delta<1/2$，令 $C=C_\gamma$、$\rho=\kappa/(\kappa+1)$，并取

$$
t=\left(\frac{\kappa C}{(1-\delta)E}\right)^{1/(\kappa+1)}.
$$

由第3题 $m(t)\sim(1-\delta)E$，$v(t)/E^2=O(E^{-\rho})$。对大 $E$，均值距离区间 $[(1-2\delta)E,E]$ 的两端至少 $\delta E/2$，因此 Chebyshev 给事件概率 $P_E\ge1-4v(t)/(\delta E)^2\to1$。

由指数倾斜定义，$\mathbb E_t[e^{tX_t}\mathbf1_{\{X_t\le E\}}]=N(E)/Z(t)$。在上述事件上指数至少 $e^{t(1-2\delta)E}$，所以

$$
\log N(E)\ge\log Z(t)+(1-2\delta)tE+\log P_E.
$$

除以 $E^\rho$，由第1题的热迹渐近、$P_E\to1$，下极限至少

$$
C^{1/(\kappa+1)}
\left(\left(\frac{1-\delta}{\kappa}\right)^\rho
+(1-2\delta)\left(\frac{\kappa}{1-\delta}\right)^{1/(\kappa+1)}\right).
$$

这是对每个固定 $\delta$ 成立，故令 $\delta\downarrow0$，右侧趋 $C^{1/(\kappa+1)}[\kappa^{-\rho}+\kappa^{1/(\kappa+1)}]=(1+\kappa)C^{1/(\kappa+1)}\kappa^{-\rho}$。与第2题的上极限一致，证明 $\log N(E)$ 的精确主项。

</div>

<div data-mb-solution="ch130-ex05-answer" data-mb-for="ch130-ex05">

当 $\gamma=1$，每个有限子集 $S$ 的能量是其成员（互异正整数）之和，故能量 $n$ 的重数恰为 $n$ 的互异正整数分拆数；$n=0$ 的重数一来自空集。$N(E)$ 是所有 $n\le E$ 的这些重数相加，不是某一个固定能量的重数。

此时 $\kappa=1$，第1题给 $C_1=\Gamma(2)(1-2^{-1})\zeta(2)=\pi^2/12$，其中使用 $\zeta(2)=\pi^2/6$。第4题渐近的系数为 $2\sqrt{C_1}=\pi/\sqrt3$，故

$$
\log N(E)\sim\frac{\pi}{\sqrt3}\sqrt E.
$$

由上一章 $B(t)=Z(t)$，另得 $\log B(t)\sim\pi^2/(12t)$。这里仅说明 $\log N(E)/\sqrt E$ 趋于指定系数；不能由此直接声称 $N(E)\sim\exp(\pi\sqrt{E/3})$（可能存在多项式等次主项），也未证明单个整数 $n$ 的互异部件分拆数具有某个特定相对渐近。要取得后者，还需更细的局部能量计数。

</div>


## 第一百三十一章

[返回本章](131_weighted_bernoulli_tilt_cumulants_central_limit.md)

<div data-mb-solution="ch131-ex01-answer" data-mb-for="ch131-ex01">

令 $h=t^\kappa$、$p_i=(1+e^{ti^\gamma})^{-1}$，由独立性

$$
t^{\kappa+2}V_t=h\sum_{i\ge1}
\frac{(hi)^{2\gamma}e^{(hi)^\gamma}}{(1+e^{(hi)^\gamma})^2}.
$$

被采样函数非负连续可积，尾由最终单调递减且可积的 $x^{2\gamma}e^{-x^\gamma}$ 控制，故 Riemann 和趋向对应全半轴积分。写 $P(x)=(1+e^{x^\gamma})^{-1}$，则 $P'=-\gamma x^{\gamma-1}P(1-P)$，所以积分为

$$
\begin{aligned}
\int_0^\infty x^{2\gamma}P(1-P)dx
&=-\kappa\int_0^\infty x^{\gamma+1} P'(x)dx\\
&=\kappa(\gamma+1)\int_0^\infty x^\gamma P(x)dx\\
&=\kappa(\kappa+1)C .
\end{aligned}
$$

边界项 $x^{\gamma+1}P(x)$ 在零点附近和无穷远均消失。最后用了第130章由 $[\log(1+e^{-x^\gamma})]'=-\gamma x^{\gamma-1}P(x)$ 分部积分给出的 $\int x^\gamma P(x)dx=\kappa C$。故 $V_t\sim\kappa(\kappa+1)C t^{-\kappa-2}$。

独立指示变量的三阶绝对中心矩为 $i^{3\gamma}[p_i(1-p_i)^3+(1-p_i)p_i^3]$，括号等于 $p_i(1-p_i)((1-p_i)^2+p_i^2)\le p_i$。因此三阶总和至多

$$
\sum_i i^{3\gamma}p_i=t^{-3-\kappa}
\left[h\sum_i\frac{(hi)^{3\gamma}}{1+e^{(hi)^\gamma}}\right].
$$

括号由同样的可积 Riemann 和方法趋向有限值，于是总和为 $O(t^{-\kappa-3})$。这与已知方差给出标准化三阶矩总和 $O(t^{\kappa/2})$。

</div>

<div data-mb-solution="ch131-ex02-answer" data-mb-for="ch131-ex02">

令 $Y_{i,t}=i^\gamma(\xi_i-p_i)/\sqrt{V_t}$。各项中心且独立，方差总和为一，因此部分中心和在 $L^2$ 收敛；极限是标准化的总能量（对每个固定 $t$，原能量和在 $L^2$ 也收敛）。由第1题，$L_t=\sum_i\mathbb E|Y_{i,t}|^3=O(t^{\kappa/2})\to0$。

固定实 $u$，对 $e^{iuY_{i,t}}$ 使用三阶余项估计和零均值，

$$
\mathbb E e^{iuY_{i,t}}=1+d_i,\qquad
d_i=-\tfrac12u^2\mathbb E Y_{i,t}^2+r_i,\qquad
|r_i|\le |u|^3\mathbb E|Y_{i,t}|^3/6.
$$

所以 $\sum_i d_i\to-u^2/2$，$\sum|d_i|\le u^2/2+|u|^3L_t/6$ 一致有界。由 Hölder 对每项有 $\mathbb E Y_{i,t}^2\le(\mathbb E|Y_{i,t}|^3)^{2/3}$，故 $\sup_i|d_i|\to0$。充分小 $t$ 时模长全小于 $1/2$，对邻近 1 的对数有 $|\log(1+d_i)-d_i|\le C|d_i|^2$，总余项不超过

$$
C\sup_i |d_i|\sum_i|d_i|\longrightarrow0.
$$

对每个固定 $t$，部分和的特征函数是有限乘积（独立性），而 $L^2$ 收敛保证对应的特征函数有极限，例如用 $|e^{iuY}-e^{iuY'}|\le|u|\,|Y-Y'|$。上述绝对可求和对数展开说明无穷乘积为 $\exp(\sum_i\log(1+d_i))$，其极限为 $e^{-u^2/2}$。由 Lévy 连续性定理，$Y_t\Rightarrow N(0,1)$；由第1题，$\sqrt{V_t}$ 可用 $\sqrt{\kappa(\kappa+1)C t^{-\kappa-2}}$ 替换，因其比值趋于一（Slutsky 定理）。

</div>

<div data-mb-solution="ch131-ex03-answer" data-mb-for="ch131-ex03">

令速度 $v_t=t^{-\kappa}$、缩放能量 $W_t=t^{\kappa+1}X_t$，所以 $v_tW_t=tX_t$。指数倾斜定义直接给

$$
\mathbb E_t e^{v_tu W_t}=
\frac{Z((1-u)t)}{Z(t)}
$$

对 $u<1$，而 $u\ge1$ 时分子对无穷多个单点集合的权重求和已发散。由第130章的热迹主项，对 $u<1$，

$$
\lim v_t^{-1}\log \mathbb E_t e^{v_tuW_t}
=C((1-u)^{-\kappa}-1)=\Lambda(u).
$$

当 $w>0$，最大化 $uw-\Lambda(u)$，导数等于 $w-\kappa C(1-u)^{-\kappa-1}$，而二阶导数严格负，故唯一最大点为 $u=1-r$，$r=(\kappa C/w)^{1/(\kappa+1)}$。代入后

$$
I(w)=w-rw-Cr^{-\kappa}+C
=w+C-(\kappa+1)C^{1/(\kappa+1)}\kappa^{-\kappa/(\kappa+1)}w^{\kappa/(\kappa+1)}.
$$

利用 $rw=\kappa C r^{-\kappa}$ 可直接化简。$w=0$ 时上确界为 $\sup_{u<1}C[1-(1-u)^{-\kappa}]=C$；$w<0$ 时令 $u\to-\infty$ 使 $uw\to+\infty$，得到正无穷。$w=\kappa C$ 时 $r=1,u=0$，速率恰为零。一般 $I(w)\ge0$ 因取 $u=0$ 即给 Legendre 表达式至少为零。

</div>

<div data-mb-solution="ch131-ex04-answer" data-mb-for="ch131-ex04">

固定 $w\ge0$，在 $|W_t-w|<\delta$ 中有 $uW_t\ge uw-|u|\delta$，故由 Markov 和第3题的生成函数极限，

$$
\limsup_{t\downarrow0}v_t^{-1}\log \mathbb P_t(|W_t-w|<\delta)
\le\Lambda(u)-uw+|u|\delta .
$$

任给 $\varepsilon>0$，先取 $u<1$ 使 $uw-\Lambda(u)\ge I(w)-\varepsilon$，再缩小 $\delta$ 使 $|u|\delta\le\varepsilon$，就给某个邻域的上界 $-I(w)+2\varepsilon$。对闭集 $F_0$，负能量事件为零；在 $[0,R]$ 内的闭集为紧集，由以其中各点为中心的上述邻域取有限覆盖，有限并的概率项的归一化对数上界不超过各邻域上界的最大值。所以截断事件上界至多 $-\inf_{F_0\cap[0,R]}I+2\varepsilon$（空截断时事件为零）。取 $u=1/2$，整体尾部另有 $\limsup v_t^{-1}\log\mathbb P_t(W_t\ge R)\le-R/2+\Lambda(1/2)$，当 $R$ 趋无穷时趋向负无穷。结合两事件并令 $\varepsilon\downarrow0$，得到完整闭集上界。

对于开集 $O$ 及其中任意 $w>0$，设 $r=(\kappa C/w)^{1/(\kappa+1)}$。在 $\mathbb P_{rt}$ 下 $W_t$ 均值 $t^{\kappa+1}m_{rt}\to w$，方差 $t^{2\kappa+2}V_{rt}=O(t^\kappa)\to0$，故 $|W_t-w|<\delta$ 的概率趋一。由两概率的定义，

$$
d\mathbb P_t=\frac{Z(rt)}{Z(t)}e^{(r-1)tX}\,d\mathbb P_{rt}.
$$

在小邻域上 $tX=v_tW_t$，所以

$$
\liminf v_t^{-1}\log \mathbb P_t(|W_t-w|<\delta)
\ge C(r^{-\kappa}-1)+(r-1)w-|r-1|\delta
=-I(w)-|r-1|\delta .
$$

选择小邻域在 $O$ 内，令 $\delta\downarrow0$ 得 $-I(w)$ 的下界。若 $0\in O$，单个空集状态概率为 $1/Z(t)$，提供 $-C=-I(0)$ 的下界。最后取 $O$ 中所有点下界的上确界得 $-\inf_O I$。若 $O$ 无任何非负点则该下界为负无穷，平凡成立。这个直接证明既利用变换概率集中，也处理了无界闭集的指数尾部。

</div>

<div data-mb-solution="ch131-ex05-answer" data-mb-for="ch131-ex05">

当 $\gamma=\kappa=1$，第130章 $C=\Gamma(2)(1-2^{-1})\zeta(2)=\pi^2/12$。由均值与方差渐近

$$
m_t\sim C/t^2,\qquad V_t\sim 2C/t^3.
$$

对缩放能量 $W_t=t^2X_t$ 均值趋于 $C$，方差 $\sim 2Ct$，大偏差速度为 $1/t$。一般速率公式化为 $I(w)=w+C-2\sqrt{Cw}=(\sqrt w-\sqrt C)^2$ 在 $w\ge0$，负 $w$ 处为正无穷。对于中心附近的 $w=C+\delta$，由平方根的 Taylor 展开，

$$
\sqrt{C+\delta}-\sqrt C=\delta/(2\sqrt C)+O(\delta^2),\quad
I(C+\delta)=\delta^2/(4C)+O(|\delta|^3).
$$

即 $I''(C)=1/(2C)$，与缩放能量方差的系数 $2C$ 呼应。但大偏差只在固定偏差尺度给出概率的对数率，中心极限只描述标准化变量在固定尺度区间上的弱收敛。单个整数能量所对应的标准化区间长度约 $1/\sigma_t\to0$，弱收敛不能自动控制此类缩小区间的相对概率。故若要计算精确重数，还需局部极限定理中的高频 Fourier 控制以及热迹的常数项。

</div>

## 第一百三十二章

[返回本章](132_distinct_partitions_spectral_local_limit_prefactor.md)

<div data-mb-solution="ch132-ex01-answer" data-mb-for="ch132-ex01">

在每个区间 $[a,a+t]$ 上设 $K(x)=(x-a)(a+t-x)/2$。$K(a)=K(a+t)=0$，$K'(a)=t/2$、$K'(a+t)=-t/2$、$K''=-1$。两次分部积分给

$$
\int_a^{a+t}K f''=-[K'f]_a^{a+t}+\int_a^{a+t}K''f
=\tfrac t2[f(a)+f(a+t)]-\int_a^{a+t}f.
$$

由于 $\sup|K|\le t^2/8$，求和所有区间（先有限再取极限）并利用 $f(Nt)\to0$，得

$$
\left|t\sum_{j=1}^\infty f(tj)+\tfrac t2 f(0)-\int_0^\infty f\right|
\le \frac{t^2}8\int_0^\infty |f''(x)|dx .
$$

对 $f=\log(1+e^{-x})$，积分为 $C$，零处值 $\log2$，二阶导可积且采样和收敛，因此 $\log Z=C/t-(\log2)/2+O(t)$。

对 $f_1=x/(1+e^x)$，$f_1(0)=0$、积分 $C$，其二阶导及尾均为多项式乘指数衰减，故 $t\sum_j f_1(tj)=C+O(t^2)$，而 $m_t=t^{-1}\sum_j f_1(tj)=C t^{-2}+O(1)$。对 $f_2=x^2e^x/(1+e^x)^2$，同理零处值零、积分 $2C$（第131章），得 $t\sum_j f_2(tj)=2C+O(t^2)$，并有 $V_t=t^{-2}\sum_j f_2(tj)=2C t^{-3}+O(t^{-1})$。所有这些误差均由各自的梯形求积公式推出，不是形式微分另一误差项。

</div>

<div data-mb-solution="ch132-ex02-answer" data-mb-for="ch132-ex02">

独立 Bernoulli 给 $\phi_t(\theta)=\prod_{j\ge1}(1-p_j+p_je^{ij\theta})$。对单因子，

$$
|1-p+p e^{ij\theta}|^2=1-4p(1-p)\sin^2(j\theta/2)
\le e^{-4p(1-p)\sin^2(j\theta/2)}.
$$

取平方根并相乘，$L=\lfloor1/t\rfloor$，当 $j\le L$ 时 $tj\in[0,1]$ 所以 $p_j(1-p_j)$ 有固定正下界，得到

$$
|\phi_t(\theta)|\le e^{-c_0\sum_{j=1}^L\sin^2(j\theta/2)}.
$$

若 $|\theta|\le1/L$，利用 $|\sin(j\theta/2)|\ge j|\theta|/\pi$ 得和至少为 $cL^3\theta^2$。若 $1/L<|\theta|\le 8\pi/L$，$L$ 充分大时 $q=\lfloor1/|\theta|\rfloor\ge 1/(2|\theta|)$ 且 $q\le L$，只取前 $q$ 项同样使用小角正弦界，得到 $\sum_{j\le q}\sin^2(j\theta/2)\ge c\theta^2q^3\ge c'/|\theta|\ge c'L/(8\pi)$。若 $8\pi/L<|\theta|\le\pi$，则有限等比级数给

$$
\left|\sum_{j=1}^L e^{ij\theta}\right|\le\frac1{|\sin(\theta/2)|}
\le\frac\pi{|\theta|}\le L/8 .
$$

故 $\sum \sin^2(j\theta/2)=L/2-\frac12\operatorname{Re}\sum e^{ij\theta}\ge7L/16$。合并得到统一下界 $c_1\min(L,L^3\theta^2)$，从而 $\phi_t$ 的模长不超过 $e^{-c\min(L,L^3\theta^2)}$。所有频率均已控制，没有留下整数格的其他峰未估计。

</div>

<div data-mb-solution="ch132-ex03-answer" data-mb-for="ch132-ex03">

令 $\sigma_t=\sqrt{V_t}$、$\psi_t(u)=e^{-iu m_t/\sigma_t}\phi_t(u/\sigma_t)$。第131章特征函数证明给对每个固定 $u$ 收敛到 $e^{-u^2/2}$。第1题给 $\sigma_t^2\sim2Ct^{-3}$，$L=\lfloor1/t\rfloor\sim t^{-1}$，所以 $L^3/\sigma_t^2\to1/(2C)$、$\sigma_t/L\to\infty$。第2题在中心区间 $|u|\le\sigma_t/L$ 给

$$
|\psi_t(u)|\le e^{-cL^3u^2/\sigma_t^2}\le e^{-c' u^2}.
$$

于是 $\mathbf1_{\{|u|\le\sigma_t/L\}}\psi_t(u)$ 逐点收敛，且差值由 $e^{-c'u^2}+e^{-u^2/2}$ 支配，可用支配收敛得其与 $e^{-u^2/2}$ 的 $L^1$ 差趋零。外围 $\sigma_t/L<|u|\le\pi\sigma_t$ 的模长至多 $e^{-cL}$，其整个积分至多 $2\pi\sigma_t e^{-cL}\to0$，因为 $\sigma_t$ 仅以幂次增长。合并中心及外围，

$$
\|\mathbf1_{\{|u|\le\pi\sigma_t\}}\psi_t(u)-e^{-u^2/2}\|_{L^1(\mathbb R)}
\longrightarrow0.
$$

这一步需要外围指数衰减和中心的统一高斯包络；仅由逐点特征函数收敛并不能推出这个积分结论。

</div>

<div data-mb-solution="ch132-ex04-answer" data-mb-for="ch132-ex04">

$X_t$ 是整数值随机变量，$\phi_t(\theta)=\sum_j\mathbb P_t(X_t=j)e^{ij\theta}$ 的级数绝对收敛（概率和一），故逐项积分乘 $e^{-in\theta}$、利用正交性，得到

$$
\mathbb P_t(X_t=n)=(2\pi)^{-1}\int_{-\pi}^\pi e^{-in\theta}\phi_t(\theta)d\theta.
$$

换变量 $u=\sigma_t\theta$，利用 $\psi_t$ 定义，有

$$
\sigma_t\mathbb P_t(X_t=n)
=(2\pi)^{-1}\int_{-\pi\sigma_t}^{\pi\sigma_t}
e^{-iu(n-m_t)/\sigma_t}\psi_t(u)\,du.
$$

标准高斯的反演给

$$
(2\pi)^{-1/2}e^{-(n-m_t)^2/(2V_t)}
=(2\pi)^{-1}\int_{\mathbb R}e^{-iu(n-m_t)/\sigma_t}e^{-u^2/2}du.
$$

两式相减后，振荡因子模为一，所以不论 $n$ 取任何整数，差绝对值一律至多第3题的 $L^1$ 差除以 $2\pi$，该界趋零，证明均匀局部极限定理。若 $n=n(t)$ 且 $(n-m_t)/\sigma_t\to z\in\mathbb R$，高斯密度在该点趋于严格正值 $(2\pi)^{-1/2}e^{-z^2/2}$，所以 $\mathbb P_t(X_t=n)\sim e^{-z^2/2}/(\sqrt{2\pi}\sigma_t)$。若标准化偏差发散，密度本身趋零，均匀绝对误差不必是小相对误差。

</div>

<div data-mb-solution="ch132-ex05-answer" data-mb-for="ch132-ex05">

每个有限正整数子集的能量为其元素和，恰为互异部件分拆的表示；令和为 $n$ 的子集数为 $q(n)$。按倾斜概率把每个此类子集赋权 $e^{-tn}/Z(t)$，相加得到 $q(n)=Z(t)e^{tn}\mathbb P_t(X_t=n)$。

令 $t_n=\sqrt{C/n}$（$C=\pi^2/12$），则第1题的均值为 $m_{t_n}=n+O(1)$，标准差 $\sigma_{t_n}\sim\sqrt{2C}t_n^{-3/2}\to\infty$，所以 $(n-m_{t_n})/\sigma_{t_n}\to0$。第4题的相对渐近给

$$
\mathbb P_{t_n}(X_{t_n}=n)\sim\frac1{\sqrt{2\pi}\sigma_{t_n}}
=\frac{t_n^{3/2}}{2\sqrt{\pi C}}(1+o(1)).
$$

又有 $\log Z(t_n)=C/t_n-\frac12\log2+O(t_n)$，于是

$$
Z(t_n)e^{nt_n}\sim 2^{-1/2}e^{2\sqrt{Cn}}.
$$

乘起来，利用 $t_n^{3/2}=C^{3/4}n^{-3/4}$，

$$
q(n)\sim\frac{C^{1/4}}{2\sqrt{2\pi}}n^{-3/4}
e^{2\sqrt{Cn}}.
$$

因为 $C^{1/4}=\sqrt\pi/12^{1/4}$，有 $C^{1/4}/(2\sqrt{2\pi})=1/(4\,3^{1/4})$；而 $2\sqrt{Cn}=\pi\sqrt{n/3}$。所以最终

$$
q(n)\sim \frac{e^{\pi\sqrt{n/3}}}{4\,3^{1/4}n^{3/4}}.
$$

这是单个特征值的重数的相对渐近，与累积谱计数的对数渐近不同。前因子的 $2^{-1/2}$ 正来自热迹的常数项，不能仅保留 $C/t$ 的指数主项。

</div>


## 第一百三十三章

<div data-mb-solution="ch133-ex01-answer" data-mb-for="ch133-ex01">

因 $p_j=e^{-tj}/(1+e^{-tj})$，对指定的有限成功集合 $S$，独立性给对应有限坐标事件的概率为各成功与失败概率之积。令坐标截断指标趋于无穷，事件递减到“成功集合恰为 $S$”，且

$$
\prod_{j\notin S}(1-p_j)\prod_{j\in S}p_j
=\frac{\exp(-t\sum_{j\in S}j)}{\prod_{j\ge1}(1+e^{-tj})}.
$$

分母有限且正，因为 $\sum_j\log(1+e^{-tj})\le\sum_je^{-tj}<\infty$。另外 $\sum_jp_j<\infty$，所以成功集合几乎必然有限。固定 $X_t=n$ 时，每个允许集合概率都为 $e^{-tn}/Z(t)$，且允许集合之数有限（全部部件 $\le n$），对正整数 $n$ 非空（单部件 $n$）。归一化得到每个允许集合的条件概率相同，等于分拆总数的倒数。因此固定能量部件数分布与选择参数 $t$ 无关。

</div>

<div data-mb-solution="ch133-ex02-answer" data-mb-for="ch133-ex02">

置 $p(x)=(1+e^x)^{-1}$、$q(x)=-p'(x)$。由 $p=-\frac{d}{dx}\log(1+e^{-x})$ 得 $\int_0^\infty p=\log2=\ell$，并且 $q$ 的积分为 $p(0)=1/2$。分部积分给 $\int_0^\infty xq=\int_0^\infty p=\ell$，另有 $\int x^2q=2\int xp=2C$。由无穷远端的指数衰减及零点处相应边界值，分部积分成立。对 $p,q,xq$ 运用第132章梯形求积公式

$$
\sum_{j\ge1}h(tj)=t^{-1}\int_0^\infty h(x)dx-\tfrac12h(0)+O(t),
$$

因为这些函数二阶导数绝对可积。$p(0)=1/2,q(0)=1/4,(xq)(0)=0$，而 $\sum_j j q(tj)=t^{-1}\sum_j(tj)q(tj)$，所以

$$
\mathbb E K_t=\ell t^{-1}-\tfrac14+O(t),\qquad
\operatorname{Var}K_t=\tfrac12t^{-1}-\tfrac18+O(t),\qquad
\operatorname{Cov}(K_t,X_t)=\ell t^{-2}+O(1).
$$

独立性保证异坐标协方差为零，全部级数因指数衰减绝对收敛，且中心化尾部平方范数由尾方差和控制并趋零，故均值、方差及协方差公式适用于完整随机级数。不需要直接微分带误差的热迹展开。

</div>

<div data-mb-solution="ch133-ex03-answer" data-mb-for="ch133-ex03">

将第2题和上一章能量方差 $2Ct^{-3}+O(t^{-1})$ 代入缩放后的协方差矩阵：

$$
\begin{pmatrix}
tA_t&t^2 B_t\\
t^2 B_t&t^3 V_t
\end{pmatrix}\longrightarrow
\Sigma=\begin{pmatrix}1/2&\ell\\\ell&2C\end{pmatrix}.
$$

由 $q$ 的三个矩积分，对非零 $(u,v)$，

$$
(u,v)\Sigma(u,v)^\mathsf T
=\int_0^\infty(u+vx)^2 q(x)dx>0,
$$

其中 $q(x)>0$，非零次数不超过一次的多项式的平方在正测度集合上为正。故 $\Sigma$ 严格正定，$\det\Sigma=C-\ell^2>0$。相关系数的极限

$$
\frac{t^2 B_t}{\sqrt{(tA_t)(t^3 V_t)}}=\frac{\ell+o(1)}{\sqrt{C+o(1)}}\longrightarrow\frac{\ell}{\sqrt C}.
$$

它在 $(0,1)$ 内，故极限两个坐标不独立。

</div>

<div data-mb-solution="ch133-ex04-answer" data-mb-for="ch133-ex04">

固定 $(u,v)$，令 $W_{tj}=t^{1/2}(u+vtj)(\xi_j-p_j)$。其方差和趋于 $s^2=(u,v)\Sigma(u,v)^\mathsf T$。Bernoulli 的三阶绝对中心矩为 $p(1-p)[(1-p)^2+p^2]\le p(1-p)$。由 $q(x)\le e^{-x}$ 及 $\sum_{j\ge1}(1+(tj)^3)e^{-tj}=O(t^{-1})$，

$$
\sum_j\mathbb E|W_{tj}|^3
\le t^{3/2}\sum_j|u+vtj|^3 q(tj)=O(t^{1/2}).
$$

指数函数 Taylor 公式给 $z_{tj}:=\mathbb E e^{iW_{tj}}-1=-\mathbb E W_{tj}^2/2+r_{tj}$，余项和 $\sum_j|r_{tj}|\to0$。单项方差至多 $t\sup_{x\ge0}(u+vx)^2q(x)=O(t)$，所以 $\sup_j|z_{tj}|\to0$，同时 $\sum_j|z_{tj}|$ 有界，故模长平方之和趋于零。对足够小的 $t$，所有因子在一附近的固定解析对数分支内，应用 $\log(1+z)=z+O(|z|^2)$ 并求和得

$$
\sum_j\log(1+z_{tj})
=-\tfrac12\sum_j \mathbb E W_{tj}^2+o(1)\to-s^2/2.
$$

独立性使有限部分和的特征函数等于相应乘积；由于几乎必然只有有限次成功，且确定性中心化尾绝对可和，部分和几乎必然收敛，特征函数由有界收敛等于乘积极限。所以上式的指数就是联合特征函数的极限 $e^{-s^2/2}$。该函数为二维中心高斯的特征函数且在原点连续，应用连续性定理即得 $Y_t\Rightarrow N(0,\Sigma)$。

</div>

<div data-mb-solution="ch133-ex05-answer" data-mb-for="ch133-ex05">

对 $G\sim N(0,\Sigma)$，设 $R=G_1-\ell G_2/(2C)$，则

$$
\operatorname{Cov}(R,G_2)=\ell-\frac{\ell}{2C}(2C)=0,\qquad
\operatorname{Var}(R)=\frac12-2\frac{\ell^2}{2C}+\frac{\ell^2}{4C^2}(2C)
=\frac12-\frac{\ell^2}{2C}.
$$

由 $\det\Sigma>0$ 可知此方差 $\tau^2$ 严格正。因 $(R,G_2)$ 为线性变换后的联合高斯且协方差为零，其联合特征函数分解成两个边缘特征函数的乘积，故独立。第4题联合极限和连续映射定理给
$(R_t,t^{3/2}(X_t-m_t))\Rightarrow(R,G_2)$。然而将 $X_t=n$ 固定是单个整数事件，其概率趋零（第132章的一致局部极限定理给出全部整数点的 $O(t^{3/2})$ 概率上界）。仅凭弱收敛不能控制这些概率趋零事件的相对误差，因此不能由该结论直接得到条件分布。必须先取得二维及一维点概率在各自局部尺度下的误差控制。

</div>

## 第一百三十四章

<div data-mb-solution="ch134-ex01-answer" data-mb-for="ch134-ex01">

若 $|\varphi|\le1/L$，则各 $|\theta+j\varphi|\le\pi+1<2\pi$。函数 $\sin^2(w/2)/w^2$（零处延拓 $1/4$）在该紧区间有正最小值 $c_1$，故

$$
S_L\ge c_1\left[L(\theta+\tfrac{L+1}2\varphi)^2+\frac{L(L^2-1)}{12}\varphi^2\right].
$$

当 $L\ge2$ 时最后系数至少 $L^3/16$，同时 $L\theta^2\le2L(\theta+(L+1)\varphi/2)^2+2L^3\varphi^2$，于是右端给出所要求的下界 $c(L\theta^2+L^3\varphi^2)$。

若 $1/L<|\varphi|\le8\pi/L$ 且 $L\ge16\pi$，令 $h=\lfloor1/|\varphi|\rfloor$，则 $2\le h\le L$ 且 $h\ge(2|\varphi|)^{-1}$，前 $h$ 项的角仍在上述区间。该二次型的中心化平方项非负，余下至少 $c_1 h^3\varphi^2/16\ge c_1/(128|\varphi|)\ge c_1 L/(1024\pi)$，不依赖 $\theta$。

若 $8\pi/L<|\varphi|\le\pi$，由有限等比和及 $|\sin(\varphi/2)|\ge|\varphi|/\pi$，

$$
S_L\ge L/2-\tfrac12|\sum_{j=1}^Le^{ij\varphi}|
\ge L/2-\pi/(2|\varphi|)\ge7L/16.
$$

统一取最小正常数即得分段下界。乘上单项 Bernoulli 模长公式中前 $L$ 个权的正下界，就得到 $\Phi_t$ 在全部基本域的分段指数衰减。

</div>

<div data-mb-solution="ch134-ex02-answer" data-mb-for="ch134-ex02">

从整数向量分布出发，在两角基本域上积分 $e^{i((K_t-k)\theta+(X_t-n)\varphi)}$。每个整频指数函数在基本频域的归一化积分仅在指数为零时为一；交换期望与有界积分，得到二维反演。取 $\theta=t^{1/2}u,\varphi=t^{3/2}v$，Jacobi 行列式 $t^2$，中心化后得到

$$
t^{-2}\mathbb P(K_t=k,X_t=n)
=(2\pi)^{-2}\int e^{-i(ux_{tk}+vy_{tn})}\Psi_t(u,v)dudv,
$$

其中 $\Psi_t$ 如正文在缩放矩形外延拓为零。第133章给出逐点极限 $\Psi(u,v)=e^{-(u,v)\Sigma(u,v)^\mathsf T/2}$。在矩形内低频区 $|t^{3/2}v|\le1/L$，第1题给 $\lvert\Psi_t\rvert\le \exp(-c'(u^2+v^2))$，因为 $Lt$ 及 $L^3t^3$ 具有正下界。该区最终包含每个固定点，零延拓后用支配收敛得到向 $\Psi$ 的 $L^1$ 收敛。剩余区面积至多 $4\pi^2t^{-2}$、模长不超过 $e^{-cL}$，其积分趋零。由高斯反演，再将两个积分相减，

$$
\sup_{k,n}\big|t^{-2}\mathbb P(K_t=k,X_t=n)-g_\Sigma(x_{tk},y_{tn})\big|
\le(2\pi)^{-2}\|\Psi_t-\Psi\|_1\to0 .
$$

指数因子的模恒为一，故右端与整数目标无关，因此是所需一致结论。

</div>

<div data-mb-solution="ch134-ex03-answer" data-mb-for="ch134-ex03">

取 $t=t_n=\sqrt{C/n}$，则 $t^{3/2}(n-m_t)\to0$。第132章能量的整数局部极限和 $t^3 V_t\to2C$ 给 $t^{-3/2}\mathbb P(X_t=n)\to g_{2C}(0)=(4\pi C)^{-1/2}>0$。第133章给条件均匀性，所以

$$
t^{-1/2}\mathbb P(\mathsf K_n=k)
=\frac{t^{-2}\mathbb P(K_t=k,X_t=n)}{t^{-3/2}\mathbb P(X_t=n)} .
$$

分子由第2题一致近似 $g_\Sigma(x_{tk},y_{tn})$，分母趋于正常数。联合高斯回归残差独立于第二坐标，故
$g_\Sigma(x,y)=g_{2C}(y)g_{\tau^2}(x-\ell y/(2C))$。高斯密度及其一阶导数有界，因此随 $y_{tn}\to0$，上述商一致趋近 $g_{\tau^2}(x_{tk})$。更明确地，对 $k$ 取上确界后，误差可由分子一致误差除以分母正下界、分母误差乘以有界密度、以及密度在第二坐标的统一连续误差之和控制，三项均趋于零。

</div>

<div data-mb-solution="ch134-ex04-answer" data-mb-for="ch134-ex04">

设 $x_{tk}=t^{1/2}(k-k_t)$。任取有限 $a<b$，区间 $[a,b]$ 内共有 $O(t^{-1/2})$ 个归一化网格点。从第3题，其每个概率等于 $t^{1/2}(g_{\tau^2}(x_{tk})+o(1))$，误差统一，故求和的误差总量为 $o(1)$。主项是步长 $t^{1/2}$ 的 Riemann 和，趋于 $\int_a^b g_{\tau^2}(x)dx$。取 $[a,b]=[-A,A]$ 并令 $A$ 增大，高斯区间概率趋一，说明归一化后的概率测度族紧。对于任一有限 $x$，在 $[-A,x]$ 上用区间收敛、再将左尾控制得任意小，即证分布函数收敛至 $N(0,\tau^2)$ 的分布函数。因此

$$
t_n^{1/2}(\mathsf K_n-k_{t_n})\Rightarrow N(0,\tau^2).
$$

因为 $k_t=\ell/t+O(1)$，且 $t_n^{1/2}=C^{1/4} n^{-1/4}$，替换中心并除以 $C^{1/4}$ 给

$$
\frac{\mathsf K_n-(\ell/\sqrt C)\sqrt n}{n^{1/4}}
\Rightarrow N(0,\tau^2/\sqrt C),\qquad
\tau^2=\frac12-\frac{\ell^2}{2C}.
$$

这里在有界窗口累积误差后用质量紧性控制其余区域的概率质量；不可直接对全体格点求和一致的局部误差界。弱收敛也不自动保证条件模型的二阶矩收敛。

</div>

<div data-mb-solution="ch134-ex05-answer" data-mb-for="ch134-ex05">

固定 $A<\infty$，只考虑 $|t_n^{1/2}(k-\ell/t_n)|\le A$。由第3题及中心替换，局部概率等于 $t_n^{1/2}(g_{\tau^2}(t_n^{1/2}(k-\ell/t_n))+o(1))$，误差统一。高斯密度在 $[-A,A]$ 上有正常数下界，所以可将括号写为该密度乘 $1+o(1)$，相对误差也统一。又 $Q(n,k)=Q(n)\mathbb P(\mathsf K_n=k)$，第132章

$$
Q(n)\sim\frac{e^{\pi\sqrt{n/3}}}{4\,3^{1/4}n^{3/4}},
\qquad t_n^{1/2}=C^{1/4}n^{-1/4}.
$$

两式相乘得

$$
Q(n,k)=\frac{C^{1/4}e^{\pi\sqrt{n/3}}}{4\,3^{1/4}n}\,
g_{\tau^2}\left(C^{1/4}n^{-1/4}(k-(\ell/\sqrt C)\sqrt n)\right)(1+o(1)).
$$

当允许窗口随 $n$ 无界增大时，密度的统一正下界可能消失，一致绝对局部误差无法独自确保一致相对误差。所以此式只在固定归一化中心窗口内声明统一相对渐近，远离中心窗的分拆数需要另外估计。

</div>


## 第一百三十五章

<div data-mb-solution="ch135-ex01-answer" data-mb-for="ch135-ex01">

因为 $p_{tj,b}=e^{b-tj}/(1+e^{b-tj})$，$1-p_{tj,b}=(1+e^{b-tj})^{-1}$，对于指定的有限成功集合 $S$，独立性给其概率乘积

$$
\prod_{j\in S} p_{tj,b}\prod_{j\notin S}(1-p_{tj,b})
=\frac{\exp(b|S|-t\sum_{j\in S}j)}{Z(t,b)}.
$$

先取包含指定成功集合的有限坐标截断，再令截断指标趋于无穷，事件递减且乘积极限存在，因为 $\sum_{j\ge1}\log(1+e^{b-tj})\le e^b\sum_j e^{-tj}<\infty$，且 $\sum_jp_{tj,b}<\infty$ 使成功集合几乎必然有限。固定 $K=k,X=n$，允许集合都是恰有 $k$ 个元素、和为 $n$ 的有限正整数集合，其数量为 $Q(n,k)$。所有这些集合的概率相同，求和得到
$\mathbb P_{t,b}(K=k,X=n)=Z(t,b)^{-1}e^{bk-tn}Q(n,k)$。当 $Q(n,k)>0$ 时每个集合的条件概率等于 $1/Q(n,k)$，与 $t,b$ 无关。

</div>

<div data-mb-solution="ch135-ex02-answer" data-mb-for="ch135-ex02">

对 $b$ 在紧区间，$p_b,q_b$ 及相关函数的各固定阶导数在尾部统一以指数乘多项式支配，故可对积分求参数导数。由 $p_b=-\partial_x\log(1+e^{b-x})$ 得 $\int p_b=L(b)$，又 $q_b=-p_b'$ 给 $\int q_b=p_b(0)=A(b)$。因此 $C'=\int p_b=L$、$C''=L'=A$。分部积分给 $\int xp_b=C$、$\int xq_b=L$、$\int x^2q_b=2C$，无穷远边界项由指数衰减而消失，零点的乘 $x$ 因子为零。

将第132章梯形求积公式 $\sum_{j\ge1}h(tj)=t^{-1}\int h-h(0)/2+O(t)$ 用于 $\log(1+e^{b-x}),p_b,q_b,xp_b,xq_b,x^2q_b$。二阶导数绝对积分在参数紧区间内统一有界，因此误差统一。由零点值依次为 $L,A,q_b(0),0,0,0$，进一步对带 $x^r$ 的求和乘 $t^{-r}$，得到

$$
\begin{aligned}
\log Z&=C/t-L/2+O(t),\quad k_{t,b}=L/t-A/2+O(t),\quad
m_{t,b}=C/t^2+O(1),\\
\operatorname{Var}K&=A/t-q_b(0)/2+O(t),\quad
\operatorname{Cov}(K,X)=L/t^2+O(1),\quad
\operatorname{Var}X=2C/t^3+O(t^{-1}).
\end{aligned}
$$

缩放协方差趋于 $\Sigma_b=\begin{pmatrix}A&L\\L&2C\end{pmatrix}$。其二次型 $\int (u+vx)^2q_b(x)dx$ 对非零 $(u,v)$ 严格正，因为 $q_b>0$ 且非零一次多项式的平方几乎处处正。故行列式 $\Delta=2AC-L^2>0$；当 $b$ 位于紧区间时，连续正定矩阵的最小特征值有统一正下界。

</div>

<div data-mb-solution="ch135-ex03-answer" data-mb-for="ch135-ex03">

固定 $(u,v)$，取 $W_{tj,b}=t^{1/2}(u+vtj)(\xi_j-p_{tj,b})$。其三阶绝对中心矩因 Bernoulli 性至多
$t^{3/2}|u+vtj|^3q_b(tj)$。在紧区间 $b\in I$ 上 $q_b(x)\le e^{b-x}\le C_I e^{-x}$，所以求和得一致的 $O(t^{1/2})$。单项方差至多 $t \sup_{x\ge0,b\in I}(u+vx)^2q_b(x)=O(t)$，方差总和由第2题一致趋于 $(u,v)\Sigma_b(u,v)^\mathsf T$。写

$$
z_{tj,b}=\mathbb E e^{iW_{tj,b}}-1
=-\mathbb E W_{tj,b}^2/2+R_{tj,b}.
$$

Taylor 余项总和 $\sup_b\sum_j|R_{tj,b}|\le O(t^{1/2})$。故 $\sup_{j,b}|z_{tj,b}|\to0$ 且 $\sup_b\sum_j|z_{tj,b}|=O(1)$，平方和统一趋零。用 $\log(1+z)=z+O(|z|^2)$ 的共同解析分支，独立性给中心化特征函数为这些因子乘积的极限（成功集合几乎必然有限，且中心化的确定性级数绝对收敛）。逐项对数和与 $-\frac12(u,v)\Sigma_b(u,v)^\mathsf T$ 的差统一趋零；取指数后即给 $\sup_{b\in I}|\Psi_{t,b}-e^{-(u,v)\Sigma_b(u,v)^\mathsf T/2}|\to0$，该极限对每个固定 $(u,v)$ 成立。

</div>

<div data-mb-solution="ch135-ex04-answer" data-mb-for="ch135-ex04">

每个 Bernoulli 特征因子的模平方为 $1-4q_b(tj)\sin^2((\theta+j\varphi)/2)$，故乘积模长至多 $\exp(-2\sum_j q_b(tj)\sin^2((\theta+j\varphi)/2))$。置 $L_t=\lfloor1/t\rfloor$，则对 $b\in I,j\le L_t$，$(b,tj)\in I\times[0,1]$，由 $q_b(x)>0$ 及连续性知这些权有与 $t,b$ 无关的正下界。于是可直接应用第134章三段三角和引理：当 $|\varphi|\le1/L_t$，对 $|\theta+j\varphi|\le\pi+1$ 用 $\sin^2(w/2)\ge c w^2$，其平方和经中心化控制 $L_t\theta^2+L_t^3\varphi^2$；中频 $1/L_t<|\varphi|\le8\pi/L_t$ 用前 $\lfloor1/|\varphi|\rfloor$ 个同样小角项的中心化平方下界控制 $|\varphi|^{-1}\ge L_t/(8\pi)$；高频剩余部分的等比和界给 $\sum\sin^2\ge7L_t/16$。因此存在 $c_I>0$ 使

$$
|\Phi_{t,b}(\theta,\varphi)|\le
\begin{cases}
e^{-c_I(L_t\theta^2+L_t^3\varphi^2)},&|\varphi|\le1/L_t,\\
e^{-c_I L_t},&|\varphi|>1/L_t
\end{cases}
$$

在整个基本域统一于 $b$ 成立。中心化仅乘模一的因子，不改变此模界。

</div>

<div data-mb-solution="ch135-ex05-answer" data-mb-for="ch135-ex05">

对 $(K,X)$ 整数向量用二维 Fourier 反演，换元 $\theta=t^{1/2}u,\varphi=t^{3/2}v$，Jacobi 行列式为 $t^2$，并定义缩放矩形外零延拓的中心化特征函数 $\widetilde\Psi_{t,b}$。因 $tL_t\to1$，在 $|t^{3/2}v|\le1/L_t$ 的低频区，第4题给模长统一上界 $e^{-c'_I(u^2+v^2)}$。该区最终包含每个固定点；第3题给该处参数一致点态收敛，目标高斯特征函数由于 $\Sigma_b$ 统一正定也被可积高斯支配；固定正时间下，特征乘积及中心均值的参数连续性来自紧区间内一致可求和的指数尾界。取差的 $b\in I$ 上确界，用支配收敛（对连续参数函数可在可数稠密子集上取上确界），得低频零延拓部分向目标的 $L^1$ 收敛统一于 $b$。剩余积分面积至多 $4\pi^2t^{-2}$，模长至多 $e^{-c_IL_t}$，故 $L^1$ 范数统一趋零。于是

$$
\sup_{b\in I}\|\widetilde\Psi_{t,b}-e^{-(u,v)\Sigma_b(u,v)^\mathsf T/2}\|_{L^1}\to0.
$$

令 $x=t^{1/2}(k-k_{t,b}),y=t^{3/2}(n-m_{t,b})$，反演得到 $t^{-2}\mathbb P_{t,b}(K=k,X=n)$ 与 $g_b(x,y)$ 分别为两个特征函数的反演值。相减、取绝对值后由指数因子模一，误差统一不超过 $(2\pi)^{-2}$ 乘上述 $L^1$ 差，与全部整数 $k,n$ 无关。这就是参数紧集上的一致二维局部极限定理。

</div>

## 第一百三十六章

<div data-mb-solution="ch136-ex01-answer" data-mb-for="ch136-ex01">

由 $C'=L$、$L'=A$、$\Delta=2AC-L^2>0$，直接求导得

$$
\left(\frac L{\sqrt C}\right)'
=\frac{AC-L^2/2}{C^{3/2}}=\frac{\Delta}{2C^{3/2}}>0 .
$$

当 $b\to-\infty$，$L(b)\sim e^b$；又 $e^{-b}\log(1+e^{b-x})\le e^{-x}$ 且点态趋 $e^{-x}$，支配收敛得 $e^{-b}C(b)\to1$，故 $L/\sqrt C\sim e^{b/2}\to0$。当 $b\to+\infty$，分段于 $x=b$，前段将对数写成 $(b-x)+\log(1+e^{-(b-x)})$，后段为 $\log(1+e^{-(x-b)})$。两个对数余项的积分均被 $\int_0^\infty e^{-y}dy$ 控制，故 $C=b^2/2+O(1)$，$L=b+O(e^{-b})$，比值趋 $\sqrt2$。因此连续严格递增函数是 $\mathbb R\to(0,\sqrt2)$ 的双射，任何内部 $\kappa$ 有唯一 $b(\kappa)$；导数非零，逆函数光滑。对内部紧窗口，连续逆函数保证所得参数范围紧。

</div>

<div data-mb-solution="ch136-ex02-answer" data-mb-for="ch136-ex02">

设 $\kappa=k/\sqrt n$ 在固定内部紧窗口内，取第1题唯一 $b=b(\kappa)$、$t=\sqrt{C(b)/n}$。于是 $L(b)/t=k,C(b)/t^2=n$。均值展开给 $k_{t,b}=k+O(1),m_{t,b}=n+O(1)$，故中心化两个缩放坐标一致趋零。第135章一致局部极限及 $\Delta(b)$ 的紧集正下界给

$$
\mathbb P_{t,b}(K=k,X=n)
=\frac{t^2}{2\pi\sqrt{\Delta(b)}}(1+o(1)).
$$

右端相对误差统一，因为中心密度在紧集上连续且正，缩放坐标一致趋零。又
$Z(t,b)=\exp(C(b)/t-L(b)/2+O(t))$，其中 $t\asymp n^{-1/2}$ 统一趋零。准确计数等式
$Q(n,k)=Z(t,b)e^{tn-bk}\mathbb P_{t,b}(K=k,X=n)$，代入 $C(b)/t+tn=2\sqrt{C(b)n}$ 及 $t^2=C(b)/n$，得到

$$
Q(n,k)=\frac{C(b)e^{-L(b)/2}}{2\pi n\sqrt{\Delta(b)}}\,
e^{2\sqrt{C(b)n}-bk}(1+o(1)).
$$

每个误差都在指定紧窗口一致；若 $b$ 发散，则此论证的统一密度和高频条件不再保证，故未得端点的相对渐近。

</div>

<div data-mb-solution="ch136-ex03-answer" data-mb-for="ch136-ex03">

令 $S(\kappa)=2\sqrt{C(b)}-b\kappa$、$b=b(\kappa)$。求导时 $(2\sqrt C)'_b=L/\sqrt C=\kappa$，乘 $b'$ 后与 $-b'\kappa$ 消去，故 $S'=-b$，但 $b'=1/\kappa'(b)=2C^{3/2}/\Delta>0$，所以 $S''=-2C^{3/2}/\Delta<0$。唯一最大点满足 $b=0$、$\kappa_0=L(0)/\sqrt{C(0)}$，$S(\kappa_0)=2\sqrt{C(0)}$。当 $b\to-\infty$，两项 $2\sqrt C$ 与 $|b|\kappa$ 都趋零；当 $b\to+\infty$，$S=(2C-bL)/\sqrt C$、分子 $O(1)+O(be^{-b})$，分母趋无穷，所以也趋零。因此在两个端点取零可得到连续扩展。

设 $\kappa=\kappa_0+z n^{-1/4}+o(n^{-1/4})$，由二阶 Taylor 且 $S'(\kappa_0)=0$，
$\sqrt n (S(\kappa)-S(\kappa_0))\to S''(\kappa_0)z^2/2$。其负曲率倒数为

$$
-\frac1{S''(\kappa_0)}=\frac{\Delta(0)}{2C(0)^{3/2}}
=\frac{1/2-(\log2)^2/(2C(0))}{\sqrt{C(0)}}.
$$

这与第134章 $n^{1/4}$ 尺度的高斯方差相同。再由 $C(0)=\pi^2/12$、$e^{-L(0)/2}=1/\sqrt2$，将第2题前因子除以 $Q(n)$ 的前因子，得到 $n^{-1/4}\sqrt2\,3^{1/4}C(0)/(\pi\sqrt{\Delta(0)})=n^{-1/4}C(0)^{3/4}/(\sqrt\pi\sqrt{\Delta(0)})$。这正是方差 $\Delta(0)/(2C(0)^{3/2})$ 的中心高斯密度乘 $n^{-1/4}$。

</div>

<div data-mb-solution="ch136-ex04-answer" data-mb-for="ch136-ex04">

任取固定的 $b$，令 $t=\sqrt{C(b)/n}$，由 $\mathbb P_{t,b}(K=k,X=n)\le1$，
$Q(n,k)\le Z(t,b)e^{tn-bk}$。用热迹展开并除以 $\sqrt n$，

$$
n^{-1/2}\log Q(n,k)\le2\sqrt{C(b)}-b(k/\sqrt n)+o(1)
$$

（误差只依赖固定 $b$）。若 $k_n/\sqrt n\to\kappa$，先取上极限，再对任意实 $b$ 取下确界。对内部 $\kappa$，上式右端去误差后关于 $b$ 的导数 $\kappa(b)-\kappa$ 严格递增并恰一次穿过零，故全局最小点是 $b(\kappa)$，值为 $S(\kappa)$。端点 $\kappa=0$ 时导数始终正，$b\to-\infty$ 时值趋零；$\kappa=\sqrt2$ 时导数始终负，$b\to+\infty$ 时 $2\sqrt{C(b)}-\sqrt2 b=O(1/b)\to0$。所以两端下确界亦为零，与第3题扩展一致。最终对于全部可行极限 $\kappa\in[0,\sqrt2]$，

$$
\limsup_n n^{-1/2}\log Q(n,k_n)
\le\inf_b[2\sqrt{C(b)}-b\kappa]=S(\kappa).
$$

这里端点只是通过任意固定参数先取极限、再取下确界得到上界，不需要退化参数的局部极限。

</div>

<div data-mb-solution="ch136-ex05-answer" data-mb-for="ch136-ex05">

不同部件 $k$ 个的最小和为 $k(k+1)/2$，故可行整数 $k$ 至多 $\sqrt{2n}+1$ 个，缩放后位于 $[0,\sqrt2]$。对应部件数在均匀分拆律下的概率为 $Q(n,k)/Q(n)$，且第132章给 $n^{-1/2}\log Q(n)\to2\sqrt{C(0)}$。令 $I(\kappa)=2\sqrt{C(0)}-S(\kappa)$ 在可行区间内定义，其他点取无穷。$S$ 连续且最大为 $2\sqrt{C(0)}$，故 $I$ 非负且下水平集紧。

对闭集 $F$，若无可行点则概率零；其余情况下，取其中最大的 $Q(n,k_n)$，集合概率至多 $(\sqrt{2n}+1)Q(n,k_n)/Q(n)$。沿实现上极限的子列再抽取 $k_n/\sqrt n\to\kappa\in F\cap[0,\sqrt2]$，第4题给归一化对数计数上界 $S(\kappa)$，点数因子的对数除以 $\sqrt n$ 趋零。因此上界至多 $S(\kappa)-2\sqrt{C(0)}\le-\inf_F I$。

对开集 $G$，选任意 $\kappa\in G\cap(0,\sqrt2)$，四舍五入选整数 $k_n$ 使缩放趋向 $\kappa$。对足够大 $n$ 该点可行，因最小部件和严格小于 $n$（可把差额加到最大部件），且位于某内部紧区间和 $G$ 中。利用第2题一致相对渐近，单点概率的对数除以 $\sqrt n$ 趋 $S(\kappa)-2\sqrt{C(0)}=-I(\kappa)$。集合概率不小于该单点；对所有内部点取上确界，得到下界。若 $G$ 包含某个可行端点，则它也包含临近内部点，$I$ 由第3题在端点连续，故该上确界涵盖端点。若开集完全不可行，其下界为负无穷自动成立。以上两式构成速度 $\sqrt n$ 的全大偏差原理，并不需要端点附近每个点的相对计数渐近。

</div>

## 第一百三十七章

<div data-mb-solution="ch137-ex01-answer" data-mb-for="ch137-ex01">

设 $u=\log(1/t)+b$、$R=\lfloor(u+a)/t\rfloor$，则 $e^{b-t(R+1)}=te^{-a+O(t)}$。由 $0\le e^{b-tj}-p_j\le e^{2b-2tj}$，几何级数给

$$
\sum_{j>R}p_j
=\frac{e^{b-t(R+1)}}{1-e^{-t}}+O\!\left(\frac{e^{2b-2t(R+1)}}{1-e^{-2t}}\right)
=e^{-a}+O(t),\qquad
\sum_{j>R}p_j^2=O(t).
$$

对任意非负整数 $q$，将 $j=R+\ell$ 代入，用 $p_j\le e^{b-tj}$，得到 $\sum_{j>R}(tj)^q p_j\le e^{b-tR}\sum_{\ell\ge1}(tR+t\ell)^q e^{-t\ell}$。其中 $e^{b-tR}=O(t)$、$tR=O(1+\log(1/t))$，且每个固定 $i$ 有 $t\sum_{\ell\ge1}(t\ell)^i e^{-t\ell}=O(1)$，由 Riemann 和的统一指数尾界可得。因此该和为 $O((1+\log(1/t))^q)$。对固定正整数 $q$，将 $(tX_>)^q$ 的有限截断展开按下标相等关系分组，每组大小 $d_i$，$\sum_i d_i=q$；Bernoulli 随机变量的正整数次幂仍等于自身，且不同下标的变量独立，所以每种分组期望和至多 $\prod_i\sum_{j>R}(tj)^{d_i}p_j=O((1+\log(1/t))^q)$。划分方式数仅依赖 $q$，单调收敛给 $\mathbb E X_>^q=O(t^{-q}(1+\log(1/t))^q)$；同理去掉权 $tj$ 得 $\mathbb E K_>^q=O(1)$。特别 $q=0,1$ 的加权占据和分别给 $\mathbb E K_>=O(1)$、$\mathbb E X_>=O(t^{-1}(1+\log(1/t)))$。两者非负，Markov 不等式给 $\mathbb P(t^{1/2}K_>>\varepsilon)=O(t^{1/2}/\varepsilon)$、$\mathbb P(t^{3/2}X_>>\varepsilon)=O(t^{1/2}(1+\log(1/t))/\varepsilon)$，均趋零且对紧参数一致。

</div>

<div data-mb-solution="ch137-ex02-answer" data-mb-for="ch137-ex02">

去除尾部使缩放协方差的差分别等于 $t\sum_{j>R}q_b(tj)$、$t\sum_{j>R}(tj)q_b(tj)$、$t\sum_{j>R}(tj)^2q_b(tj)$，由 $q_b\le p_j$ 及第1题，它们都是 $o(1)$。缩放主体的各中心化 Bernoulli 线性组合的三阶绝对矩和不超过完整和 $O(t^{1/2})$（第135章）。单项方差最大值仍趋零，所以同一对数展开给主体中心化特征函数点态一致趋于协方差 $\Sigma_b$ 的高斯特征函数。全基本域方面，因为 $tR=\log(1/t)+O(1)$，主体包含 $1\le j\le L_t$；第135章全频界仅使用这些变量的统一正方差及三角和引理，故

$$
|\Phi_\le(\theta,\varphi)|\le
\begin{cases}
e^{-c_I(L_t\theta^2+L_t^3\varphi^2)},&|\varphi|\le1/L_t,\\
e^{-c_I L_t},&|\varphi|>1/L_t .
\end{cases}
$$

缩放频率后低频部分由可积高斯统一支配，固定点最终属于低频区域；高频部分总积分至多 $4\pi^2t^{-2}e^{-c_I L_t}\to0$。于是缩放中心化的主体特征函数零延拓后与目标高斯在 $L^1(\mathbb R^2)$ 中一致接近；对于移动参数可对任何参数序列用相同支配收敛论证。整数 Fourier 反演 Jacobi 行列式为 $t^2$，相减后的绝对误差由 $(2\pi)^{-2}$ 乘 $L^1$ 误差统一控制，故对全部整数目标给第2节局部极限。

</div>

<div data-mb-solution="ch137-ex03-answer" data-mb-for="ch137-ex03">

主体和尾部独立。给定尾部某配置，事件 $(K,X)=(k,n)$ 等价于主体等于 $(k-K_>,n-X_>)$，故条件尾部相对于原尾部的密度为

$$
Z_t=\frac{\mathbb P(K_\le=k-K_>,X_\le=n-X_>)}{\mathbb P(K=k,X=n)} .
$$

分母由完整局部极限和目标中心条件，为 $t^2(g_b(0,0)+o(1))$。由于 $b$ 在紧区间且协方差严格正定连续，$g_b(0,0)$ 有统一正下界。分子由第2题的全整数一致近似和高斯密度有一致上界而不超过 $C t^2$，故 $0\le Z_t\le C'$。分子的缩放中心差分别为目标整体中心差加 $t^{1/2}(\mathbb E K_>-K_>)$ 与 $t^{3/2}(\mathbb E X_>-X_>)$；由第1题两者均依概率趋零。故分子除以 $t^2$ 与 $g_b(0,0)$ 的差依概率趋零，除以分母即 $Z_t\to1$ 依概率。对任意 $\varepsilon>0$，$\mathbb E|Z_t-1|\le\varepsilon+(C'+1)\mathbb P(|Z_t-1|>\varepsilon)$，故趋零。两个概率的全变差为 $\frac12\mathbb E|Z_t-1|$，因此趋零，且覆盖任意可测尾部事件。所有固定 $(k,n)$ 的成功集合本来具有相同 Gibbs 权重，所以条件分布正是相应均匀分拆。

</div>

<div data-mb-solution="ch137-ex04-answer" data-mb-for="ch137-ex04">

仅固定能量时 $t=\sqrt{C(0)/n}$、$b=0$，目标与均值之差 $O(1)$。在第2题特征函数上取部件数方向为零，低频 $|\varphi|\le1/L_t$ 时界为 $e^{-cL_t^3\varphi^2}$，高频则为 $e^{-cL_t}$。进行 $\varphi=t^{3/2}w$ 缩放，一维中心极限方差为 $2C(0)$，低频有统一高斯包络，高频积分至多 $2\pi t^{-3/2}e^{-cL_t}$；反演得主体一维局部极限，完整乘积同样成立。于是条件尾部密度 $\mathbb P(X_\le=n-X_>)/\mathbb P(X=n)$ 分母与 $t^{3/2}/\sqrt{4\pi C(0)}$ 比值趋于一，分子在全部整数目标上一致为 $O(t^{3/2})$，而中心差 $t^{3/2}(n-X_>-\mathbb E X_\le)$ 依概率趋零。与第3题一样由有界密度依概率趋一推出全变差趋零。固定能量条件下，Gibbs 权重为 $e^{bK-tn}/Z(t,b)$；当固定能量允许不同部件数（例如 $n\ge3$ 时，$\{n\}$ 与 $\{1,n-1\}$ 的部件数不同）时，仅在 $b=0$ 时无需另固定部件数即可使所有合法集合等概率。

</div>

<div data-mb-solution="ch137-ex05-answer" data-mb-for="ch137-ex05">

对固定 $a$，事件 $tJ_1-\log(1/t)-b\le a$ 即 $j>R$ 都未被占据，概率为 $\prod_{j>R}(1-p_j)$。尾部 $\max p_j=O(t)$，所以逐项展开对数得

$$
\log\mathbb P(tJ_1-\log(1/t)-b\le a)
=-\sum_{j>R}p_j+O(\sum_{j>R}p_j^2)\to-e^{-a}
$$

由第1题得出。取指数即 Gumbel 分布函数 $\exp(-e^{-a})$。事件只依赖固定阈值的尾部，故第3、4题的全变差结论可直接转移该极限。内部固定 $k$ 时取 $\kappa=k/\sqrt n$、$b=b(\kappa)$ 及 $t=\sqrt{C(b)/n}$，归一量为

$$
\sqrt{C(b)/n}\,J_1-\tfrac12\log(n/C(b))-b ;
$$

仅固定能量时用 $b=0$，归一量为 $\sqrt{C(0)/n}\,J_1-\frac12\log(n/C(0))$。两者在各自分拆均匀概率下趋标准 Gumbel；固定 $k$ 的结果只保证于内部紧区间。

</div>

## 第一百三十八章

<div data-mb-solution="ch138-ex01-answer" data-mb-for="ch138-ex01">

对 $A=(a,d]$，其占据和是两个尾部占据和之差（$d=\infty$ 时第二个为零），所以上章的几何级数给 $\sum_{y_j\in A}p_j\to e^{-a}-e^{-d}$，平方占据和至多左尾平方和 $O(t)$。特征函数乘积的因子 $1+p_j(e^{i\theta}-1)$ 均在一附近，故对其对数逐项展开，

$$
\log\prod_{y_j\in A}[1+p_j(e^{i\theta}-1)]
=(e^{i\theta}-1)\sum_{y_j\in A}p_j+O(\sum_{y_j\in A}p_j^2).
$$

取指数得 Poisson 特征函数极限。若区间两两不交，则原 Gibbs 变量使用的下标集合不交，计数独立，联合特征函数为相应单维乘积，收敛至独立 Poisson 向量的特征函数。Lévy 连续性定理给联合弱收敛。所有区间都在某个固定有限阈值以上，所以整个计数向量是该尾部配置的可测函数；条件与原概率下的尾部全变差趋零，推前概率全变差不大于原距离，故固定约束后仍有同样极限。

</div>

<div data-mb-solution="ch138-ex02-answer" data-mb-for="ch138-ex02">

对非负连续紧支撑 $\psi$，独立性给 $\mathbb E e^{-\int\psi d\mathcal N_t}=\prod_j(1-p_j(1-e^{-\psi(y_j)}))$。仅支撑上的因子非平凡。支撑有界，故 $p_j=te^{-y_j}+O(t^2)$ 一致，而且仅 $O(t^{-1})$ 个下标（首个网格点一致趋负无穷，故对小时间覆盖整个支撑），总代换误差 $O(t)$。令 $\phi(y)=(1-e^{-\psi(y)})e^{-y}$，连续紧支撑。用宽度 $t$ 的网格区间覆盖支撑，其上 $\phi$ 与左端取值的差由统一连续模 $\omega_\phi(t)$ 控制；区间总长度有界，故 $t\sum_j\phi(y_j)\to\int\phi$，网格移位不影响误差。对数展开的二次误差总和至多 $C\sum_{y_j>a_*}p_j^2=O(t)$，其中 $a_*$ 严格低于支撑。于是

$$
\mathbb E e^{-\int\psi d\mathcal N_t}\to
\exp\left[-\int_{\mathbb R}(1-e^{-\psi(y)})e^{-y}dy\right].
$$

由于测试 $\exp(-\int\psi d\mathcal N_t)$ 取值在 $[0,1]$，且只依赖该尾部，条件概率与原概率之间期望差由上章全变差收敛控制，同样趋零。

</div>

<div data-mb-solution="ch138-ex03-answer" data-mb-for="ch138-ex03">

$Y_{t,r}\le y$ 当且仅当 $y$ 以上的部件数不超过 $r-1$（采用不足 $r$ 个时填零的约定且足够小 $t$）。该整数事件等价于计数小于 $r-1/2$，所以由计数分布收敛到 Poisson$(e^{-y})$ 得

$$
\lim\mathbb P(Y_{t,r}\le y)
=\exp(-e^{-y})\sum_{\ell=0}^{r-1}\frac{e^{-\ell y}}{\ell!}.
$$

对联合事件 $\bigcap_{j\le r}\{Y_{t,j}\le y_j\}$，等价于各阈值之上计数分别不超过 $j-1$。将阈值排序，把从最小阈值至无穷的轴段分成有限个不交区间，这些尾部计数为相应区间计数的整数线性和。由第1题它们的联合分布收敛；事件边界可以全部取半整数，故极限概率就是 Poisson 点过程相同事件的概率。极限过程的每个顺序统计量具有前式的连续分布函数，联合分布函数的连续性由各边缘连续性得到（改变多坐标阈值时概率变化不超过各边缘分布在相应短区间的概率之和）。由联合分布函数判别，前 $r$ 个位置联合弱收敛。Poisson 极限在任何固定阈值上方只有有限个点，且阈值趋 $-\infty$ 时 Poisson 均值趋无穷，计数随阈值降低单调不减，其少于给定固定序号的概率趋零，故每个固定序号的上端点都几乎必然存在且有限。

</div>

<div data-mb-solution="ch138-ex04-answer" data-mb-for="ch138-ex04">

变换 $s=e^{-y}$ 后推前强度测度为 Lebesgue 测度，且原不交区间在新轴上仍不交，所以得到单位速率 Poisson 计数。将 $[0,T]$ 划分为有限个子区间，独立 Poisson 概率乘积除以总计数为 $m$ 的 Poisson 概率，给出参数为各长度除以 $T$ 的多项计数分布。这恰是 $m$ 个独立均匀点的计数分布；各细分区间的计数确定点配置律，故条件位置可由独立均匀点排序得到。条件于 $m\ge r$ 个点，全部有序密度为 $m!T^{-m}$，在 $0<s_1<\cdots<s_m<T$ 上对其余 $m-r$ 个坐标积分，得到前 $r$ 个的密度为 $m!T^{-m}(T-s_r)^{m-r}/(m-r)!$。乘 $e^{-T}T^m/m!$ 并求和 $m\ge r$，得到 $e^{-T}\sum_{h\ge0}(T-s_r)^h/h!=e^{-s_r}$。因 $T$ 任意，前 $r$ 个到达时间在整个正单纯形上的联合密度为

$$
e^{-s_r}1_{\{0<s_1<\cdots<s_r\}}.
$$

对 $E_i=s_i-s_{i-1}$ 变元，导数矩阵为三角矩阵，Jacobi 行列式为一，密度成 $\prod_{i=1}^r e^{-E_i}1_{\{E_i>0\}}$，故等待时间相互独立且服从指数分布。对 $s_r$ 的边缘积分为 $e^{-s_r}s_r^{r-1}/(r-1)!$，即 Gamma$(r,1)$ 分布。

</div>

<div data-mb-solution="ch138-ex05-answer" data-mb-for="ch138-ex05">

由第4题，$s_1,\ldots,s_{m+1}$ 的联合密度为 $e^{-s_{m+1}}$ 于严格递增正单纯形。取 $T_0=s_{m+1}$、$z_i=s_i/s_{i+1}$，$0<z_i<1$，逆变换 $s_i=T_0\prod_{j=i}^m z_j$。采用逆序变量 $(T_0,z_m,\ldots,z_1)$ 和坐标 $(s_{m+1},s_m,\ldots,s_1)$，导数矩阵为下三角矩阵，其对角元为 $1,s_{m+1},s_m,\ldots,s_2$。乘积为

$$
\prod_{i=1}^m s_{i+1}=T_0^m\prod_{j=1}^m z_j^{j-1}.
$$

所以新联合密度为 $\frac{T_0^m e^{-T_0}}{m!}\prod_{j=1}^m(jz_j^{j-1})$；因每个因子积分为一，$z_j$ 相互独立，且 对 $0\le z\le1$ 有 $\mathbb P(z_j\le z)=z^j$。间距为 $Y_j-Y_{j+1}=-\log z_j$，于是 $\mathbb P(Y_j-Y_{j+1}>x)=e^{-jx}$（$x\ge0$），且独立。有限维弱收敛 $Y_{t,1},\ldots,Y_{t,m+1}$ 已由第3题得出；连续差分映射消去公共中心 $u$，使 $(t(J_1-J_2),\ldots,t(J_m-J_{m+1}))$ 收敛到上述独立指数向量。该论证只针对固定 $m$。

</div>


## 第一百三十九章

<div data-mb-solution="ch139-ex01-answer" data-mb-for="ch139-ex01">

第 $j$ 项向量为 $\sqrt t(e(tj),\psi(tj))(\xi_j-p_b(tj))$，中心化部分和因方差尾和有限在 $L^2$ 中收敛，故协方差可由独立性逐项相加，得到 $t\sum_j q_b(tj)(e,\psi)(e,\psi)^T$。截断至 $tj\le R$，每个矩阵元素的 Riemann 和对固定 $b$ 收敛；余项受 $C(1+x^2)e^{-x}$ 包络，一致趋零。对 $b$ 的导数（只作用于 $q_b$）也有同样包络，积分与和因此等度 Lipschitz，由紧区间上的有限参数网格得到一致收敛至 $\Gamma_b$。

给定线性组合 $(v,u)$，单项 $Z_j$ 均值为0，且 $\operatorname{Var}(Z_j)\le Ct(1+tj)^2e^{-tj}=O(t)$。因为 Bernoulli 中心化变量的三阶绝对矩不超过 $q_b$，有 $\sum_j\mathbb E|Z_j|^3\le Ct^{3/2}\sum_j(1+tj)^3e^{-tj}=O(\sqrt t)$。展开 $\mathbb E e^{iZ_j}=1-\mathbb E Z_j^2/2+r_j$，其中 $\sum|r_j|\le\sum\mathbb E|Z_j|^3/6=o(1)$。总方差有界，最大单项方差 $O(t)$，因此相对1的因子偏差的平方和趋零，对充分小的 $t$，因所有因子一致接近1而选其共同解析对数分支，对数和等于 $-\sum_j\mathbb E Z_j^2/2+o(1)$。取指数即得目标特征函数极限，且以上界都统一于紧参数集。

</div>

<div data-mb-solution="ch139-ex02-answer" data-mb-for="ch139-ex02">

令 $a=(\theta+j\varphi)/2$、$d=\sqrt t\,u^T\psi(tj)/2$。由 Lipschitz 性 $|\sin(a+d)-\sin a|\le|d|$，且 $(r+s)^2-r^2/2+s^2=(r+2s)^2/2\ge0$，推出 $\sin^2(a+d)\ge\sin^2(a)/2-d^2$。Bernoulli 单因子模平方等于 $1-4q_b\sin^2(a+d)$，利用 $1-z\le e^{-z}$，乘积模至多

$$
\exp\left[\frac t2\sum_jq_b(tj)|u^T\psi(tj)|^2-\sum_jq_b(tj)\sin^2((\theta+j\varphi)/2)\right].
$$

第1项指数由 $t\sum q_b=O(1)$ 统一有界，第2项是第135章原频率估计采用的非负平方和的相同负指数（系数减半）。上述估计只依赖连续正权的紧集下界及几何和的下界，故仅减小指数常数而不改变形式，得到 $C_u e^{-c_I(L_t\theta^2+L_t^3\varphi^2)}$ 于 $|\varphi|\le1/L_t$，否则 $C_u e^{-c_I L_t}$。中心化相位模长为1，不影响该结论。

</div>

<div data-mb-solution="ch139-ex03-answer" data-mb-for="ch139-ex03">

因为 $K,X$ 整数，$1_{\{K=k,X=n\}}$ 等于 $(2\pi)^{-2}$ 对整个基本域的 $e^{i\theta(K-k)+i\varphi(X-n)}$ 积分。乘 $e^{iu^TW}$ 取期望，由有界性可交换积分，令 $\theta=\sqrt t\,v_1,\varphi=t^{3/2}v_2$，得到分子除以 $t^2$ 的积分。高频绝对积分至多 $4\pi^2C_ut^{-2}e^{-cL_t}\to0$，低频由 $C_ue^{-c'|v|^2}$ 支配且最终包含每个固定 $v$，故由前两题和支配收敛，积分趋于

$$
(2\pi)^{-2}\int e^{-iv^Tc}
e^{-(v^T\Sigma v+2v^TBu+u^TC^\psi u)/2}dv.
$$

令 $w=v+\Sigma^{-1}Bu$，指数平方为 $w^T\Sigma w+u^T(C^\psi-B^T\Sigma^{-1}B)u$，振荡相位为 $e^{-iw^Tc}e^{iu^TB^T\Sigma^{-1}c}$；余下高斯Fourier 积分为 $g_{b_0}(c)$。取 $u=0$ 或用第135章，分母除以 $t^2$ 也趋此严格正数。分子除分母遂得均值 $B^T\Sigma^{-1}c$、协方差 $C^\psi-B^T\Sigma^{-1}B$ 的高斯特征函数；协方差半正定由下一题可见，故它连续于原点，Lévy 定理给出所需条件分布收敛。

</div>

<div data-mb-solution="ch139-ex04-answer" data-mb-for="ch139-ex04">

令 $\varphi=u^T\psi$，对任意实列向量 $a\in\mathbb R^2$，残差能量为

$$
\int(\varphi-a^Te)^2q=u^TC^\psi u-2a^TBu+a^T\Sigma a.
$$

$\Sigma\succ0$，平方完成给唯一极小点 $a=\Sigma^{-1}Bu$，极小值正是 $u^T(C^\psi-B^T\Sigma^{-1}B)u\ge0$。极小值为零当且仅当 $\varphi=a^Te$ 在加权几乎处处意义成立。因此 Schur 补既半正定，其退化方向也完全由约束函数的线性张成空间识别。几何上，$1,x$ 是线性无关函数，故投影消去的子空间为二维；对任意给定的一组统计量，未必有两个非零方向的方差被消去，它们可能原本就与两个约束正交；实际退化方向只由测试函数张成空间与约束子空间的相交关系决定。

</div>

<div data-mb-solution="ch139-ex05-answer" data-mb-for="ch139-ex05">

仅对整数 $X$，置 $\theta=0$，令 $\varphi=t^{3/2}v$。前面频率界低频为 $C e^{-cv^2}$，高频缩放积分至多 $2\pi Ct^{-3/2}e^{-cL_t}\to0$。定义 $g=\int x\psi q_0$，联合高斯指数为 $-\tfrac12(2C(0)v^2+2vg^Tu+u^TC_0^\psi u)$。平移 $v$ 为 $v+g^Tu/(2C(0))$ 后，分子相对于一维正高斯密度的比值是

$$
\exp\left[iu^Tg c_x/(2C(0))-\tfrac12u^T(C_0^\psi-gg^T/(2C(0)))u\right].
$$

第132章的一维局部极限保证原分母有同一尺度且极限正，于是得到单约束条件中心极限。取 $\psi=1$，$W=\sqrt t(K-\mathbb EK)$，$g=\int xq_0=L(0)$、$C_0^\psi=\int q_0=A(0)$，故条件方差参数为 $A(0)-L(0)^2/(2C(0))$，正与第134章同一缩放对应。

</div>

## 第一百四十章

<div data-mb-solution="ch140-ex01-answer" data-mb-for="ch140-ex01">

在参数收敛的子列上，第139章以任意固定有界局部 Riemann 可积 $\psi$ 给 $W=\sqrt t\sum_j\psi(tj)(\xi_j-p_b(tj))$ 紧。故积分差 $\sqrt t W$ 依概率趋0；离散中心 $t\sum \psi(tj)p_b(tj)$ 则由参数紧区间上一致的 Riemann 和估计及指数尾界趋于 $\int\psi p_b$。若 $b\to b_0$，后者又趋至 $\int\psi p_{b_0}$。特别有限个区间指标测试的误差最大值依概率趋零。对任何 $|\psi|\le1$ 且 Lipschitz 常数不超过1的函数，在 $[0,R]$ 用定义在互不重叠、覆盖整个截断区间且长度 $\le\delta$ 的子区间上的阶梯函数近似，积分误差 $\le\delta(L(b)+L(b_0))$，阶梯测试差值由这些有限区间质量差的绝对值和支配。两测度的尾部质量由 $C(b)/R,C(b_0)/R$ 控制。因此先取 $R$ 足够大、再取 $\delta$ 小、最后令 $t$ 小，即有界 Lipschitz 距离依概率趋零。对于一般紧参数序列，若与 $p_bdx$ 的距离不趋零，则存在反例子列并可继续抽出 $b\to b_0$；此时上述收敛和 $\|p_b-p_{b_0}\|_1\to0$ 构成矛盾，故结论对整个序列成立。

</div>

<div data-mb-solution="ch140-ex02-answer" data-mb-for="ch140-ex02">

取 $m=\lfloor x/t\rfloor$，由 $p_b$ 非增知 $\int_{(m+1)t}^\infty p_b\le t\sum_{j>m}p_b(tj)\le\int_{mt}^\infty p_b$。而 $x$ 在这两个端点之间，两个积分之差至多 $t$；所以离散中心误差至多 $t$（因而满足正文的 $2t$ 界）。点态条件收敛来自阈值指标测试。固定区间上，非增 $H_t,H_b$、并且 $H_b$ Lipschitz 常数不超过1，意味着对于 $x\in[x_i,x_{i+1}]$，上误差 $H_t(x)-H_b(x)\le H_t(x_i)-H_b(x_i)+\delta$，下误差 $H_b(x)-H_t(x)\le H_b(x_{i+1})-H_t(x_{i+1})+\delta$。由有限网格点态收敛得到紧区间上的一致依概率收敛。对于 $x\ge R$，高度非负且都不超过 $C(b)/R$，得到整个半轴上一致结论。

所有部件为正，故 $H_t(0)=tK=tk=L(b)=H_b(0)$。Tonelli 交换非负和和积分，

$$
\int_0^\infty H_t(x)dx=t\sum_j\xi_j\int_0^\infty1_{x<tj}dx=t^2X=C(b);
$$

同理 $\int H_b=\int_0^\infty y p_b(y)dy=C(b)$。

</div>

<div data-mb-solution="ch140-ex03-answer" data-mb-for="ch140-ex03">

$q_b=-p_b'$，故积分 $\int_x^\infty q_b=p_b(x)$；分部积分得 $\int_x^\infty yq_b(y)dy=xp_b(x)+H_b(x)$。两个阈值重叠区间下端是 $\max(x,y)$，原 Gram 核为 $p_b(\max(x,y))$。由第139章的条件正交投影公式，核等于该原核减去 $v_b(x)^T\Sigma_b^{-1}v_b(y)$。对任何有限组系数 $a_i$，总二次型是 $\sum_i a_i1_{\{\cdot>x_i\}}$ 去掉仿射投影后的残差平方积分，故半正定。单个 $x>0$ 的阈值几乎处处不能等于仿射函数：仿射函数在 $(0,x)$ 几乎处处为0只能处处为0，却须在 $(x,\infty)$ 为1。由于权严格正，残差方差严格正。

$v_b(0)=\Sigma_b(1,0)^T$，代入核得 $\mathcal K_b(0,y)=p_b(y)-(1,0)v_b(y)=0$。又 $\int p_b(\max(x,y))dx=yp_b(y)+H_b(y)$，$\int v_b(x)dx=(L(b),2C(b))^T=\Sigma_b(0,1)^T$，故积分核为0。第二个向量积分的第二分量由 $\int x p_b=C(b)$ 及 $\int H_b=C(b)$ 相加获得。

</div>

<div data-mb-solution="ch140-ex04-answer" data-mb-for="ch140-ex04">

单约束时，投影到 $\operatorname{span}\{x\}$，其 Gram 值 $\int x^2q_0=2C(0)$。令 $G(x)=xp_0(x)+H_0(x)$，由第139章得到核 $p_0(\max(x,y))-G(x)G(y)/(2C(0))$。由于 $\int G=2C(0)$ 且 $\int p_0(\max(x,y))dx=G(y)$，面积零方向成立。起始方差为 $p_0(0)-H_0(0)^2/(2C(0))=A(0)-L(0)^2/(2C(0))$，即函数1投影掉函数 $x$ 后的残差平方；由两函数线性无关知严格正。弱形状的有限网格估计原先用精确总质量代替误差因子；取消部件数后取 $\psi=1$ 的条件线性统计极限给出 $\nu_t([0,\infty))\to L(0)$（依概率），因而总质量依概率有界，任意给定小概率外以确定的常数控制 $\delta$ 的误差。能量给尾界不变，网格和单调性证明仍适用。

</div>

<div data-mb-solution="ch140-ex05-answer" data-mb-for="ch140-ex05">

$t\sqrt n=\sqrt{C(b)}$，所以 $j>s\sqrt n$ 等价于 $tj>s\sqrt{C(b)}$；因此 $h_n(s)=H_t(\sqrt{C(b)}s)/\sqrt{C(b)}$。确定剖面 $h_b(s)=H_b(\sqrt{C(b)}s)/\sqrt{C(b)}$ 由一致高度收敛得到，误差上界是 $\sup |H_t-H_b|/\sqrt{C(b)}$。初值 $h_b(0)=L(b)/\sqrt{C(b)}$，由变量替换计算面积为 $\int H_b/C(b)=1$。

固定温度坐标 $x$，对应面积坐标 $s_n=x/\sqrt{C(b)}$。于是

$$
n^{1/4}(h_n(s_n)-h_b(s_n))
=n^{1/4}\frac{\sqrt t}{\sqrt{C(b)}}Z_t(x)
=C(b)^{-1/4}Z_t(x).
$$

若 $b\to b_0$，缩放因子趋于 $C(b_0)^{-1/4}$，故在这样对应的有限组位置，协方差为 $C(b_0)^{-1/2}\mathcal K_{b_0}$。这只使用固定温度位置的有限维极限，并未把移动温度阈值或整条路径的收敛视为已证。

</div>


## 第一百四十一章

<div data-mb-solution="ch141-ex01-answer" data-mb-for="ch141-ex01">

整数块长度 $\ell=\lfloor1/t\rfloor$，所有 $tj$ 在某固定紧区间，$q_b(tj)$ 统一正下界，Bernoulli 特征函数模平方恒等式给模至多 $\exp[-c\sum_{i=1}^\ell\sin^2((\theta+(j_0+i)\varphi)/2)]$。设 $\theta'=(\theta+j_0\varphi)\bmod2\pi$，对于固定 $\varphi$，圆周平移保持积分测度。故整个基本频域积分化为连续整数 $1,\ldots,\ell$ 的情况。第134–135章三角和界低频给 $e^{-c'(\ell(\theta')^2+\ell^3\varphi^2)}$，高频给 $e^{-c'\ell}$；前者扩到全平面积分 $O(\ell^{-2})$，后者在有限面积内指数小。二维整数 Fourier 反演时目标整数仅出现在单位模振荡项中，故块的最大点质量 $O(\ell^{-2})=O(t^2)$，常数只由紧参数集和块位置上界决定。加入任意独立向量和仅导致卷积，对每个目标点概率是块概率的加权平均，故最大值仍服从同一界。

</div>

<div data-mb-solution="ch141-ex02-answer" data-mb-for="ch141-ex02">

把总整数向量 $(K,X)$ 分为观测索引集 $I$ 的贡献与补集的独立贡献。条件于全部观测变量，事件 $E_t$ 需要补集贡献取一个确定整数对；若观测集合无限，仍可这样分解，因为总成功数几乎必然有限。补集含一整个保留块，由第1题和独立卷积界，该条件概率一致 $\le C_Jt^2$。对于任意非负 $I$-可测 $F$，条件期望塔式性质（无限情形先截断 $F$ 后单调极限也可）给 $\mathbb E[F1_{E_t}]\le C_Jt^2\mathbb E F$。除以原约束事件的概率 $\mathbb P(E_t)\ge c_0t^2$，得 $\mathbb E[F\mid E_t]\le(C_J/c_0)\mathbb E F$。该估计避免因直接除以原事件小概率而产生 $t^{-2}$ 发散，但依赖补集留有长度 $\asymp t^{-1}$ 的适当整数块。

</div>

<div data-mb-solution="ch141-ex03-answer" data-mb-for="ch141-ex03">

对 $x<y$，写网格线性插值增量 $\widetilde W_t(y)-\widetilde W_t(x)=-\sum_j a_jY_j$，$a_j$ 为单元重叠比例，$\sum a_j=(y-x)/t$。无条件独立中心化给其四阶矩恰为 $\sum a_j^4\mathbb E Y_j^4+6\sum_{i<j}a_i^2 a_j^2\mathbb E Y_i^2\mathbb E Y_j^2$，故 $\le t^2\sum a_j^4+3(t\sum a_j^2)^2$。因 $a_j\le1$，第二项 $\le3(y-x)^2$；若 $y-x\ge t$，第一项 $\le t(y-x)\le(y-x)^2$，若 $y-x<t$，用 $\sum a_j^4\le(\sum a_j)^4$ 得 $\le (y-x)^4/t^2\le(y-x)^2$。在 $[0,R]$ 只观察到 $tj\le R+t$，选择其后长度 $\lfloor1/t\rfloor$ 且起点温度处于 $[R+2,R+3]$ 的连续整数块，第2题给条件矩 $\le C_R(y-x)^2$。

二进网格的第 $m$ 含 $2^m$ 相邻对；由 Markov 不等式，每对增量超界的概率 $\le C_R(R2^{-m})^2/(a2^{-m\theta})^4$，故任一超界增量概率 $\le C'_Ra^{-4}2^{-m(1-4\theta)}$。对 $m\ge m_0$ 求和趋小（$0<\theta<1/4$）。在所有超界事件均未发生时，每个实点用逐层网格点逼近，相邻近似之间至多一个网格增量，于是距离至多 $R2^{-m_0}$ 的任意两个点的增量由常数倍 $\sum_{m\ge m_0}a2^{-m\theta}=O(a2^{-m_0\theta})$ 控制。初值由中心化偏移确定且有界，由固定粗网格增量和起点值还可获得上确界的概率界，结合这种高概率连续模估计，Arzelà–Ascoli 给紧区间路径律紧。

</div>

<div data-mb-solution="ch141-ex04-answer" data-mb-for="ch141-ex04">

对 $R\ge2$，$m_R=\lfloor R/t\rfloor$ 后的变量构成尾过程，前 $\lfloor1/t\rfloor$ 个整数一直在补集并可保留作统一块，其温度位置不依赖 $R$，故条件支配常数一致。无条件尾部方差和

$$
\sum_{j>m_R}\mathbb EY_j^2=t\sum_{j>m_R}q_b(tj)\le C e^{-R}
$$

来自指数尾几何级数。设 $S_m=\sum_{m_R<j\le m}Y_j$，$S_\infty$ 为 $L^2$ 极限；Doob 最大界 $\mathbb E\sup|S_m|^2\le4\sum\mathbb EY_j^2$。节点处的尾部中心化高度为 $S_\infty-S_m$，线性插值最大模不超过相邻节点最大值，故最大值的平方期望 $\le2\mathbb E|S_\infty|^2+2\mathbb E\sup_m|S_m|^2\le10C e^{-R}$。由统一条件支配得条件最大平方界。取 $R=x\ge2$ 同理给定点二阶矩 $O(e^{-x})$，再由 Cauchy–Schwarz 与 Tonelli，条件积分尾期望 $\le C\int_R^\infty e^{-x/2}dx=O(e^{-R/2})$。

</div>

<div data-mb-solution="ch141-ex05-answer" data-mb-for="ch141-ex05">

令 $m=\lfloor x/t\rfloor$，单调性使 $t\sum_{j>m}p_b(tj)$ 与 $\int_x^\infty p_b$ 同时落在 $\int_{(m+1)t}^\infty p_b$ 和 $\int_{mt}^\infty p_b$ 之间，因此差模 $\le t p_b(mt)$。除以 $\sqrt t$ 得 $|Z_t-W_t|\le C\sqrt t e^{-x}$，因为 $mt\ge x-t$ 且 $b$ 有界；节点插值这一误差同样保持指数尾。每格的 $W_t$ 与其插值差至多 $\sqrt t|\xi_j-p_b(tj)|$，积分后 $\le t^{3/2}\sum_j|\xi_j-p_b(tj)|$，在条件事件下 $\le t^{3/2}(k+\mathbb E K)=O(\sqrt t)$。一致误差 $\le\sqrt t$ 也成立。

对每个整数紧区间选概率大于 $1-\epsilon2^{-j-2}$ 的紧集限制；用第4题选 $R_j\to\infty$ 使两个尾范数同时不超过 $1/j$ 的失败概率也 $\le\epsilon2^{-j-2}$。任意满足所有限制的序列，先在各有限区间作对角一致收敛抽取，再用两种尾范数统一趋零，得在全半轴一致及 $L^1$ 皆 Cauchy。$\mathcal X$ 完备（在 $C_0\oplus L^1$ 的对角像为闭），所以该限制集的闭包紧，概率至少 $1-\epsilon$。这证明 $\widetilde W_t$ 的 $\mathcal X$ 紧性；其与 $\widetilde Z_t$ 的范数差趋于零，故后者同样紧。

</div>

## 第一百四十二章

<div data-mb-solution="ch142-ex01-answer" data-mb-for="ch142-ex01">

$U_b(x)=B(p_b(x))$，由于 $p_b$ 连续下降至0，布朗运动的路径连续性及 $B(0)=0$ 给连续且趋零的路径。布朗运动的协方差 $\min(s,t)$ 给 $p_b(\max(x,y))$。由 $\mathbb E|U_b(x)|\le\sqrt{p_b(x)}\le C e^{-x/2}$，Tonelli 给 $\int|U_b|<\infty$ 几乎必然。还由 Minkowski，$\|\int_R^\infty U_b(x)dx\|_{L^2}\le\int_R^\infty\sqrt{p_b(x)}dx\to0$。有限区间积分的 Riemann 和因 $U_b$ 均方连续而在 $L^2$ 收敛，故约束第二分量为有限高斯线性组合的 $L^2$ 极限。与起始值和任意固定点观测组成向量时，每个线性组合也为如此极限，其方差和特征函数收敛至相应中心高斯；所以联合向量为高斯。

</div>

<div data-mb-solution="ch142-ex02-answer" data-mb-for="ch142-ex02">

$Y_1=U_b(0)$，由协方差核直接得 $\operatorname{Cov}(U_b(x),Y_1)=p_b(x)$；积分第二坐标的核，分割 $[0,x]$ 与 $(x,\infty)$ 得 $\operatorname{Cov}(U_b(x),Y_2)=xp_b(x)+H_b(x)$。在 $x=0$ 及对全轴再次积分，得到 $\operatorname{Var}(Y_1)=A,\operatorname{Cov}(Y_1,Y_2)=L,\operatorname{Var}(Y_2)=2C$，其中双积分在两个三角区域各贡献 $\int x p_b(x)dx$。所有交换由指数尾支配。故 $\operatorname{Cov}(Y)=\Sigma_b\succ0$。残差 $Z_b(x)=U_b(x)-v_b(x)^T\Sigma_b^{-1}Y$ 满足

$$
\operatorname{Cov}(Z_b(x),Y)=v_b(x)^T-v_b(x)^T\Sigma_b^{-1}\Sigma_b=0.
$$

展开两残差的乘积得原核减去 $v_b(x)^T\Sigma_b^{-1}v_b(y)$。联合高斯且交叉协方差为0，特征函数分解，故任何有限个残差点与 $Y$ 独立。由可数稠密点生成路径信息，由单调类定理及正文第142.4节的点值 Borel 生成性扩展至整个过程的独立性。

</div>

<div data-mb-solution="ch142-ex03-answer" data-mb-for="ch142-ex03">

$v_b(0)=(A,L)^T=\Sigma_b(1,0)^T$，所以 $Z_b(0)=U_b(0)-(1,0)Y=0$。由于 $v_b$ 的每个分量连续且指数可积，并且 $\int p_b=L,\int xp_b=C,\int H_b=C$，有 $\int v_b=(L,2C)^T=\Sigma_b(0,1)^T$。由第1题的路径绝对可积与该确定向量积分，直接得到

$$
\int_0^\infty Z_b=\int_0^\infty U_b-(0,1)Y=0.
$$

因此这两个约束对几乎每条路径精确成立，而不是仅知道形式协方差在对应方向为零。尤其第二项必须先确认过程的绝对积分存在，而非从每对固定点的协方差直接推断半轴积分可定义。

</div>

<div data-mb-solution="ch142-ex04-answer" data-mb-for="ch142-ex04">

第141章已证明插值路径 $\widetilde Z_t$ 的条件律在可分 Banach 空间 $\mathcal X$ 紧，由 Prokhorov 定理任意子列有进一步弱收敛子列。对任意有限位置，点值映射在 $\mathcal X$ 连续，其联合分布极限等于第140章已证明的中心高斯；由于插值和原过程一致差趋0，它们的点值极限也相同。由第2题，这正是 $Z_{b_0}$ 的有限维律。

取非负有理点的可数集合：任意连续函数 $z$ 的 $\sup|z-g|$ 对固定 $g$ 可在该稠密集取上确界；$\int|z-g|$ 可由每个整数有限区间上的有理网格 Riemann 和极限得到，再把区间取无穷。故范数球关于这些点值可测；由于可分性，全部开集为可数范数球之并，所以 $\mathcal X$ Borel 代数由有理点值生成（反向包含由点值映射连续性得出）。两个有相同有理点有限维分布的律因此相同。综上任意聚点都为 $Z_{b_0}$ 之律，从而全部序列在 $\mathcal X$ 范数拓扑下弱收敛。

</div>

<div data-mb-solution="ch142-ex05-answer" data-mb-for="ch142-ex05">

$a\in L^\infty$ 时，$\left|\int a g\right|\le\|a\|_\infty\|g\|_{L^1}$，所以积分测试在 $\mathcal X$ 连续。第4题的弱收敛及第141章的插值积分误差给原 $\int aZ_t$ 的条件分布趋于 $\int aZ_{b_0}$。在有限区间可把积分用分格上的权积分乘某格点 $Z_b$ 近似，误差的 $L^2$ 范数不超过区间长度乘以均方连续模及 $\|a\|_\infty$，远端误差的 $L^2$ 范数由 $\|a\|_\infty\int_R^\infty\sqrt{p_b}$ 控制。故它是高斯线性组合的 $L^2$ 极限，联合多个有界测试同理。由 $\sqrt{\mathbb E Z_b(x)^2}\le\sqrt{p_b(x)}$ 和 Cauchy–Schwarz，双积分协方差绝对可积，于是 Fubini 给 $\operatorname{Cov}(\int aZ_b,\int dZ_b)=\iint a(x)d(y)\mathcal K_b(x,y)dxdy$。

原分拆的部件数约束给出 $Z_t(0)=0$，原能量固定给 $\int Z_t=0$，因为 $\int H_t=t^2 n=C(b)=\int H_b$。线性插值保持起点并且其积分与原积分差趋0。点值及面积是 $\mathcal X$ 的连续线性泛函，所以弱极限中二者也必几乎必然为0。这一独立守恒验证与投影过程的具体表达完全一致。

</div>

## 第一百四十三章

<div data-mb-solution="ch143-ex01-answer" data-mb-for="ch143-ex01">

从截断定义和测试有界性，

$$
\|W_t-W_{\le,t}\|\le\sqrt t\|\psi\|_\infty\sum_{j>R_t}|\xi_j-p_j|
\le\sqrt t\|\psi\|_\infty(K_>+\mathbb E K_>).
$$

第137章给尾部 $\mathbb E K_>=O(1)$，且条件概率相对于原尾部配置的密度一致有界，故在原概率及条件概率下该差的 $L^1$ 范数都是 $O(\sqrt t)$。对联合缩放变量，单项协方差为 $t q_b(tj)(e(tj),\psi(tj))(e(tj),\psi(tj))^T$。被删除各矩阵项绝对值总和至多 $C t\sum_{j>R_t}(1+tj)^2p_j=O(t(1+\log(1/t))^2)=o(1)$；因此截断不改变联合中心极限矩阵。三阶矩和误差的上界不会因删去项而变大，仍可用第139章的中心特征函数展开。

</div>

<div data-mb-solution="ch143-ex02-answer" data-mb-for="ch143-ex02">

在整数反演基本域中，截断主体的测试因子为 $1-p_j+p_j\exp(i[\theta+j\varphi+\sqrt t u^T\psi(tj)])$。由第139章 $\sin^2(a+d)\ge\sin^2(a)/2-d^2$，总模界保留原无测试指数衰减（指数常数减半）乘 $C_u$，后者由 $t\sum_j q_b(tj)=O(1)$ 控制。截断主体含完整前 $L_t$ 个变量，故第135章低频高斯及高频指数界不变。换元 $\theta=\sqrt t v_1,\varphi=t^{3/2}v_2$ 后，Jacobi 行列式为 $t^2$，低频可用 $C_u e^{-c|v|^2}$ 作支配，高频总积分 $O(t^{-2}e^{-c/t})$。第1题给主频点态联合高斯极限，因此在缩放频率变量 $v$ 的 $L^1$ 误差趋零，乘目标相位 $e^{-iv^Tc_t}$ 不改变该误差。这就证明对任意整数目标统一。主项为

$$
\frac1{(2\pi)^2}\int e^{-iv^Tc_t}
\exp[-(v^T\Sigma_b v+2v^TB_bu+u^TC_b^\psi u)/2]\,dv.
$$

作实平移 $w=v+\Sigma_b^{-1}B_bu$，平方部分分为 $w^T\Sigma_b w+u^TV_bu$；相位提出 $e^{iu^TB_b^T\Sigma_b^{-1}c_t}$，其余积分为 $g_b(c_t)$。得到所求局部积分渐近式，且半正定 $V_b$ 允许退化。

</div>

<div data-mb-solution="ch143-ex03-answer" data-mb-for="ch143-ex03">

给定尾部，原概率下主体与其独立，因此条件事件要求主体和为 $(k-K_>,n-X_>)$。它的缩放偏移为 $c_t^*$，由目标中心条件、$\sqrt tK_>\to0$、$t^{3/2}X_>\to0$ 及相应均值估计，有 $c_t^*\to0$ 依概率。使用第2题的统一公式，并除以 $D_t/t^2$，

$$
\mathbb E[e^{iu^TW_{\le,t}} F_t\mid E_t]
=\mathbb E[F_t M_t]+o(1),\quad
M_t=\frac{g_b(c_t^*)e^{iu^TB_b^T\Sigma_b^{-1}c_t^*-u^TV_bu/2}}{D_t/t^2}.
$$

误差统一于 $|F_t|\le1$。完整局部极限给 $D_t/t^2=g_b(0)+o(1)$ 且分母有正下界；高斯密度及矩阵在紧参数内连续有界，故 $M_t$ 一致有界且依概率趋 $m=e^{-u^TV_{b_0}u/2}$，由有界性得 $\mathbb E|M_t-m|\to0$。于是对任意测试，$|\mathbb E[F_t M_t]-m\mathbb E F_t|\le\mathbb E|M_t-m|$。由第1题以及 $|e^{ia}-e^{ib}|\le |a-b|$，恢复完整主体 $W_t$ 不影响极限。第137章全变差收敛蕴含对所有模至多1的尾部可测测试，原与条件期望差不超过2倍尾部全变差距离，因而一致趋零，故右端也可采用条件尾期望。

</div>

<div data-mb-solution="ch143-ex04-answer" data-mb-for="ch143-ex04">

对固定截断 $a$，$Y_t^{(a)}$ 为前 $r$ 个极值逐坐标与 $a$ 取最大值，完全由 $y_j>a$ 的尾部配置决定。选择第3题的 $F_t=\exp(iv^TY_t^{(a)})$，第138章的联合极值弱收敛和该截断映射连续性给 $\mathbb E F_t\to\mathbb E e^{iv^TY^{(a)}}$。因此条件联合特征函数趋于 $e^{-u^TV_{b_0}u/2}\mathbb E e^{iv^TY^{(a)}}$，这是独立高斯和截断极值的联合特征函数，Lévy 定理给联合弱收敛。完整向量与截断向量不同的事件包含于 $\{Y_{t,r}<a\}$，故联合特征函数差模 $\le2\mathbb P(Y_{t,r}<a\mid E_t)$。当 $t$ 趋于零时，该概率的上极限为 $\mathbb P(Y_r\le a)=e^{-e^{-a}}\sum_{j<r}e^{-ja}/j!$，随 $a\to-\infty$ 趋零。极限截断向量的误差同理，先取 $t\to0$ 再让 $a\to-\infty$，得到完整联合特征函数收敛，仍是两个独立极限的乘积。

</div>

<div data-mb-solution="ch143-ex05-answer" data-mb-for="ch143-ex05">

第142章条件高度插值路径在 $\mathcal X$ 中紧，第138章有限极值向量在 $\mathbb R^r$ 紧，二者联合紧由边缘高概率紧集的乘积及并集界得到。任取联合弱聚点，用连续点值映射选任意有限 $x_i$，其离散中心统计对应 $\psi_i(x)=1_{\{x>x_i\}}$。第141章给插值和连续中心误差趋零，故第4题给这一有限点值向量与极值坐标联合趋于独立的投影高斯点值和 Poisson 极值向量。所有联合弱聚点遂在有限组有理点值及全部极值坐标上等同于独立乘积律。第142章已证明有理点值生成 $\mathcal X$ 的 Borel 代数；与欧氏坐标联合后生成可分乘积空间的 Borel 代数，因此由有限维柱集唯一性，任何联合弱聚点均为乘积律。联合紧性使全序列弱收敛到该唯一弱极限，并得到整个路径与有限极值向量独立。

</div>

## 第一百四十四章

<div data-mb-solution="ch144-ex01-answer" data-mb-for="ch144-ex01">

对 $x\ge0$，由于 $p_j\le t e^{-y_j}$，超过 $x$ 的网格尾和至多 $\lambda_t(x)\le t e^{-x}/(1-e^{-t})\le C e^{-x}$。独立 Bernoulli 变量的下降阶乘矩按相异下标展开，有 $\mathbb E (N_t(x))_r=\sum_{j_1,\ldots,j_r\ \rm distinct}\prod_i p_{j_i}\le\lambda_t(x)^r$。其在 $N_t(x)\ge r$ 时至少 $r!$，故原概率不超过 $C^r e^{-rx}/r!$。对于充分小 $t$，归一阈值 $x\ge0$ 对应温度 $(x+\ell_t)\ge1$，所以尾部补集包含前 $L_t$ 个连续整数。第141章的统一支配把原概率上界乘上一个固定常数，得到 $\mathbb P(Y_{t,r}>x\mid E_t)\le C_r e^{-rx}$，其中 $C_r$ 与 $x,t$ 无关。

</div>

<div data-mb-solution="ch144-ex02-answer" data-mb-for="ch144-ex02">

当 $0\le x\le\ell_t-1$，对应的尾部索引为 $j>R$, $R=\lfloor(\ell_t-x)/t\rfloor\ge L_t$。在该尾部 $tj\ge1$，并因 $b\in I$ 有 $p_j\ge c_I e^{b-tj}$。所以 $\mathbb EN_t(-x)\ge c_I e^{b-t(R+1)}/(1-e^{-t})\ge c' e^x$，最后利用 $t(R+1)\le\ell_t-x+t$ 与 $e^{b-\ell_t}=t$。独立性给

$$
\mathbb E e^{-N_t(-x)}
=\prod_{j>R}(1-p_j(1-e^{-1}))
\le\exp[-(1-e^{-1})\mathbb EN_t(-x)].
$$

所以 $N_t(-x)\le r-1$ 的原概率至多 $e^{r-1}\exp(-c e^x)$；未观测前 $L_t$ 块使条件概率也至多固定常数倍。若 $\ell_t-1<x\le\ell_t$，事件 $\{Y_{t,r}<-x\}$ 包含于在 $x_0=\ell_t-1$ 的对应负尾事件，且 $e^{x_0}\ge e^{-1}e^x$，将指数常数乘 $e^{-1}$ 后仍适用。若 $x>\ell_t$，事件不可能，因为 $J_r\ge0$。于是所有允许的阈值均满足 $C_r\exp(-c e^x)$。

</div>

<div data-mb-solution="ch144-ex03-answer" data-mb-for="ch144-ex03">

由尾积分，任意 $q>0$ 的绝对 $q$ 阶矩由两个可积尾函数控制，例如正向为 $\int_0^\infty q x^{q-1}C_re^{-rx}dx$，负向用双指数界。使用更高阶矩的统一估计即得每个固定多项式的一致可积性。对于 $0<s<r$，用指数尾积分，正向不超过 $1+\int_0^\infty s e^{sx}C_r e^{-rx}dx<\infty$，负向不超过1；$s<0$ 时交换正负方向，双指数尾积分对任何固定 $|s|$ 皆有限，$s=0$ 显然。取 $\delta>0$ 使 $(1+\delta)s<r$，即所需 $(1+\delta)$ 阶指数测试矩一致有界。第138章弱收敛结合上述一致可积性给各矩的收敛。极限变量 $Y_r=-\log S_r$，其中 $S_r$ 密度 $v^{r-1}e^{-v}/\Gamma(r)$，故

$$
\mathbb Ee^{sY_r}=\Gamma(r)^{-1}\int_0^\infty v^{r-s-1}e^{-v}dv=\frac{\Gamma(r-s)}{\Gamma(r)}
$$

对 $s<r$ 成立。在原点附近可求导得到所有多项式矩；当 $s\ge r$，积分在零处发散；对 $\min(e^{sy},M)$ 应用弱收敛后令 $M\to\infty$，可知条件指数矩趋 $+\infty$。对有限向量的多项式分别用更高边缘矩及 Hölder 估计得到一致可积性，从而联合矩也收敛。

</div>

<div data-mb-solution="ch144-ex04-answer" data-mb-for="ch144-ex04">

对 $x>0$，代换 $v=Nz$ 后对 $\int_0^1 z^{x-1}(1-z)^N dz$ 分部积分 $N$ 次，得到 $N^x N!/[x(x+1)\cdots(x+N)]$。原积分在 $N\to\infty$ 时趋 $\Gamma(x)$，因为 $(1-v/N)^N1_{[0,N]}(v)\le e^{-v}$ 且逐点趋之；对 $x$ 的一、二阶导数等价插入 $\log v$ 及其平方，在任何正参数紧区间内也可用可积函数支配，故导数同样收敛。对数导数分别为 $\log N-\sum_{j=0}^N(x+j)^{-1}$ 和 $\sum_{j=0}^N(x+j)^{-2}$。在整数 $r$ 处取极限，得到 $H_{r-1}-\gamma$、$\sum_{j=r}^\infty j^{-2}$。第3题的矩极限和 $(\log\mathbb E e^{sY_r})'|_{s=0}=-(\log\Gamma)'(r)$、二阶导数 $(\log\Gamma)''(r)$，给归一化极值均值 $\gamma-H_{r-1}$ 和方差 $\sum_{j=r}^\infty j^{-2}$。还原 $tJ_r=\ell_t+Y_{t,r}$ 仅改变均值的确定性中心项。若 $i<j$，第138章独立比率分解给 $Y_i-Y_j$ 独立于 $Y_j$，故 $\operatorname{Cov}(Y_i,Y_j)=\operatorname{Var}Y_j$；结合联合矩收敛，任意 $i,j$（包含相等）有 $\operatorname{Cov}(tJ_i,tJ_j\mid E_t)\to\sum_{\ell=\max(i,j)}^\infty\ell^{-2}$。

</div>

<div data-mb-solution="ch144-ex05-answer" data-mb-for="ch144-ex05">

将 $W_t$ 拆为 $W^{(1)}$（前 $L_t$ 个索引）及 $W^{(2)}$（其余）。第一部分补集包含 $L_t+1,\ldots,2L_t$，第二部分补集包含前 $L_t$。第141章对这两个块都给固定条件支配常数，因此 $\mathbb E[|W^{(i)}|^4\mid E_t]\le C\mathbb E|W^{(i)}|^4$。对独立中心化单项 $U_j=\sqrt t\psi(tj)(\xi_j-p_j)$，四阶矩展开有 $\mathbb E|\sum U_j|^4\le\sum\mathbb E U_j^4+3(\sum\mathbb E U_j^2)^2$，每个部分的四阶矩均由 $C t^2\sum p_j+3(C t\sum q_b(tj))^2=O(1)$ 控制（无限尾部可先在有限截断取极限）。再用 $|a+b|^4\le8(|a|^4+|b|^4)$ 给全体条件四阶矩统一界。第3题亦给极值条件四阶矩统一界，所以乘积 $W_tY_{t,r}$ 的条件二阶矩由 Cauchy–Schwarz 一致有界，即乘积族一致可积。由第143章联合独立弱收敛及截断连续映射，乘积期望趋 $\mathbb E W\,\mathbb E Y_r=0$。边缘均值亦收敛且 $\mathbb E W=0$，故协方差趋零；确定性中心 $\ell_t$ 不影响协方差，所以 $\operatorname{Cov}(W_t,tJ_r\mid E_t)\to0$。

</div>

## 第一百四十五章

<div data-mb-solution="ch145-ex01-answer" data-mb-for="ch145-ex01">

独立中心化项给 $\mathbb E Y_I=0$，$\operatorname{Cov}(Y_I)=t\sum_{j\in I_t}q_b(tj)e(tj)e(tj)^T=\Sigma_{I,t}$，无限和由独立中心化向量的二阶矩和有限保证 $L^2$ 收敛，几乎必然有限的成功集合及绝对收敛的确定性中心级数给出同一随机和。故 $\mathbb E\|Y_I\|^2=\operatorname{Tr}\Sigma_{I,t}=o(1)$，即 $L^2$ 收敛于0。给定总约束和观测统计量后，未观测区域的中心化缩放目标为

$$
\begin{pmatrix}\sqrt t(k-K_I-\mathbb EK_J)\\t^{3/2}(n-X_I-\mathbb EX_J)\end{pmatrix}
=c_t-Y_I .
$$

这里利用 $\mathbb EK=\mathbb EK_I+\mathbb EK_J$ 及能量均值同样可加。因此观测的平均值已经进入整体中心，不需要其均值本身在缩放后小；所要求的是中心化随机波动在相应尺度下趋于零。

</div>

<div data-mb-solution="ch145-ex02-answer" data-mb-for="ch145-ex02">

设保留块起点为 $j_0+1$，长度 $L_t$，定义 $X'_J=X_J-j_0K_J$。变换整数目标 $(a,d)\mapsto(a,d-j_0a)$ 是整数格双射；缩放中心变量变成 $U_tY_J$，$U_t=\left(\begin{smallmatrix}1&0\\-tj_0&1\end{smallmatrix}\right)$，其行列式1，及逆范数在有界 $tj_0$ 下均一致有界。连续块在新频率下恰有 $\theta+i\varphi$ 的连续整数相位，$i=1,\ldots,L_t$。块所在温度区间及 $b$ 有界使 $q_b$ 具有一致的正常数下界，所以第135章低频高斯包络和高频指数小的基本域界成立，剩余特征因子模至多1。新中心特征函数的三阶矩余项仍趋于零：从原三阶矩的非负项和中删去变量不增大上界，且 $U_t$ 范数有界。任选使 $tj_0$ 收敛的子列，则协方差趋 $U_0\Sigma_JU_0^T$，正定。整数 Fourier 反演换元、低频支配收敛及高频指数界给出新坐标的局部近似误差趋于零；目标所对应的 Fourier 相位因子模1，所以对所有目标统一。原中心目标 $y$ 在新坐标为 $U_ty$，局部极限主项的密度 $g_{U_0\Sigma_JU_0^T}(U_ty)$。因 $\det U_0=1$，$g_{U_0\Sigma_JU_0^T}(U_0y)=g_{\Sigma_J}(y)$；有界球上密度一致连续、球外因 $U_t$ 最小奇异值具有一致的正常数下界，故高斯尾可在扩大球半径时一致控制，故替换 $U_t$ 为 $U_0$ 的误差对所有 $y$ 一致趋于零。若完整序列局部极限公式失败，可对该子列再次抽取使 $tj_0$ 收敛，矛盾。因而得到原整数目标的完整一致局部极限。

</div>

<div data-mb-solution="ch145-ex03-answer" data-mb-for="ch145-ex03">

因完整缩放协方差趋 $\Sigma_{b_0}$，且小观测迹使 $\Sigma_{I,t}\to0$，故 $\Sigma_{J,t}\to\Sigma_{b_0}\succ0$，第2题适用。给定观测配置时，补集与之独立，精确条件密度为

$$
Z_t=\mathbb P(K_J=k-K_I,X_J=n-X_I)/\mathbb P(E_t).
$$

按第2题的局部极限定理，分子除 $t^2$ 为 $g_{\Sigma_{b_0}}(c_t-Y_I)+o(1)$，且误差一致于全部整数目标；分母除 $t^2$ 趋 $g_{\Sigma_{b_0}}(0)>0$。所以 $Z_t$ 一致有界，且由 $c_t\to0,Y_I\to0$ 依概率成立，连续密度给 $Z_t\to1$ 依概率。一致有界性使 $\mathbb E|Z_t-1|\to0$，由全变差的密度公式得到条件律与原律距离趋于零。密度本身由独立区域积分定义，观测集无限时仍可应用，只要整数和定义良好。

</div>

<div data-mb-solution="ch145-ex04-answer" data-mb-for="ch145-ex04">

至多 $r$ 个索引的集合有 $\operatorname{Tr}\Sigma_{I,t}\le rt\sup_x(1+x^2)q_b(x)=O_r(t)$，因为 $q_b(x)$ 在紧 $b$ 区间由指数包络支配。取 $r+1$ 个不交连续 $L_t$ 块，起点温度至多 $r$，最多 $r$ 个观测索引至多与 $r$ 个整数块相交，故至少一个完整保留。第3题适用任意这样的索引序列，若统一结论失败，取违反一致收敛的序列，其条件仍满足，矛盾。原观测向量为对应 Bernoulli 产品；若温度各自趋有限 $x_i$，成功率趋 $p_{b_0}(x_i)$；若某温度趋无穷，成功率趋于零。固定维数下产品律随各成功率连续变化，所以条件向量给同一独立 Bernoulli 极限，即使不同整数位置温度极限重合。此处只保证观测格点数量固定（或在其他条件下观测方差小），不是大块的无条件独立。

</div>

<div data-mb-solution="ch145-ex05-answer" data-mb-for="ch145-ex05">

对每个固定偏移图样，观测至多 $r$ 个不同索引，由第4题其条件出现概率一致接近原 Bernoulli 产品概率。温度偏移 $th_i\to0$ 且 $b\to b_0$，这些概率在 $tj\in[u,v]$ 上一致接近 $p_{b_0}(tj)^{r_1}(1-p_{b_0}(tj))^{r_0}$。因 $tn_t\to v-u$，离散平均由 Riemann 和收敛到该函数在 $[u,v]$ 上积分除长度。对经验频率的方差按 $j,\ell$ 双和展开：若二者涉及索引集不交，原概率独立，联合及边缘各依赖至多 $2r$ 个索引，故由一致产品近似其条件协方差为一致 $o(1)$。若重合，则 $\ell-j=h_i-h_{i'}$ 对某对偏移成立；对每个 $j$ 至多 $r^2$ 个 $\ell$，故这样的总对数为 $O(n_t)$，协方差模至多1。除以 $n_t^2$，非重合部分贡献 $o(1)$，重合部分 $O(1/n_t)\to0$。因此方差趋于零、均值趋上述积分，得到条件均方极限。

</div>

## 第一百四十六章

<div data-mb-solution="ch146-ex01-answer" data-mb-for="ch146-ex01">

任意非零 $v_0\in\mathbb R^2$ 给仿射函数 $v_0^Te(x)$，它的平方在任意正长度区间不能几乎处处为0。观测区 $[u,v]$ 与补集内的 $[v+1,v+2]$ 都有正长度，且 $q_{b_0}$ 在其中严格正，故对应 Gram 矩阵 $\Sigma_I,\Sigma_J$ 都严格正定，两者和为完整 $\Sigma$。由第139章 Riemann 和与紧参数指数尾包络，两区域缩放矩分别趋各自积分矩阵，统一三阶矩和删去变量仍 $O(\sqrt t)$，于是中心特征函数趋各高斯的特征函数，得到原概率下的中心极限定理。两部分独立来自索引不交。补集含起点温度在 $v+1$ 附近、长度 $L_t$ 的连续整数块，位置有统一上界，方差下界正。第145章局部极限条件均满足，得补集目标概率除 $t^2$ 一致近似 $g_{\Sigma_J}$。

</div>

<div data-mb-solution="ch146-ex02-answer" data-mb-for="ch146-ex02">

给定观测配置后，补集须承担 $(k-K_I,n-X_I)$，其中心缩放偏移为 $c_t-Y_I$。由补集局部极限，分子除 $t^2$ 等于 $g_{\Sigma_J}(c_t-Y_I)+o(1)$，误差与配置无关。完整事件概率除 $t^2$ 趋 $g_\Sigma(0)>0$，故条件密度 $Z_t$ 一致有界，并因 $c_t\to0$ 及高斯密度全局一致连续，得到

$$
\sup_{\mathcal O_t}\left|Z_t-
\frac{g_{\Sigma_J}(-Y_I)}{g_\Sigma(0)}\right|\to0 .
$$

近似密度权为 $R(Y_I)=\sqrt{\det\Sigma/\det\Sigma_J}\exp(-Y_I^T\Sigma_J^{-1}Y_I/2)$。因 $\mathbb E_I Z_t=1$，上述一致误差给 $\mathbb E_I R(Y_I)\to1$。将 $R(Y_I)$ 除以其正的精确期望，得到新概率密度，和真实密度的 $L^1$ 误差趋于零，由全变差公式知两律的距离趋于零。二者比较的是同一个随 $t$ 变化的离散观测配置空间。

</div>

<div data-mb-solution="ch146-ex03-answer" data-mb-for="ch146-ex03">

对有界连续 $\phi$，第2题将条件期望换成原期望 $\mathbb E[\phi(Y_I)R(Y_I)]$ 加 $o(1)$。测试函数与密度权的乘积连续有界，故由原中心极限定理趋 $\int\phi(y)g_{\Sigma_I}(y)g_{\Sigma_J}(-y)/g_\Sigma(0)dy$。密度归一性来自两个独立高斯密度卷积在0处的值；平方指数的精度矩阵为 $\Sigma_I^{-1}+\Sigma_J^{-1}$，故中心协方差 $C_E=(\Sigma_I^{-1}+\Sigma_J^{-1})^{-1}$。令 $A=\Sigma_I,B=\Sigma_J$，则 $A-A(A+B)^{-1}A=A(A+B)^{-1}B$，并且

$$
A(A+B)^{-1}B(A^{-1}+B^{-1})
=A(A+B)^{-1}(B+A)A^{-1}=I.
$$

故这两个矩阵表达均为 $C_E$；未使用 $A,B$ 交换。矩阵 $A(A+B)^{-1}A$ 严格正定，所以 $C_E\prec A$。在精确事件下 $Y_J=c_t-Y_I$ 且 $c_t\to0$，由 Slutsky 和连续映射，联合趋 $(G,-G)$，$G\sim\mathcal N(0,C_E)$，而非两个独立高斯。

</div>

<div data-mb-solution="ch146-ex04-answer" data-mb-for="ch146-ex04">

由第2题，$\mathbb E|Z_t-R(Y_I)|\to0$，故 $\mathbb E|Z_t-1|-\mathbb E|R(Y_I)-1|\to0$。后者因连续有界测试，趋于 $\mathbb E|R(G_I)-1|$，其中 $G_I\sim\mathcal N(0,\Sigma_I)$。总变差即其一半。$\Sigma_I,\Sigma_J$ 正定，故 $R(0)=\sqrt{\det\Sigma/\det\Sigma_J}>1$，远端趋于零，在满支撑高斯概率下不几乎处处等于1，所以距离极限严格正。又 $\mathbb E R(G_I)=1$ 且 $R(G_I)>0$ 几乎必然，绝对差期望的一半等于 $1-\mathbb E\min(R(G_I),1)<1$。作白化变换 $G_I=\Sigma_I^{1/2}Z$，$Z$ 为标准二维高斯，权重变成 $\sqrt{\det(I+H)}e^{-Z^THZ/2}$，其中 $H=\Sigma_I^{1/2}\Sigma_J^{-1}\Sigma_I^{1/2}$；正交对角化且 $Z$ 旋转不变，所以表达只依赖 $H$ 的两个特征值。若观测矩阵趋于零且 $\Sigma_J$ 趋正定矩阵，$H\to0$，权重逐点趋1且由 $\sqrt{\det(I+H)}$ 在该参数极限下一致控制，支配收敛给出距离常数趋于零。

</div>

<div data-mb-solution="ch146-ex05-answer" data-mb-for="ch146-ex05">

对固定 $w\in\mathbb R^2$，相互独立的中心化单项 $U_j=\sqrt t\,w^Te(tj)(\xi_j-p_b(tj))$ 在固定区间上系数受常数乘 $\sqrt t$ 支配。故 $\sum\mathbb E U_j^2=O(1)$、$\sum\mathbb E U_j^4=O(t)$（$O(t^{-1})$ 个变量），独立四阶矩展开得

$$
\mathbb E|w^TY_I|^4\le\sum\mathbb E U_j^4+3(\sum\mathbb E U_j^2)^2=O(1).
$$

第2题给出条件密度 $Z_t$ 一致有界，因此条件四阶矩也为 $O(1)$。取两个坐标方向并用 $\|Y_I\|^4\le2(Y_{I,1}^4+Y_{I,2}^4)$，证明向量条件矩一致界。故坐标一阶和任意二阶乘积一致可积（由四阶矩统一有界及 Cauchy–Schwarz 不等式）；从第3题弱极限取期望，得均值趋于零、协方差趋 $\Sigma_{I\mid E}$。而在条件事件中 $Y_J=c_t-Y_I$，$c_t$ 为确定向量，故 $\operatorname{Cov}(Y_J\mid E_t)=\operatorname{Cov}(Y_I\mid E_t)$、$\operatorname{Cov}(Y_I,Y_J\mid E_t)=-\operatorname{Cov}(Y_I\mid E_t)$ 精确成立。取极限即两个区域的方差及交叉协方差收敛，且中心均值 $\mathbb E[Y_J\mid E_t]\to0$。这不依赖对补集无限变量再做矩估计。

</div>

## 第一百四十七章

<div data-mb-solution="ch147-ex01-answer" data-mb-for="ch147-ex01">

由第146章，$Z_t=dQ_t/dP_t$ 与 $R(Y_I)$ 之差在全部配置上一致趋于零，且二者都在某固定 $[0,M]$ 中。函数 $\psi(z)=z\log z$ 在 $z>0$ 连续且随着 $z\downarrow0$ 趋于零，故置 $\psi(0)=0$ 后在闭区间有界并一致连续。因此 $\sup|\psi(Z_t)-\psi(R(Y_I))|\to0$，期望差也趋于零。又 $R$ 连续有界、$\psi\circ R$ 连续有界，原测度下的中心化块变量 $Y_I\Rightarrow G_A$ 使 $\mathbb E_{P_t}\psi(R(Y_I))\to\mathbb E\psi(R(G_A))$，于是 KL 的极限为 $\mathbb E[R(G_A)\log R(G_A)]$。因为 $R(y)g_A(y)=g_C(y)$，这是中心高斯 $g_C$ 相对 $g_A$ 的 KL；此高斯表达只用于极限计算，而原公式始终是离散配置密度上的积分。真实密度为0的配置在 KL 中贡献 $0\log0=0$，不造成正向奇异性。

</div>

<div data-mb-solution="ch147-ex02-answer" data-mb-for="ch147-ex02">

在 $G_C$ 下，$\log R(y)=\frac12\log(\det S/\det B)-\frac12 y^TB^{-1}y$。中心高斯的二次型期望等于协方差与矩阵的乘积的迹，故相对熵极限是 $\frac12[\log(\det S/\det B)-\operatorname{Tr}(B^{-1}C)]$。由第146章 $C=A S^{-1}B$，迹的循环性给 $\operatorname{Tr}(B^{-1}C)=\operatorname{Tr}(S^{-1}A)$。对 $M=B^{-1/2}AB^{-1/2}$（此处是严格正定对称矩阵），有 $S=B^{1/2}(I+M)B^{1/2}$，故 $\det S/\det B=\det(I+M)$，$\operatorname{Tr}(S^{-1}A)=\operatorname{Tr}((I+M)^{-1}M)$。把 $M$ 正交对角化，特征值为 $\lambda_1,\lambda_2>0$，得到相对熵的极限常数
$\frac12\sum_{i=1}^2[\log(1+\lambda_i)-\lambda_i/(1+\lambda_i)]$。括号中的函数在0为0，对 $\lambda>0$ 的导数 $\lambda/(1+\lambda)^2$ 严格正，故两项皆正。上述证明未假设 $A,B$ 可交换。

</div>

<div data-mb-solution="ch147-ex03-answer" data-mb-for="ch147-ex03">

对任意固定 $\alpha>0$，$z^\alpha$ 在闭有界区间 $[0,M]$ 连续有界，故由第1题同样的密度一致逼近和弱收敛，
$\mathbb E_{P_t}Z_t^\alpha\to\mathbb E R(G_A)^\alpha$。令 $M_0=B^{-1/2}AB^{-1/2}$、$V=B^{-1/2}G_A$，在 $M_0$ 的正交特征坐标中 $V_i$ 是独立方差 $\lambda_i$ 的中心高斯。完成一维高斯积分得 $\mathbb E e^{-\alpha V_i^2/2}=(1+\alpha\lambda_i)^{-1/2}$，故

$$
\mathbb E R(G_A)^\alpha=c^\alpha\prod_i(1+\alpha\lambda_i)^{-1/2},\qquad
c=(\det S/\det B)^{1/2}.
$$

极限严格正，取对数除 $\alpha-1$ 即

$$
D_\alpha(Q_t\Vert P_t)\to\frac{\alpha\log(\det S/\det B)-\sum_i\log(1+\alpha\lambda_i)}
{2(\alpha-1)} .
$$

$\alpha=1/2$ 的亲和度（不取对数）为 $c^{1/2}\prod_i(1+\lambda_i/2)^{-1/2}$。右侧散度公式的分子在 $\alpha=1$ 为0，导数为 $\log(\det S/\det B)-\sum_i\lambda_i/(1+\lambda_i)$，故其 $\alpha\to1$ 的极限与第2题相同。注意这里仅对已经得到的极限函数求极限；正向相对熵 的 $t\downarrow0$ 收敛另由第1题建立。

</div>

<div data-mb-solution="ch147-ex04-answer" data-mb-for="ch147-ex04">

选择 $v>\kappa_0=\int_0^\infty p_{b_0}(x)dx$，观测 $I_t=\{j:0<t j\le v\}$。由 Gibbs 参数的 Riemann 和，$t\mathbb EK\to\kappa_0$；中心条件 $\sqrt t(k-\mathbb EK)\to0$ 意味 $t(k-\mathbb EK)\to0$，故 $tk\to\kappa_0$。又 $t|I_t|=t\lfloor v/t\rfloor\to v$，对充分小 $t$ 有 $|I_t|>k$。原区域全部占据的配置具有严格正概率（所有有限 Bernoulli 参数严格正），但它已使部件数超过总约束 $k$，所以条件区域概率为0。于是 $P_t$ 不对 $Q_t$ 绝对连续，反向相对熵 无穷。正向 $Z_t$ 的绝对误差一致趋于零不意味着 $(Z_t-R)/R$ 一致趋于零，因为 $R(Y_I)$ 可能任意接近0；对数在0附近无界，所以不能据此换向使用相同的收敛论证。

</div>

<div data-mb-solution="ch147-ex05-answer" data-mb-for="ch147-ex05">

在固定温度宽度 $\ell>0$ 的区间中选长度 $L_t\sim\ell'/t$ 的连续索引块，其中 $0<\ell'<\ell$ 固定，且起点温度 $tj_0$ 有界。第145章的坐标变换 $(K,X)\mapsto(K,X-j_0K)$ 是整数格双射，其中心缩放矩阵 $U_t$ 及逆一致有界，沿收敛子列趋可逆线性变换的相应极限；行列式恒1。连续块的频率从 $\theta+j\varphi$ 变为 $\theta+i\varphi$ ($1\le i\le L_t$)，方差有一致正常数下界。原证明的低频 $e^{-c(L_t\theta^2+L_t^3\varphi^2)}$ 及高频 $e^{-c L_t}$ 界对实际长度成立；$L_t\asymp t^{-1}$ 使缩放后的低频支配、远尾指数小和二维 Fourier 反演都保持同样的 $t^2$ 格尺度。变换回原坐标的一致性也由同样的有界变换及高斯尾估计完成。固定若干不交温度区间的并（可含尾区），其协方差 Riemann 和收敛到相应积分；若观测区及互补区各含正宽度块，两矩阵正定，互补局部极限可用。原中心极限定理的高阶矩控制来自整个随机变量列的非负项和，删减变量不使其恶化。故精确比值 $Z_t$ 的局部极限仍在所有配置上一致收敛到 $R(Y_I)$，可依第1–3题的论证，得到相同的散度公式。无限区域的 Bernoulli 成功率可求和，几乎必为有限成功配置，所以整个配置的密度关系仍成立。

</div>

## 第一百四十八章

<div data-mb-solution="ch148-ex01-answer" data-mb-for="ch148-ex01">

全条件概率 $Q_t=P_t(\cdot\mid E_t)$ 的密度为 $\mathbf1_{E_t}/P_t(E_t)$，故在 $Q_t$ 下对数密度恒为 $-\log P_t(E_t)$，期望亦为该数。第135章中心二维局部极限给 $P_t(E_t)=t^2/(2\pi\sqrt{\det\Sigma})(1+o(1))$，所以
$D_{\rm KL}(Q_t\Vert P_t)=2\log(1/t)+\log(2\pi)+\frac12\log\det\Sigma+o(1)$。原配置块的产品密度为 $\prod_i P_{i,t}$；条件支持有限且在其中各实际边缘概率为正。逐点分解对数比
$\log(Q_t/\prod_i P_{i,t})=\log(Q_t/\prod_i Q_{i,t})+\sum_i\log(Q_{i,t}/P_{i,t})$，对 $Q_t$ 积分即

$$
-\log P_t(E_t)=D_{\rm KL}(Q_t\Vert\otimes_i Q_{i,t})+\sum_iD_{\rm KL}(Q_{i,t}\Vert P_{i,t}).
$$

每项边缘对数比的期望可只对边缘概率积分，即得相应的精确分解。

</div>

<div data-mb-solution="ch148-ex02-answer" data-mb-for="ch148-ex02">

由第147章（两个互补块各有正宽度），边缘相对熵的极限依次是 $\frac12[\log(\det S/\det B)-\operatorname{Tr}(S^{-1}A)]$ 和 $\frac12[\log(\det S/\det A)-\operatorname{Tr}(S^{-1}B)]$，其中 $S=A+B$。两者和为 $\frac12[2\log\det S-\log\det A-\log\det B-2]$，因迹之和为2。由第1题从全配置相对熵中减去这个和即得互信息

$$
\mathcal T_{2,t}=2\log(1/t)+\log(2\pi e)+\frac12\log\frac{\det A\det B}{\det S}+o(1).
$$

条件协方差 $C=A S^{-1} B$，故 $\det C=\det A\det B/\det S$。中心二维高斯密度的负对数是 $\log(2\pi)+\frac12\log\det C+\frac12 y^TC^{-1}y$，期望最后一项为 $\frac12\operatorname{Tr}(C^{-1}C)=1$。所以微分熵为 $\log(2\pi e)+\frac12\log\det C$，正是发散项之后的常数。此微分熵表达不是在原离散格点上直接取连续密度的对数，而是从统一 KL 计算推出的。

</div>

<div data-mb-solution="ch148-ex03-answer" data-mb-for="ch148-ex03">

原测度下两个配置块独立，故在 $W_I=w$ 与 $W_J=(k,n)-w$ 的事件中分别条件化，联合律仍为各自条件配置律的乘积。上述两事件的交集恰为 $W_I=w$ 且 $E_t$。令 $\pi_t(w)=Q_t(W_I=w)$。对条件支持中 $W_I(i)=w,W_J(j)=(k,n)-w$ 且 $\pi_t(w)>0$ 的配置，联合概率为 $\pi_t(w)Q_{I,t}(i\mid W_I=w)Q_{J,t}(j\mid W_J=(k,n)-w)$。第一边缘由第一配置决定 $w$，所以其概率恰是 $\pi_t(w)$ 乘其条件概率；第二边缘也唯一决定同一个 $w$，同样含因子 $\pi_t(w)$。因而联合比边缘乘积为 $1/\pi_t(w)$。取其对数和全条件期望，即互信息

$$
\mathcal T_{2,t}=-\sum_w\pi_t(w)\log\pi_t(w)=H(W_I\mid E_t).
$$

由第2题得所求熵为 $2\log(1/t)+\log(2\pi e)+\frac12\log\det C+o(1)$。其中 $2\log(1/t)$ 对应中心缩放整数格的单格体积 $t^2$，余项常数是相应高斯微分熵。这个推导依靠精确分解和 KL 一致密度控制，并未仅用弱收敛推断离散熵。

</div>

<div data-mb-solution="ch148-ex04-answer" data-mb-for="ch148-ex04">

当每块与其补区域均含固定正宽度区间，且块数固定 $r\ge2$，缩放协方差 $A_i$ 与 $S-A_i$ 均正定。第147章给每个边缘相对熵极限
$D_i=\frac12[\log(\det S/\det(S-A_i))-\operatorname{Tr}(S^{-1}A_i)]$。求和得到

$$
\sum_iD_i=\frac12[r\log\det S-\sum_i\log\det(S-A_i)-2],
$$

因为 $\sum_i A_i=S$ 所以迹和是 $\operatorname{Tr}(S^{-1}S)=2$，不依赖块数。由第1题扣除这些边缘常数得

$$
\mathcal T_{r,t}=2\log(1/t)+\log(2\pi e)+
\frac12\log\frac{\prod_i\det(S-A_i)}{(\det S)^{r-1}}+o(1).
$$

每个边缘信息代价有限，只有跨块关联的部分保留总条件事件概率的对数发散项；块数虽影响有限常数，不改变格约束概率的领先量级。在 $r=2$ 时分子为 $\det B\det A$，分母为 $\det S$，和第2题相符。

</div>

<div data-mb-solution="ch148-ex05-answer" data-mb-for="ch148-ex05">

假设两观测块及其剩余区域均为固定有限区间的并（允许无穷尾部），且分别含正长度区间；在两观测块联合空间，原律为 $P_{I,t}\otimes P_{J,t}$。精确对数拆分给
$\mathcal I_t=D_{\rm KL}(Q_{IJ,t}\Vert P_{IJ,t})-D_{\rm KL}(Q_{I,t}\Vert P_{I,t})-D_{\rm KL}(Q_{J,t}\Vert P_{J,t})$。三块协方差 $A,B,C_0\succ0$，$S=A+B+C_0$。第147章给联合相对熵的极限常数 $\frac12[\log(\det S/\det C_0)-\operatorname{Tr}(S^{-1}(A+B))]$；两个边缘常数的补矩阵分别为 $B+C_0$、$A+C_0$，迹分别为 $\operatorname{Tr}(S^{-1}A),\operatorname{Tr}(S^{-1}B)$。相减时迹恰消去，得到

$$
\lim\mathcal I_t=\frac12\log\frac{\det(A+C_0)\det(B+C_0)}
{\det S\det C_0}.
$$

为证明严格正，设 $H_s=C_0+sA$，因 $B\succ0$，有 $H_s^{-1}-(H_s+B)^{-1}\succ0$：以 $H_s^{-1/2}BH_s^{-1/2}\succ0$ 作对角化，其 $I-(I+H_s^{-1/2}BH_s^{-1/2})^{-1}\succ0$，再作相应的合同变换即得。对 $A\succ0$，上述差与 $A$ 的乘积的迹由合同变换知严格为正。行列式对数导数为 $\operatorname{Tr}(H_s^{-1}A)$，另一矩阵对应 $(H_s+B)^{-1}A$；对二者之差从0积分到1，恰为上式对数比。故该比大于1、极限严格正。若 $C_0=0$ 则上述联合密度校正所需的补协方差正定条件失效，不能代入这条公式，应改用互补块的发散公式。

</div>


## 第一百四十九章

<div data-mb-solution="ch149-ex01-answer" data-mb-for="ch149-ex01">

设 $\lambda=P+Q$，而 $\nu$ 是另一有限共同支配测度。记 $\widetilde p=dP/d\nu,\widetilde q=dQ/d\nu$，则 $d\lambda/d\nu=\widetilde p+\widetilde q$。在 $\widetilde p+\widetilde q>0$ 的地方，链式 Radon–Nikodym 关系给 $p=dP/d\lambda=\widetilde p/(\widetilde p+\widetilde q)$ 和相应 $q$；齐次性给

$$
(\widetilde p+\widetilde q)\Phi_f(p,q)=\Phi_f(\widetilde p,\widetilde q).
$$

在两密度都为0处右边也是0。因此换测度后积分相同，包括无穷情形。

取 Lebesgue 分解 $P=rQ+P^\perp$，选 $Q$ 零测集 $N$ 支撑 $P^\perp$。在 $N^c$ 使用共同支配测度 $Q$，密度为 $r,1$，透视值 $f(r)$；在 $N$ 使用 $P^\perp$，密度为 $1,0$，透视值 $f_\infty$，因此 $D_f(P\Vert Q)=\int f(r)dQ+P^\perp(X) f_\infty$。若奇异质量为零，该部分积分定义为0。若把生成函数变为 $g(s)=f(s)-c(s-1)$，则 $g_\infty=f_\infty-c$（无穷减有限仍无穷），每个透视值相应改变 $-c(p-q)$；其绝对值可积，积分为 $-c(P(X)-Q(X))=0$，故原生成函数的透视值负部可积，即使正部积分无穷亦可作这一归一化。当 $c$ 取 $f$ 在1的支撑斜率时 $g\ge0$，且仍在1归零，所以可以采用正文规范而不改变散度。

</div>

<div data-mb-solution="ch149-ex02-answer" data-mb-for="ch149-ex02">

全变差对应 $f(s)=|s-1|/2$，有 $f(0)=1/2,f_\infty=1/2$，绝对连续透视为 $q|p/q-1|/2=|p-q|/2$，在 $q=0$ 也是 $p/2$，所以积分为 $\frac12\int|p-q|d\lambda$。

Hellinger 平方对应 $f(s)=(\sqrt s-1)^2/2$，$f(0)=1/2$，$f(s)/s=(1-1/\sqrt s)^2/2\to1/2$。其透视始终为 $(\sqrt p-\sqrt q)^2/2$。相对熵对应 $f(s)=s\log s-s+1$，$f(0)=1$，$f(s)/s=\log s-1+1/s\to+\infty$；若无奇异部分，$\int(r-1)dQ=0$，故为 $\int r\log r\,dQ$，否则正奇异质量导致 $+\infty$。

当 $P\perp Q$，Lebesgue 分解中 $r=0$、$P^\perp(X)=1$，所以散度统一为 $f(0)+f_\infty$，前三者分别为1、1、无穷。若错误只积分 $f(r)$，这三个例会分别给 $1/2,1/2,1$，漏掉全部 $P$ 质量的奇异贡献，因此不等于正确的概率散度。

</div>

<div data-mb-solution="ch149-ex03-answer" data-mb-for="ch149-ex03">

对每个正有理数 $r$ 取有限支撑斜率 $a_r\in\partial f(r)$，截距 $b_r=f(r)-r a_r$，另取零支撑线。由支撑线定义，每条 $\ell_r(s)=a_rs+b_r\le f(s)$。在固定 $s>0$ 的紧正邻域，支撑斜率受端点割线夹逼而有界；取有理序列 $r\to s$，由内部连续性，$\ell_r(s)=f(r)+a_r(s-r)\to f(s)$。所以内部上确界等于 $f(s)$。

在端点处若 $f(0)<\infty$，由凸性在 $[0,R]$ 的弦上界给 $\limsup_{r\downarrow0}f(r)\le f(0)$，下半连续给反向，故极限相等。再由 $a_r\le(f(R)-f(r))/(R-r)$，知 $a_r$ 的上界在小 $r$ 有限，因此 $\liminf(f(r)-r a_r)\ge f(0)$。若 $f(0)=\infty$，下半连续性给 $f(r)\to\infty$，上面的斜率上界最终为负，所以 $f(r)-r a_r\ge f(r)\to\infty$。两种情形皆得 $\sup_r b_r=f(0)$。

对任一支撑线有 $a_r\le\lim_{s\to\infty}f(s)/s=f_\infty$。而对 $r>1$，由 $\ell_r(1)\le f(1)=0$，得 $a_r\ge f(r)/(r-1)$，右边沿有理数趋无穷时趋于 $f_\infty$，包括无穷情形。故斜率上确界恰为 $f_\infty$。

因此当 $q>0$ 时，$\sup_j(a_jp+b_jq)=qf(p/q)$；当 $q=0,p>0$ 时等于 $p f_\infty$；原点为0。透视函数作为可数仿射函数的上确界联合凸且下半连续。对有限次概率混合，选共同支配测度（例如全部概率之和），各混合密度为对应凸组合；逐点凸性再积分（零权重项省略）给 $D_f(\sum_i\theta_iP_i\Vert\sum_i\theta_iQ_i)\le\sum_i\theta_iD_f(P_i\Vert Q_i)$。

</div>

<div data-mb-solution="ch149-ex04-answer" data-mb-for="ch149-ex04">

由支撑线表示，任意有限分割块 $A$ 满足

$$
\Phi_f(P(A),Q(A))=\sup_j\int_A(a_jp+b_jq)d\lambda
\le\int_A\sup_j(a_jp+b_jq)d\lambda.
$$

求和得分割散度不超过完整散度。若 $A$ 进一步分为有限个 $B_i$，则 $\Phi_f(P(A),Q(A))=\sup_j\sum_i[a_jP(B_i)+b_jQ(B_i)]\le\sum_i\Phi_f(P(B_i),Q(B_i))$，所以细化散度非减。

取 $\Phi_N=\max_{0\le j\le N}(a_jp+b_jq)$，其中0为零线，故非负且 $\Phi_N$ 随 $N$ 非减趋 $\Phi_f$。按最先实现最大值的编号 $j$ 定义 $A_j=\{\Phi_N=a_jp+b_jq,\ a_ip+b_iq<\Phi_N\ (i<j)\}$；这些可测集合互不交、并为全空间（可忽略空块）。在每块上 $\Phi_N=a_jp+b_jq$，因此

$$
\int\Phi_Nd\lambda
=\sum_j[a_jP(A_j)+b_jQ(A_j)]\le\sum_j\Phi_f(P(A_j),Q(A_j)).
$$

由单调收敛，左边趋 $D_f$（可能无穷），故有限分割散度上确界至少为 $D_f$；结合上界即得等式。这些由最大线编号得到的分割并不一定彼此细化，但若需递增细化序列，可取前 $N$ 个分割的共同细化，由细化单调性仍达到同一极限。

</div>

<div data-mb-solution="ch149-ex05-answer" data-mb-for="ch149-ex05">

若 $T:X\to Y$ 可测，$Y$ 的任意有限分割 $\{B_i\}$ 拉回为 $X$ 的有限分割 $\{T^{-1}B_i\}$，而 $(T_*P)(B_i)=P(T^{-1}B_i)$，对 $Q$ 同理。各输出分割散度因此等于某个输入分割散度，不超过完整输入散度。对全部有限输出分割取上确界，由第4题给 $D_f(T_*P\Vert T_*Q)\le D_f(P\Vert Q)$。

对于一般 Markov 核 $K(x,dy)$，令 $\lambda=P+Q$，构造 $\widetilde\lambda(dx,dy)=\lambda(dx)K(x,dy)$。联合概率 $\mathbf P(dx,dy)=P(dx)K(x,dy)$ 和 $\mathbf Q$ 的密度分别为 $p(x),q(x)$：在矩形上例如 $\mathbf P(A\times B)=\int_Ap(x)K(x,B)d\lambda(x)$，由第7章有限测度在生成矩形上的唯一性推广（这里的联合测度按正文第5节的核积分构造，并非独立积测度）。故联合散度的透视积分为 $\int_X\int_Y\Phi_f(p(x),q(x))K(x,dy)d\lambda(x)=\int_X\Phi_f(p,q)d\lambda$，等于输入散度；非负被积函数允许 Tonelli 及无穷值。对乘积空间输出坐标作投影，使用确定性数据处理，得到 $D_f(PK\Vert QK)\le D_f(\mathbf P\Vert\mathbf Q)=D_f(P\Vert Q)$。该论证无需正则条件分布或绝对连续性。

</div>

## 第一百五十章

<div data-mb-solution="ch150-ex01-answer" data-mb-for="ch150-ex01">

在 $\mathbf Q(dx,dy)=Q(dx)K(x,dy)$ 下，联合概率 $\mathbf P=P(dx)K(x,dy)$ 相对于 $\mathbf Q$ 的密度为 $r(x)=dP/dQ$，在矩形上用核积分直接检验。因为输出边缘是投影，$P_Y\ll Q_Y$。令 $s=dP_Y/dQ_Y$，则任意输出集合 $B$ 有

$$
\mathbb E_{\mathbf Q}[{\bf1}_{Y\in B}r(X)]=P_Y(B)
=\mathbb E_{\mathbf Q}[{\bf1}_{Y\in B}s(Y)].
$$

且 $s(Y)$ 非负可积、$\sigma(Y)$ 可测，故是 $r(X)$ 在 $\sigma(Y)$ 上的条件期望。第149章给 $f$ 的可数仿射支撑线 $\ell_j$。即使 $f(r)$ 不可积，也可令其非负条件期望为截断变量 $f(r)\wedge m$ 的条件期望的递增极限（合并可数个例外零集，在其上将所有截断版本统一取零）；由单调收敛，它满足各输出事件上的积分等式。因为 $r$ 可积，$\ell_j(r)$ 可积且不超过 $f(r)$。若条件期望在某个输出事件上违反该不等式，则积分刻画将导致矛盾，故条件期望的单调性给 $\mathbb E_{\mathbf Q}[f(r)\mid Y]\ge a_j\mathbb E_{\mathbf Q}[r\mid Y]+b_j=\ell_j(s)$；除去上述可数族不等式的例外零集后取上确界，得 $\mathbb E_{\mathbf Q}[f(r)\mid Y]\ge f(s)$。积分给 $D_f(P\Vert Q)\ge D_f(P_Y\Vert Q_Y)$。

</div>

<div data-mb-solution="ch150-ex02-answer" data-mb-for="ch150-ex02">

若 $r(X)=s(Y)$ 几乎处处，两种散度都是同一函数在 $\mathbf Q$ 下的积分，故等号成立。反之若两散度有限相等，则条件 Jensen 的非负差 $\mathbb E[f(r)\mid Y]-f(s)$ 的积分为0，因此几乎处处为0。$s=0$ 时，因 $r\ge0$ 且 $\mathbb E[r\mid Y]=s$，有 $\mathbb E[{\bf1}_{s=0}r]=0$，故 $r=0$ 几乎处处于这一事件。

对正 $s$，取左导数 $c(s)$ 为支撑斜率；它在任何紧正区间有界且可测。令 $E_N=\{1/N\le s\le N\}$，在这个输出可测事件上 $\mathbb E[{\bf1}_{E_N}c(s)(r-s)]=0$，由于系数有界，积分由 $r,s$ 可积保证。支撑线亏损 $\Delta=f(r)-f(s)-c(s)(r-s)$ 非负，若 $r\ne s$ 且两者有限，则严格凸性给严格正；若 $f(r)$ 无穷，散度有限性使该事件零测。条件 Jensen 差为0，故 $\mathbb E[{\bf1}_{E_N}(f(r)-f(s))]=0$，连同上式得 $\mathbb E[{\bf1}_{E_N}\Delta]=0$，于是 $r=s$ 几乎处处于 $E_N$。因 $s$ 有限几乎处处，取并集覆盖正 $s$，结合零事件即得全局等式。该证明使用了严格凸性及散度有限性。

</div>

<div data-mb-solution="ch150-ex03-answer" data-mb-for="ch150-ex03">

在正文输入空间假设下，第15章给参考联合律 $\mathbf Q$ 中的反向条件核 $R(y,dx)$，满足 $\mathbf Q(dx,dy)=Q_Y(dy)R(y,dx)$。对输入坐标取边缘则 $Q_YR=Q$。若有限严格凸散度的数据处理不等式取等，上一题给 $r(X)=s(Y)$ 几乎处处，所以

$$
\mathbf P(dx,dy)=r(x)\mathbf Q(dx,dy)
=s(y)Q_Y(dy)R(y,dx)=P_Y(dy)R(y,dx).
$$

取边缘得到 $P_YR=P$。若反向核在 $Q_Y$ 的零测集合上改了版本，$P_Y$ 也在其中零测，两个输入边缘仍不变。反过来若存在任意共同恢复核 $\widetilde R$ 使 $P_Y\widetilde R=P,Q_Y\widetilde R=Q$，利用第149章数据处理两次，

$$
D_f(P\Vert Q)=D_f(P_Y\widetilde R\Vert Q_Y\widetilde R)
\le D_f(P_Y\Vert Q_Y)\le D_f(P\Vert Q).
$$

故等号成立。在有限严格凸散度条件下再运用上一题，亦可得到似然比相等。共同恢复核不依赖识别此样本来自 $P$ 还是 $Q$，因而确实是对二概率区分信息的充分性条件。

</div>

<div data-mb-solution="ch150-ex04-answer" data-mb-for="ch150-ex04">

保留第3节关于输入空间的假设，令 $\widetilde{\mathbf P}=P_Y(dy)R(y,dx)=s(y)\mathbf Q(dx,dy)$，而 $\mathbf P=r(x)\mathbf Q$。由条件均值式，在 $s(Y)=0$ 的事件 $r(X)=0$ 几乎处处，故 $\mathbf P\ll\widetilde{\mathbf P}$，密度比在 $s>0$ 处为 $r/s$。假设输入 KL 有限，则数据处理给输出 KL 有限。$\mathbb E_{\mathbf P}|\log r(X)|<\infty$，因为正部分等于相对 $Q$ 的 $r\log r$ 正部分积分、有限，负部分由 $-u\log u\le1/e$ 控制；同样 $\mathbb E_{\mathbf P}|\log s(Y)|=\int |\log s|dP_Y<\infty$。所以可以无歧义拆分对数比积分：

$$
\begin{aligned}
D_{\rm KL}(\mathbf P\Vert\widetilde{\mathbf P})
&=\mathbb E_{\mathbf P}[\log r(X)-\log s(Y)]\\
&=D_{\rm KL}(P\Vert Q)-D_{\rm KL}(P_Y\Vert Q_Y).
\end{aligned}
$$

由第48章 Pinsker 不等式，$\mathbf P$ 与 $\widetilde{\mathbf P}$ 的全变差至多右侧损失的一半开平方。取输入边缘不增加全变差（或从第149章全变差为凸散度及数据处理得），因此 $\widetilde P=P_YR$ 满足

$$
d_{\rm TV}(P,\widetilde P)\le\sqrt{[D_{\rm KL}(P\Vert Q)-D_{\rm KL}(P_Y\Vert Q_Y)]/2}.
$$

参考核定义给 $Q_YR=Q$ 精确成立。这一证书不声称反向控制熵损失。

</div>

<div data-mb-solution="ch150-ex05-answer" data-mb-for="ch150-ex05">

输入 $P=(3/4,1/4)$，$Q=(1/2,1/2)$，核 $K$ 的两行分别为 $(4/5,1/5)$ 和 $(1/5,4/5)$。故 $P_Y$ 首坐标为 $(3/4)(4/5)+(1/4)(1/5)=13/20$，另一为 $7/20$；$Q_Y=(1/2,1/2)$。参考反向核由 $R(y,x)=Q(x)K(x,y)/Q_Y(y)=K(x,y)$ 得 $R=K^T=K$，所以 $\widetilde P=P_Y R$ 首坐标 $(13/20)(4/5)+(7/20)(1/5)=59/100$、另一为 $41/100$。实际全变差为 $|75/100-59/100|=4/25=0.16$。

相对熵损失为

$$
\Delta=\frac34\log\frac32+\frac14\log\frac12
-\frac{13}{20}\log\frac{13}{10}-\frac7{20}\log\frac7{10}
\approx0.0851115.
$$

因此 $\sqrt{\Delta/2}\approx0.20629>0.16$，与恢复上界相符。也可不靠近似值证实严格大于：对 $r\in[1/2,3/2]$，生成函数 $f(r)=r\log r-r+1$ 的二阶导数 $1/r\ge2/3$，故条件 Jensen 损失 $\Delta\ge\frac13\mathbb E_{\mathbf Q}[(r-s)^2]$。本例参考联合律下两条件分别为 $(4/5,1/5)$ 与 $(1/5,4/5)$，输入似然比为 $3/2,1/2$，两个条件方差均为 $(4/5)(1/5)(3/2-1/2)^2=4/25$，故 $\Delta\ge4/75>2(4/25)^2=32/625$。由此严格验证 $0.16<\sqrt{\Delta/2}$，无须依赖舍入后的对数值。

</div>

## 第一百五十一章

<div data-mb-solution="ch151-ex01-answer" data-mb-for="ch151-ex01">

取 $U$ 为 $[0,1]$ 上的均匀变量。第一份联合律是 $U\mapsto(U,U)$ 的推送，第二份是 $U\mapsto(U,1-U)$ 的推送，两个映射都 Borel 可测。第一坐标都等于 $U$，而 $P(1-U\le t)=P(U\ge1-t)=t$ 对 $0\le t\le1$ 成立，所以第二坐标也均匀。

第一份联合律给该事件概率 $P(U\le1/2)=1/2$。第二份要求同时有 $U\le1/2$ 与 $U\ge1/2$，概率为零。扩张定理需要给定所有有限指标子集上的联合律及彼此的投影相容性。在两个坐标的例子中，两个单坐标边缘确定不了二坐标的联合律。

</div>

<div data-mb-solution="ch151-ex02-answer" data-mb-for="ch151-ex02">

若 $m$ 是前测度，对递减至空集的 $C_n$ 令 $B_n=C_n\setminus C_{n+1}$。它们两两不交，并且 $C_N=\bigsqcup_{n\ge N} B_n$。前测度的可数可加性给 $m(C_N)=\sum_{n\ge N}m(B_n)$。因为整项和 $m(C_1)$ 不超过有限总质量，尾和趋于零。若允许 $m(C_1)=\infty$，每个尾和都可能是无穷，例如自然数计数测度的尾集 $\{N,N+1,\ldots\}$。

反向，若 $A=\bigsqcup_{n\ge1}A_n$ 且 $A,A_n$ 都在代数中，则 $C_N=A\setminus\bigcup_{n\le N}A_n$ 在代数中且递减至空集。有限可加性给 $m(A)=\sum_{n\le N}m(A_n)+m(C_N)$。令 $N\to\infty$，从上连续性使最后一项趋于零，得到前测度条件。

</div>

<div data-mb-solution="ch151-ex03-answer" data-mb-for="ch151-ex03">

对每个 $r\in\mathbb Q$，由柱事件的可数坐标表示，将 $\{g<r\}$ 写成 $\pi_{J_r}^{-1}(B_r)$，其中 $J_r$ 至多可数，$B_r\in\Sigma_{J_r}$。令 $J=\bigcup_{r\in\mathbb Q}J_r$。在 $J$ 上坐标相同的两点对每个有理水平集的归属相同，所以它们的 $g$ 值相等。否则两个不同实数之间存在一个有理数。

固定基点 $z\in E_I$。令 $s:E_J\to E_I$ 把 $J$ 内坐标留作输入，其他坐标补为 $z_i$。任一有限柱集在 $s$ 下的逆像只依赖该有限指标集与 $J$ 的交，而且其底集 Borel，因为补固定坐标的有限积映射连续。所以 $s$ 对柱 $\sigma$ 代数可测，$h=g\circ s$ 可测。$x$ 和 $s(\pi_J(x))$ 在 $J$ 上相同，由前段知 $g(x)=h(\pi_J(x))$。

</div>

<div data-mb-solution="ch151-ex04-answer" data-mb-for="ch151-ex04">

在 $[0,1]^3$ 上，$x_3\le1/2$ 等价于 $u_1,u_2,u_3\ge0$ 且 $u_1+u_2+u_3\le1/2$，三个上界 $1$ 在这里自动满足。对任意 $0\le t\le1$，固定第一个坐标 $u_1\in[0,t]$，其余两个坐标组成面积为 $(t-u_1)^2/2$ 的直角三角形。积分得体积 $t^3/6$，所以所求概率为 $(1/2)^3/6=1/48$。

前 $n$ 个所问增量是 $u_2,\ldots,u_{n+1}$ 的坐标投影，按模型的有限维构造相互独立且都均匀。它们都至多为 $q$ 的柱事件概率为 $q^n$。这些柱事件随 $n$ 递减，交集就是所有增量都满足上界的事件。用轨迹概率的从上连续性，得到交集概率 $\lim_{n\to\infty}q^n=0$。

</div>

<div data-mb-solution="ch151-ex05-answer" data-mb-for="ch151-ex05">

对任意可数 $J\subseteq I$，选 $i\in I\setminus J$，把 $x_i$ 翻转，其他坐标保持原值。所得两条轨迹在 $J$ 上一致，只有原轨迹属于 $\{x\}$。因此这个单点无法由任何可数坐标决定，故不在 $\Sigma_I$。

另一方面，选互异指标 $i_1,i_2,\ldots$，令 $A_n=\{y:y_{i_j}=x_{i_j}\ (1\le j\le n)\}$。每个 $A_n$ 是概率 $2^{-n}$ 的柱集，而且递减。于是 $A=\bigcap_n A_n\in\Sigma_I$ 且 $\mu(A)=\lim_n2^{-n}=0$，而 $\{x\}\subseteq A$。完备化加入柱可测零集的所有子集，故其中每个给定单点都可测，质量为零。

</div>
