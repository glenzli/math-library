# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 先设 $a\mid b$ 且 $b\mid a$。若 $a=0$，命题 1.3 给出 $b=0$，于是 $b=a$。若 $a\ne0$，由定义 1.1，有整数 $r,s$ 使 $b=ar$、$a=bs$。代入得 $a=ars$，即 $a(1-rs)=0$。由于 $a\ne0$，所以 $rs=1$。按定义 1.6，$r$ 是单位；再由命题 1.7，$r=1$ 或 $r=-1$。代回 $b=ar$，得到 $b=a$ 或 $b=-a$。

反过来，若 $b=a$，两个整除关系都由乘数 $1$ 给出；若 $b=-a$，则 $b=(-1)a$ 且 $a=(-1)b$，两个整除关系都由乘数 $-1$ 给出。这也包括 $a=b=0$。如果 $a,b$ 都是正整数，$b=-a$ 不可能，因此互相整除当且仅当 $a=b$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 设整数 $d$ 同时整除 $2t+1$ 与 $3t+2$。把第二个式子乘 $2$，再减去第一个式子的 $3$ 倍，含 $t$ 的项恰好抵消：
$$
2(3t+2)-3(2t+1)=1.
$$
由命题 1.4 第 2 条，$d\mid1$。依定义 1.6 和命题 1.7，$d$ 只能是 $1$ 或 $-1$。反过来，对任意整数 $z$，都有 $z=1\cdot z=(-1)(-z)$，所以 $1$ 和 $-1$ 都整除这两个数。故整数公因子恰为这两个。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 若 $n$ 是素数，按定义 1.8，它的正因子只有 $1$ 和 $n$。任何整除 $n$ 的素数都是至少为 $2$ 的正因子，不能是 $1$，因而只能是 $n$。

反过来，设每一个整除 $n$ 的素数都等于 $n$。由于 $n\ge2$，定理 1.12 保证至少有一个素数 $p$ 整除 $n$。按假设 $p=n$，故 $n$ 是素数。

放宽为 $n\ge1$ 后，$n=1$ 是反例。按命题 1.3，整除 $1$ 的正整数只能是 $1$，所以没有素数整除 $1$。“每一个整除 $1$ 的素数都等于 $1$”没有反例，因而为真；但按定义 1.8，$1$ 不是素数。此时定理 1.12 的条件不满足，不能用它推出素因子存在。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 把所有不超过 $B$ 的素数放进表中。这些素数都属于有限集 $\{1,2,\ldots,B\}$，所以表是有限的；当 $B=1$ 时，表为空，也符合定理 1.13 的条件。

由定理 1.13，有一个不在这张表中的素数 $p$。若 $p\le B$，按这张表的选取方式，$p$ 就应在表中。因此 $p>B$。之所以能从“表外”推出“大于 $B$”，是因为这张表没有漏掉任何不超过 $B$ 的素数。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 取 $M=2\cdot3\cdots(r+1)$。当 $r=1$ 时，这个乘积只有一项 $2$。对每个满足 $2\le j\le r+1$ 的整数 $j$，因为 $j$ 本身是乘积中的一项，所以按定义 1.1，$j\mid M$。又有 $j\mid j$，故依命题 1.4 第 2 条，$j\mid(M+j)$。

由于 $M>0$，有 $1<j<M+j$。因此，$j$ 是 $M+j$ 的一个严格介于 $1$ 和它自身之间的正因子。按定义 1.8，$M+j$ 是合数。于是
$$
M+2,\ M+3,\ \ldots,\ M+r+1
$$
是所求的一段整数：相邻项之差为 $1$，首项到末项恰有 $(r+1)-2+1=r$ 项，且每一项都是合数。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 由定义 2.4，输入 $1$ 时只有因子对 $(1,1)$，所以 $(f*g)(1)=2\cdot1=2$。由例题 2.2，$D(4)=\{1,2,4\}$，故

$$
(f*g)(4)=2\cdot0+(-1)\cdot4+3\cdot1=-1.
$$

按定义 2.1，$(Sf)(4)=2-1+3=4$，$(Sg)(4)=1+4+0=5$，所以 $(Sf)(4)(Sg)(4)=20$。由于 $-1\ne20$，所给等式并非对所有输入和函数成立。事实上，输入 $1$ 时两边总是相等，因为两份除数和各只有一项；只检查这个输入找不到反例。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 由定义 2.4，和式 $\sum_{d\mid n}u_r(d)f(n/d)$ 中，可能留下的只有 $d=r$ 那一项。若 $r\mid n$，这项存在，且 $u_r(r)=1$；若 $r\nmid n$，每一项的 $u_r(d)$ 都为零。因此

$$
(u_r*f)(n)=
\begin{cases}
f(n/r),&r\mid n,\\
0,&r\nmid n.
\end{cases}
$$

第一种情形中的 $n/r$ 是正整数，确实在 $f$ 的定义域内。令 $f=u_s$，结果取 $1$ 的条件是 $r\mid n$ 且 $n/r=s$，这恰好等价于 $n=rs$。其余输入处结果为零，所以 $u_r*u_s=u_{rs}$。特别地，$u_1$ 就是定义 2.7 中的 $\varepsilon$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 由命题 2.3，若 $d\in D(n)$ 且 $d\ne n/d$，就把 $d$ 与 $n/d$ 配成一组。因为互取两次回到原来的数，这些两元素组互不重叠，并且覆盖了所有不满足 $d=n/d$ 的约数。未进入两元素组的约数恰满足 $d^2=n$。

如果没有这样的正整数 $d$，则 $D(n)$ 全由两元素组组成，$\tau(n)$ 为偶数。如果存在一个正整数 $s$ 满足 $s^2=n$，则 $s\mid n$ 且 $s=n/s$。这样的正整数只有一个：若 $d^2=s^2$，则 $(d-s)(d+s)=0$，而 $d+s>0$，故 $d=s$。此时除 $s$ 外其余约数都成对，$\tau(n)$ 为奇数。$n=1$ 时只有未配对的约数 $1$，所以 $\tau(1)=1$，也符合结论。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 在命题 2.9 的第二式中取 $f=I$。由定义 2.1，$S(I)=\sigma$，左端就是 $\sum_{d\mid n}\sigma(d)$；右端则是 $\sum_{d\mid n}d\,\tau(n/d)$。再由命题 2.3，$e=n/d$ 在 $D(n)$ 中恰好取遍一次，同时 $d=n/e$，故

$$
\sum_{d\mid n}d\,\tau(n/d)
=\sum_{e\mid n}\frac ne\,\tau(e).
$$

换用 $d$ 作求和下标，即得所求形式 $\sum_{d\mid n}(n/d)\tau(d)$。取 $n=12$，用例题 2.2 的约数表，以及 $D(2)=\{1,2\}$、$D(3)=\{1,3\}$，按 $d=1,2,3,4,6,12$ 的次序计算原来的右端：

$$
1\cdot6+2\cdot4+3\cdot3+4\cdot2+6\cdot2+12\cdot1=55.
$$

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 按定义 2.4 的有序对写法，$(f*g)(m)$ 收集的是乘积恰好为 $m$ 的正整数有序对 $(a,b)$，每对贡献 $f(a)g(b)$。当 $m$ 遍历 $1,\ldots,N$ 时，乘积不超过 $N$ 的每个正整数有序对都出现一次，因为它只在 $m=ab$ 时出现。这样的有序对满足 $1\le a\le N$。固定 $a$ 后，条件 $ab\le N$ 恰好是 $1\le b\le\lfloor N/a\rfloor$。先对这些 $b$ 的贡献求和，再对 $a$ 求和，就得到右端。

取 $f=g=I$、$N=5$ 时，各个 $a=1,2,3,4,5$ 对应的内层上界依次是 $5,2,1,1,1$。代入右端，得到共同值

$$
1\cdot(1+2+3+4+5)+2\cdot(1+2)+3\cdot1+4\cdot1+5\cdot1=33.
$$

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 对每个 $m+1\le k\le n$，使用命题 3.3 证明中的两种面积比较。由于 $k-1\ge m\ge 1$，两个积分区间都在正半轴上，且
$$
\int_k^{k+1}\frac{dx}{x}<\frac1k<
\int_{k-1}^k\frac{dx}{x}.
$$
逐段相加，中间的和按定义 3.2 等于 $H_n-H_m$；两端分别成为从 $m+1$ 到 $n+1$、从 $m$ 到 $n$ 的积分。求值即得所需夹界。若 $n=m$，中间是空和，两端也都等于 $\ln 1=0$，故两处均取等号。

取 $n=2m$，上界是 $\ln 2$，下界是 $\ln(2-1/(m+1))$。这两个界之差等于
$$
\int_{2-1/(m+1)}^2\frac{dx}{x}\le \frac{1}{m+1},
$$
因为积分区间上 $x\ge1$。故上下界都趋于 $\ln 2$，从而 $H_{2m}-H_m\to\ln 2$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 由定义 3.1，前 $N$ 项之和等于 $N A_f(N)$，所以
$$
A_f(N+1)=\frac{N A_f(N)+f(N+1)}{N+1}.
$$
减去 $A_f(N)$ 就得到所求等式。若 $f(k)=1/k$，则对 $1\le k\le N$，每个 $f(k)$ 都严格大于 $f(N+1)=1/(N+1)$，所以前 $N$ 项的平均也严格大于 $f(N+1)$。代入等式，得到 $A_f(N+1)-A_f(N)<0$。

再由命题 3.3 的上界，$0<H_N/N\le (1+\ln N)/N$。当 $x\ge1$ 时，$1/x\le 1/\sqrt{x}$，因此
$$
\ln N=\int_1^N\frac{dx}{x}\le\int_1^N\frac{dx}{\sqrt{x}}
=2(\sqrt N-1).
$$
于是 $0<H_N/N\le 2/\sqrt N$。右端趋于 $0$，所求的平均也趋于 $0$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 命题 3.7 的证明把 $E(N)$ 写成了 $N$ 个非负项之和。总和等于 $0$，当且仅当每项等于 $0$，也就是每个 $1\le d\le N$ 都使 $N/d$ 为整数。$N=1$ 和 $N=2$ 满足这一条件。若 $N\ge3$，取 $d=N-1$，则
$$
1<\frac{N}{N-1}=1+\frac{1}{N-1}<2.
$$
这一项的取整误差严格为正，因此 $E(N)>0$。第一问的答案是 $N=1,2$。

对于第二问，命题 3.9 已经给出 $S(N)-N\ln N>-N$，所以只需检查它能否等于 $N$。若 $N\ge2$，命题 3.3 的上界严格，故 $N(H_N-\ln N)<N$。由命题 3.7，$E(N)\ge0$，所以
$$
S(N)-N\ln N=N(H_N-\ln N)-E(N)<N.
$$
若 $N=1$，则 $S(1)=1$ 且 $\ln1=0$，确实有 $|S(1)-1\ln1|=1$。第二问只有 $N=1$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 仿照命题 3.5，数所有满足 $L<n\le U$、$d\mid n$ 的正整数有序对 $(d,n)$。按 $n$ 分组，总数是 $B(L,U)$。按 $d$ 分组时，$1\le d\le U$，且 $n=dq$ 对应的正整数 $q$ 满足 $L/d<q\le U/d$。这样的整数恰有 $\lfloor U/d\rfloor-\lfloor L/d\rfloor$ 个。因此
$$
B(L,U)=\sum_{d=1}^U
\left(\left\lfloor\frac Ud\right\rfloor-\left\lfloor\frac Ld\right\rfloor\right).
$$
当 $L=0$ 时，这就是命题 3.5；当 $L=U$ 时，两边均为 $0$。

右边第 $d$ 项与 $(U-L)/d$ 的差为
$$
\left(\frac Ld-\left\lfloor\frac Ld\right\rfloor\right)
-\left(\frac Ud-\left\lfloor\frac Ud\right\rfloor\right).
$$
两个括号中的数都在 $[0,1)$ 内，故它们的差的绝对值严格小于 $1$。对 $U$ 项求和并用三角不等式，再按定义 3.2 认出 $\sum_{d=1}^U (U-L)/d=(U-L)H_U$，即得所需的界。

取 $L=1,U=2$，则 $B(1,2)=\tau(2)=2$，而 $(2-1)H_2=3/2$，差为 $1/2$。取 $L=0,U=3$，由例题 3.6 中前三张卡片的计数，$B(0,3)=1+2+2=5$，而 $3H_3=11/2$，差为 $-1/2$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 在命题 3.5 的集合 $P_N$ 中，只保留满足 $d\le M$ 的有序对。按 $n$ 分组得到 $T_M(N)$。固定任意 $1\le d\le M$，由于 $M\le N$，仍可用命题 3.5 证明中的计数：该组有 $\lfloor N/d\rfloor$ 个元素。因此
$$
T_M(N)=\sum_{d=1}^M\left\lfloor\frac Nd\right\rfloor,\qquad
NH_M-T_M(N)=\sum_{d=1}^M\left(\frac Nd-\left\lfloor\frac Nd\right\rfloor\right).
$$
取整误差的每项都在 $[0,1)$ 内，这次共有 $M$ 项。把总误差的界除以 $N$，即得 $0\le H_M-T_M(N)/N<M/N$。

若 $M$ 固定，$M/N\to0$，所以 $T_M(N)/N\to H_M$。若 $M=M(N)$ 且 $M(N)/N\to0$，仍能推出 $H_{M(N)}-T_{M(N)}(N)/N\to0$；此时比较的是两个都可能变化的量。若 $M=N$，右端恒为 $1$，没有趋于零。这条不等式此时只保证误差有界，不能据此断言误差趋于零。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答**

展开 $(2k-1)^2=4k^2-4k+1$，再用定义 4.1 和例题 4.2，有
$$
\begin{aligned}
\sum_{k=1}^n(2k-1)^2
&=4S_2(n)-4S_1(n)+S_0(n)\\
&=\frac{2n(n+1)(2n+1)}3-2n(n+1)+n\\
&=\frac{4n(n+1)(n-1)}3+n\\
&=\frac{n(4n^2-1)}3.
\end{aligned}
$$
所用的幂和公式包括 $n=0$；此时所得结果为零，与空和一致。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答**

按定理 4.3 证明中的二项式展开，
$$
(k+1)^5-k^5=5k^4+10k^3+10k^2+5k+1.
$$
从 $k=1$ 加到 $n$。左边按式 (4.1) 的相消方式留下 $(n+1)^5-1$，所以
$$
5S_4(n)=(n+1)^5-1-10S_3(n)-10S_2(n)-5S_1(n)-n.
$$
$n=0$ 时两边也都为零。代入例题 4.2 和例题 4.4 的公式，按次数合并：
$$
\begin{aligned}
5S_4(n)
&=n^5+5n^4+10n^3+10n^2+4n\\
&\quad-\frac52 n^2(n+1)^2-\frac53 n(n+1)(2n+1)-\frac52n(n+1)\\
&=n^5+\frac52n^4+\frac53n^3-\frac16n.
\end{aligned}
$$
因此
$$
S_4(n)=\frac{n^5}{5}+\frac{n^4}{2}+\frac{n^3}{3}-\frac{n}{30}.
$$
所得多项式的次数为 $5$，首项为 $x^5/5$，与定理 4.3 在 $r=4$ 时的结论一致。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答**

按定义 4.5 列表：
$$
\begin{array}{c|rrrr}
n&0&1&2&3\\ \hline
F(n)&2&4&10&26\\
(\Delta F)(n)&2&6&16&\\
(\Delta^2 F)(n)&4&10&&\\
(\Delta^3 F)(n)&6&&&
\end{array}
$$
若 $F$ 的次数低于 $3$，由命题 4.6，其三次差分应为零。表中三次差分非零，所以 $F$ 恰为三次多项式。其三次差分恒为 $6$，首项系数为 $6/3!=1$，故首项为 $x^3$。

从表的底部往上填下一个数。先由 $(\Delta^3F)(1)=6$ 得
$$
(\Delta^2F)(2)=(\Delta^2F)(1)+6=10+6=16.
$$
再由 $(\Delta F)(3)=(\Delta F)(2)+(\Delta^2F)(2)$ 得 $(\Delta F)(3)=16+16=32$。于是 $F(4)=F(3)+32=58$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答**

记 $c=(\Delta a)(0)=a(1)-a(0)$。由定义 4.5，把二阶差分从下标 $0$ 到 $n-1$ 相加，对于 $n\ge 1$ 得
$$
(\Delta a)(n)-c=\sum_{j=0}^{n-1}(2j+1)
=\sum_{j=0}^{n-1}\bigl((j+1)^2-j^2\bigr)=n^2.
$$
因此 $(\Delta a)(n)=c+n^2$，在 $n=0$ 时也成立。再把一阶差分相加，利用 $a(0)=2$，得
$$
a(n)=2+cn+\sum_{j=0}^{n-1}j^2
=2+cn+\frac{(n-1)n(2n-1)}6.
$$
当 $n\ge 1$ 时，第二个等号用的是例题 4.2 中 $S_2(n-1)$ 的公式，且 $j=0$ 的项为零。当 $n=0$ 时，和式为空，乘积式也给出 $a(0)=2$。

若 $a(1)=5$，则 $c=3$。若不限制 $a(1)$，则 $c$ 可以是任意有理数。反过来，对每个这样的 $c$，由上面的和式相减可知 $(\Delta a)(n)=c+n^2$，再相减便得 $(\Delta^2a)(n)=2n+1$，并且起点为 $2$。所以这个公式确实给出了全部可能的数列。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答**

由定理 4.3 与命题 4.9，$P_r(0)=0$，且 $(\Delta P_r)(x)=(x+1)^r$ 是多项式恒等式。因此可以代入 $x=-1$。当 $r\ge 1$ 时，
$$
P_r(0)-P_r(-1)=0^r=0,
$$
故 $P_r(-1)=0$。令 $Q(x)=(-1)^{r+1}P_r(-x-1)$，则 $Q(0)=0$，并且
$$
\begin{aligned}
(\Delta Q)(x)
&=(-1)^{r+1}\bigl(P_r(-x-2)-P_r(-x-1)\bigr)\\
&=-(-1)^{r+1}(-x-1)^r\\
&=(x+1)^r.
\end{aligned}
$$
第二个等号是在 $-x-2$ 处使用 $P_r$ 的差分恒等式。由命题 4.9，$Q$ 在所有非负整数处都给出 $S_r$；再由命题 4.7 所推出的唯一性，$Q=P_r$。这正是所求恒等式。

当 $r=0$ 时，$P_0(x)=x$。所问等式的左边是 $-x-1$，右边是 $-x$，两者不相等。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 由命题 5.2，$S(x)$ 等于 $\mathcal R_x$ 的点数。对角线上的点满足 $a=b$ 和 $a^2\le x$，恰有 $m$ 个。若 $a<b$，则 $a^2<ab\le x$，所以 $a\le m$。固定这样的 $a$，$b$ 从 $a+1$ 取到 $\lfloor x/a\rfloor$。由 $a^2\le x$ 知 $\lfloor x/a\rfloor\ge a$，故点数为 $\lfloor x/a\rfloor-a$，也包括没有点可取的情形。交换坐标把 $a<b$ 的点一一对应到 $a>b$ 的点。三部分相加便得所求公式。

改数无序对时，对角线上的 $m$ 个点一个不少，另外 $S(x)-m$ 个点两两合并。故总数是 $m+(S(x)-m)/2=(S(x)+m)/2$。例题 5.4 给出 $S(25)=87$，此时 $m=5$，所以共有 $46$ 对。这也说明 $S(x)\equiv m\pmod 2$：按乘积 $n$ 分组，[第二章练习 2.3](02_arithmetic_functions_and_divisor_sums.md#习题)说明 $\tau(n)$ 为奇数恰好在 $n$ 为平方数时，而不超过 $x$ 的正整数平方数恰有 $m$ 个。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 令 $A$、$B$ 分别为 $\mathcal R_x$ 中满足 $a\le h$、$b\le h$ 的点集，$Q_h$ 为满足 $1\le a,b\le h$ 的整个整点方块。按命题 5.2 的逐列计数，$\#A=\sum_{a=1}^h\lfloor x/a\rfloor$；若某列 $a>x$，这一项就是零。交换坐标可知 $\#B=\#A$。此外，$A\cap B=Q_h\cap\mathcal R_x$。因此
$$
\begin{aligned}
S(x)-F_h(x)
&=\#\mathcal R_x-\big(\#A+\#B-h^2\big)\\
&=\#\big(\mathcal R_x\setminus(A\cup B)\big)
  +\#\big(Q_h\setminus\mathcal R_x\big).
\end{aligned}
$$
两个点数都非负。第一项数的是两片都没覆盖的点；这样的点须有 $a,b\ge h+1$。若 $(h+1)^2>x$，就没有这样的点；反之，$(h+1,h+1)$ 就是一个漏点。第二项数的是误从交集中扣除的点。若 $h^2\le x$，整个方块都在 $\mathcal R_x$ 中；反之，方块的角点 $(h,h)$ 就不在 $\mathcal R_x$ 中。

所以差额为零当且仅当 $h^2\le x<(h+1)^2$。当分界小于 $\lfloor\sqrt{x}\rfloor$ 时，只有第一项产生差额；当分界大于 $\lfloor\sqrt{x}\rfloor$ 时，只有第二项产生差额。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 沿用引理 5.5 证明中的 $A_k=H_k-\log k$。有
$$
A_k-A_{k+1}
=\int_k^{k+1}\frac{k+1-t}{t(k+1)}\,dt.
$$
当 $k<t<k+1$ 时，分子为正，而分母严格介于 $k(k+1)$ 与 $(k+1)^2$ 之间。又有 $\int_k^{k+1}(k+1-t)\,dt=1/2$，因此
$$
\frac1{2(k+1)(k+2)}
<\frac1{2(k+1)^2}
<A_k-A_{k+1}
<\frac1{2k(k+1)}.
$$
从 $k=m$ 加到 $M$，中间的差相消为 $A_m-A_{M+1}$，最左、最右的界分别相消为
$$
\frac1{2(m+1)}-\frac1{2(M+2)},\qquad
\frac1{2m}-\frac1{2(M+1)}.
$$
令 $M\to\infty$，由引理 5.5 知 $A_{M+1}\to\gamma$。两边的严格不等号都能保留，因为从第一次求和起，每边就至少有 $k=m$ 那一项留下的固定正差。于是
$$
\frac1{2(m+1)}<A_m-\gamma<\frac1{2m}.
$$
乘以 $m$，上下两界都趋于 $1/2$，故所求极限为 $1/2$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 由于 $s^2=x$，有 $2x\log s-s^2=x\log x-x$。对函数 $2x\log t-t^2$ 在 $[m,s]$ 上积分其导数，得到
$$
B(x)=-\int_m^s\left(\frac{2x}{t}-2t\right)\,dt
=-\int_m^s 2(s-t)\frac{s+t}{t}\,dt.
$$
在这段上 $s-t\ge 0$，且 $s/t\le s/m<2$，所以被积量 $2(s-t)(s+t)/t$ 介于 $0$ 和 $6(s-t)$ 之间。积分给出
$$
-3(s-m)^2\le B(x)\le 0.
$$
当 $m=s$ 时，积分为零，同一结论仍成立。

令 $r_m=H_m-\log m-\gamma$，$V=\sum_{a=1}^m\{x/a\}$。定理 5.6 证明中的余项可写成 $E(x)=B(x)+2xr_m-2V$。由引理 5.5 及 $s/m<2$，有 $0<2xr_m\le 2x/m<4s$；而 $0\le V<m\le s$。再用 $-3\le B(x)\le 0$，得到
$$
-3-2s<E(x)<4s.
$$
因为 $s\ge 1$，有 $3+2s\le 5s$，所以 $|E(x)|\le 5\sqrt{x}$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 设 $P(t)=t\log t+(2\gamma-1)t$（$t\ge 1$）。由记号 5.1，区间上的总数是 $S(N+h)-S(N)$。定理 5.6 给出 $S(t)=P(t)+E(t)$，且 $|E(t)|\le 6\sqrt t$。由于 $h\le N$，
$$
\frac{|E(N+h)-E(N)|}{h}
\le \frac{6(\sqrt{N+h}+\sqrt N)}{h}
\le 6(1+\sqrt 2)\frac{\sqrt N}{h}.
$$

主式的差可以用导数 $P'(t)=\log t+2\gamma$ 计算：
$$
\frac{P(N+h)-P(N)}{h}
=\log N+2\gamma+\frac1h\int_N^{N+h}\log(t/N)\,dt.
$$
在积分区间内，
$$
0\le\log(t/N)=\int_N^t\frac{du}{u}\le\frac{t-N}{N}.
$$
故积分除以 $h$ 后介于 $0$ 与 $h/(2N)$ 之间。合并两部分，所求平均值与 $\log N+2\gamma$ 的差的绝对值不超过
$$
\frac{h}{2N}+6(1+\sqrt2)\frac{\sqrt N}{h}.
$$
这给出了不依赖于 $N,h$ 的常数。在题设的两个极限条件下，右边两项分别趋于零，因而所求差也趋于零。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答**

由定理 6.1，满足所给关系的函数只能是
$$
f(n)=\sum_{d\mid n}\mu(d)(n/d)^2
=n^2\sum_{d\mid n}\frac{\mu(d)}{d^2}.
$$
定理 6.1 的反向结论保证，这样定义的 $f$ 确实满足所给关系。

按命题 6.1 证明中的子集对应，非零项来自 $n$ 的不同素因子的各种选法。一个素数 $p$ 若未选，贡献因子 $1$；若选，贡献因子 $-1/p^2$。展开乘积便得到
$$
f(n)=n^2\prod_{p\mid n}\left(1-\frac1{p^2}\right),
$$
其中 $p$ 只取素数。$n=1$ 时是空乘积，所以 $f(1)=1$。由 $72=2^3\cdot3^2$，
$$
f(72)=72^2\left(1-\frac14\right)\left(1-\frac19\right)=3456.
$$

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答**

在 $x=100$ 时，求和上界为 $10$。由定义 6.2，$d=4,8,9$ 的权重为零；$d=1,6,10$ 的权重为 $1$；$d=2,3,5,7$ 的权重为 $-1$。由式 (6.1)，
$$
Q(100)=100-25-11-4+2-2+1=61.
$$

为了比较两式，可以把 $x=99.5$ 的求和也写到 $d=10$，因为补上的一项含有 $\lfloor99.5/100\rfloor=0$。对同一个 $d$，取整值的增量等于区间 $(99.5,100]$ 中 $d^2$ 的倍数个数。这个区间只有一个整数 $100$，故恰在 $d^2\mid100$ 时取整值增加 $1$。这样的 $d$ 是 $1,2,5,10$，权重之和为 $1-1-1+1=0$。因此 $Q(99.5)=Q(100)=61$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答**

用 6.1 节重述的唯一分解定理，写 $n=\prod_{i=1}^r p_i^{e_i}$。每个指数都能唯一写成 $e_i=2q_i+r_i$，其中 $q_i\ge0$ 是整数，$r_i\in\{0,1\}$。取
$$
a=\prod_{i=1}^r p_i^{q_i},\qquad b=\prod_{i=1}^r p_i^{r_i}.
$$
于是 $n=a^2b$，且由定义 6.1，$b$ 无平方因子。反过来，在任何这样的表示里，$a,b$ 的素因子都来自 $n$，而 $b$ 的指数只能是 $0$ 或 $1$。比较 $a^2b$ 与 $n$ 的指数，便知它们必须取上述值。若 $n=1$，唯一的表示是 $a=b=1$。

现在计算满足 $a^2b\le x$ 且 $b$ 无平方因子的正整数对 $(a,b)$。由唯一性，这些对与不超过 $x$ 的正整数一一对应，共 $\lfloor x\rfloor$ 对。另一方面，$b\ge1$ 要求 $a\le\lfloor\sqrt{x}\rfloor$；固定这样的 $a$，有 $Q(x/a^2)$ 种 $b$ 可选。按 $a$ 求和便得所求恒等式。当 $0\le x<1$ 时，两种计数都是零。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答**

展开有限乘积 $P(y)$。每一项都对应从不超过 $y$ 的素数中选出的一组素数，各取一次。由唯一分解定理和定义 6.2，若所选素数的乘积为 $d$，这项就是 $\mu(d)/d^2$，而且不同的选择给出不同的 $d$。空选给出 $d=1$。因此在绝对收敛的级数 $C$ 中，$P(y)$ 包含了所有素因子均不超过 $y$ 的无平方因子整数所对应的项。

没有被包含的非零项，其指标 $d$ 至少有一个素因子大于 $y$，所以 $d>y$。用式 (6.2) 便得到
$$
|C-P(y)|\le\sum_{d>y}\frac1{d^2}
\le\frac1{\lfloor y\rfloor}.
$$
右边趋于零，而定理 6.2 的证明给出 $C=6/\pi^2$，故 $P(y)$ 的极限为 $6/\pi^2$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答**

令 $D=\lfloor\sqrt{x}\rfloor$。用命题 6.2 的平方因子检验，只对不超过 $x$ 的正奇数求和。写成 $n=d^2m$ 后，$n$ 为奇数当且仅当 $d,m$ 都为奇数。对实数 $y\ge0$，不超过 $y$ 的正奇数个数是 $\lfloor(y+1)/2\rfloor$，因为把正奇数写成 $2k-1$，条件就是 $1\le k\le(y+1)/2$。因此
$$
Q_{\text{奇}}(x)
=\sum_{\substack{1\le d\le D\\d\text{ 为奇数}}}
\mu(d)\left\lfloor\frac{x/d^2+1}{2}\right\rfloor.
$$
由于 $\left|\lfloor(y+1)/2\rfloor-y/2\right|\le 1/2$，把右边各取整值换成 $x/(2d^2)$，误差的绝对值至多为 $D/2$。记 $C_{\text{奇}}=\sum_{d\text{ 为正奇数}}\mu(d)/d^2$。由式 (6.2)，补上 $d>D$ 的奇数项所产生的误差至多为 $x/(2D)$。于是
$$
\left|Q_{\text{奇}}(x)-\frac{x}{2}C_{\text{奇}}\right|
\le\frac12\left(D+\frac{x}{D}\right)\le\frac32\sqrt{x},
$$
其中最后一步用到定理 6.2 中同一个截断界。

为求 $C_{\text{奇}}$，将 $C$ 按指标的奇偶分开。由定义 6.2，被 $4$ 整除的指标贡献为零。其余偶数指标写成 $2d$，其中 $d$ 为奇数；这时 $\mu(2d)=-\mu(d)$，因为若 $d$ 无平方因子，就恰好多出素因子 $2$，否则两边都是零。绝对收敛保证这样的拆分成立，所以
$$
C=C_{\text{奇}}-\frac14 C_{\text{奇}}=\frac34 C_{\text{奇}}.
$$
由定理 6.2 的证明，$C=6/\pi^2$，从而 $C_{\text{奇}}=8/\pi^2$。代入误差界即得结论。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答**

$36$ 和 $72$ 的不同素因子都为 $2,3$，所以 $\varphi(36)=36(1-1/2)(1-1/3)=12$，$\varphi(72)=72(1-1/2)(1-1/3)=24$。在 $1$ 到 $36$ 中，二的倍数有 $18$ 个，三的倍数有 $12$ 个，既为二的倍数又为三的倍数有 $6$ 个。两类都不属于的共有 $36-18-12+6=12$ 个，恰就是与 $36$ 互素的整数。

$12$ 的正因子为 $1,2,3,4,6,12$，相应 $\varphi$ 值依次为 $1,1,2,2,2,4$，总和为 $12$，与命题 7.2 相符。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答**

定理 7.3 的截断点为 $4$，其中 $d=1,2,3,4$ 的权重是 $1,-1,-1,0$。故
$$
P(4,6)=4\cdot6-2\cdot3-1\cdot2=16.
$$
逐行核对：第一坐标为 $1$ 时六个第二坐标均可；为 $2$ 时只有三个奇数可；为 $3$ 时五、四、二、一共四个可；为 $4$ 时又只有三个奇数可，合计 $6+3+4+3=16$。

在两边为 $N,2N$ 的矩形中，$D=N$，所以
$$
P(N,2N)=\frac{12}{\pi^2}N^2+O(N\log(2N)),
$$
误差绝对值还可界为 $3NH_N+2N$。若短边恒为一，则 $\gcd(1,b)=1$ 对每个正整数 $b$ 都成立，所以比例恒为一。定理 7.3 的极限要求短边也趋于无穷，在此不适用。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答**

对每个 $n\le N$ 应用命题 7.2，再交换有限和，得到
$$
\sum_{n\le N}\frac{\varphi(n)}n
=\sum_{d\le N}\frac{\mu(d)}d\left\lfloor\frac Nd\right\rfloor.
$$
将取整换为 $N/d$ 所加的总误差，利用 $|\mu(d)|\le1$，绝对值至多为 $\sum_{d\le N}1/d=H_N$。下一步将 $N\sum_{d\le N}\mu(d)/d^2$ 延长到无穷，误差绝对值至多是 $N\sum_{d>N}d^{-2}\le1$。第六章定理 6.2 的证明给出完整级数为 $6/\pi^2$，且 $H_N\le1+\log N$，所以所求式成立，甚至误差绝对值至多是 $2+\log N$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答**

先在 $\mathcal F_6$ 考察 $1/3<2/5<1/2$。左对的行列式为 $3\cdot2-1\cdot5=1$，分母和为 $8>6$；右对的行列式为 $5\cdot1-2\cdot2=1$，分母和为 $7>6$。所以左右邻项恰为 $1/3$ 与 $1/2$。到 $\mathcal F_7$，只在右侧插入中项 $(2+1)/(5+2)=3/7$；左侧的分母和为八，还未达到插入时刻。到 $\mathcal F_8$，左侧插入中项 $(1+2)/(3+5)=3/8$；此时右侧的 $2/5$ 与 $3/7$ 的分母和为十二，仍相邻。因此三阶的邻项依次为 $(1/3,1/2)$、$(1/3,3/7)$、$(3/8,3/7)$。

对任一相邻对，定理 7.7 给出 $c/d-a/b=1/(bd)$。将这些差按序列的次序求和，中间所有分数一正一负抵消，只留下末项减首项 $1-0=1$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答**

当 $b\ge3$，映射 $a\mapsto b-a$ 把 $1\le a<b$ 的互素分子两两配对，而且互素性不变，因为 $\gcd(b-a,b)=\gcd(a,b)$。一对中恰有一个分子小于 $b/2$：若 $b$ 偶且 $a=b/2$，这个分子与 $b$ 的公因子是 $b/2\ge2$，本来就不在集合内。因此分母为 $b\ge3$ 的合法分数有 $\varphi(b)/2$ 个落在 $(0,1/2]$。

分母一的正既约分数只有 $1/1$，不在区间内。分母二的只有 $1/2$，正好计一个；这两个分母对总数的贡献合起来为 $1=(\varphi(1)+\varphi(2))/2$。所以 $N\ge2$ 时 $F_N(1/2)=\tfrac12\sum_{b\le N}\varphi(b)$。用推论 7.4，首项为 $3N^2/(2\pi^2)$，与命题 7.8 取 $t=1/2$ 完全一致。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答**

对 $p=2$，幂 $2,4,8$ 的取整差分别是 $5-2\cdot2=1$、$2-2\cdot1=0$ 和 $1-2\cdot0=1$，所以 $v_2(B_5)=2$。对 $p=3$，幂 $3,9$ 的取整差是 $3-2\cdot1=1$ 与 $1-2\cdot0=1$，故 $v_3(B_5)=2$。$p=5$ 的差是 $2-2\cdot1=0$，$p=7$ 的差为 $1-2\cdot0=1$；更大的素数没有贡献。因此 $B_5=2^2 3^2\cdot7=252$。

不超过 $5$ 的素幂是 $2,3,4,5$；相应地 $\exp(\psi(5))=2\cdot3\cdot2\cdot5=60$。从 $5$ 到 $10$ 只新添 $7,8,9$，故 $\exp(\psi(10))/\exp(\psi(5))=7\cdot2\cdot3=42$，$\exp(\psi(10))=2520$。所要检查的不等式取指数后就是 $42\le252\le2520$，两侧均成立。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答**

对每个 $n<p\le2n$ 的素数，$p\ge n+1$，故其权至少为 $\log(n+1)>0$。这些素数的对数贡献又都被包含在 $\log B_n$ 中，由引理 8.2，
$$
(\pi(2n)-\pi(n))\log(n+1)
\le\theta(2n)-\theta(n)\le\psi(2n)-\psi(n)
\le\log B_n\le2n\log2.
$$
除以 $\log(n+1)$ 即得所求。这个不等式只给上界，区间内素数个数取零也完全满足它；若想证明区间非空，需要一个严格为正的下界，而不能把现有不等号倒置。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答**

把 $\psi$ 先按指数 $k$ 分组。第 $k$ 组的素数条件是 $p\le x^{1/k}$，其权恰好加成 $\theta(x^{1/k})$；而 $2^k>x$ 时该组为空。去掉 $k=1$ 的项，得到第一条等式。

当 $x\ge4$ 时，$k=2$ 的项是 $\theta(\sqrt{x})$。对其余每一项，$x^{1/k}\le x^{1/3}$，由第 8.3 节的上界 $\theta(y)\le4y\log2$，它们各至多 $4x^{1/3}\log2$。总项数不超过 $\log x/\log2$，故其和为 $O(x^{1/3}\log(2x))$。在 $2\le x<4$，原和与 $\theta(\sqrt{x})$ 都为零。因为 $\theta(\sqrt{x})=O(\sqrt{x})$，且 $\log(2x)=O(x^{1/6})$，后一条结论 $\psi(x)-\theta(x)=O(\sqrt{x})$ 随即成立。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答**

对每个正整数 $j$，唯一分解给出 $\log j=\sum_{d\mid j}\Lambda(d)$：每个素数 $p$ 对和贡献 $v_p(j)\log p$，因为 $p,p^2,\ldots,p^{v_p(j)}$ 都是 $j$ 的因子。对 $1\le j\le m$ 求和并交换有限和，$d$ 被数到 $\lfloor m/d\rfloor$ 次，得到所求阶乘恒等式。将右边各取整换为 $m/d$，总误差不超过 $\sum_{d\le m}\Lambda(d)=\psi(m)=O(m)$，所以
$$
\sum_{d\le m}\frac{\Lambda(d)}d=\frac{\log(m!)}m+O(1).
$$
又因 $\log t$ 单调，用左、右端点矩形夹住 $\int_1^m\log t\,\mathrm dt$，可知 $\log(m!)$ 与积分之差在 $0$ 和 $\log m$ 之间。积分是 $m\log m-m+1$，故上式右端为 $\log m+O(1)$。实数 $x\ge2$ 可取 $m=\lfloor x\rfloor$，两边的截止整数相同，而 $\log x-\log m=O(1)$，并不改变估计。

全部高次素幂的权有统一的有限上界：
$$
\sum_{p}\sum_{k\ge2}\frac{\log p}{p^k}
=\sum_p\frac{\log p}{p(p-1)}
\le\sum_{j\ge2}\frac{\log j}{j(j-1)}<\infty.
$$
最后的收敛可由 $\log j/j^2$ 的积分比较得到。故删去这些项最多改变一个有界量，留下的 $\sum_{p\le x}\log p/p$ 仍为 $\log x+O(1)$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答**

令 $A(t)=\sum_{p\le t}\log p/p$、$E(t)=A(t)-\log t$。练习 8.4 保证 $E(t)$ 在 $t\ge2$ 时有界。把
$$
\frac1{\log p}=\frac1{\log x}+\int_p^x\frac{\mathrm dt}{t(\log t)^2}
$$
乘上 $\log p/p$，再对 $p\le x$ 求和。交换有限和与积分后，得到
$$
\sum_{p\le x}\frac1p
=\frac{A(x)}{\log x}+\int_2^x\frac{A(t)}{t(\log t)^2}\,\mathrm dt.
$$
代入 $A(t)=\log t+E(t)$，前一项的主部为 $1$，积分的主部是 $\log\log x-\log\log2$。于是可取
$$
M=1-\log\log2+\int_2^\infty\frac{E(t)}{t(\log t)^2}\,\mathrm dt.
$$
该积分绝对收敛，因为 $E$ 有界，而 $\int_2^\infty\mathrm dt/(t(\log t)^2)=1/\log2$。剩余误差由 $E(x)/\log x$ 和从 $x$ 起的积分尾部组成，二者都为 $O(1/\log x)$，故所求式成立。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** $12$ 以内的素数为 $2,3,5,7,11$，倍数个数依次为 $6,4,2,1,1$。因此 $\mathbb E\omega(U_{12})=14/12=7/6$。平方及更高次素幂在范围内只有 $4,8,9$，分别贡献 $3,1,1$ 次额外计数。故 $\mathbb E\Omega(U_{12})=(14+5)/12=19/12$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 当 $N=10$，$\Pr(I_2=1)=5/10$、$\Pr(I_3=1)=3/10$，同时出现只在 $6$，概率为 $1/10$。因此协方差为 $1/10-(5/10)(3/10)=-1/20$。一般地写 $\mathbb E I_p=p^{-1}+\epsilon_p$、$\mathbb E I_q=q^{-1}+\epsilon_q$、$\mathbb E I_pI_q=(pq)^{-1}+\epsilon_{pq}$，三个误差绝对值都至多 $1/N$。协方差等于
$$
\epsilon_{pq}-p^{-1}\epsilon_q-q^{-1}\epsilon_p-\epsilon_p\epsilon_q .
$$
用 $p^{-1}+q^{-1}\le1$，绝对值至多 $2/N+1/N^2\le3/N$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 若有 $h$ 个不同素因子均大于 $N^{1/h}$，它们的乘积大于 $N$，但又整除 $n\le N$，不可能。令 $y=N^{1/h}$。通过数倍数，所求期望为 $\sum_{y<p\le N}\lfloor N/p\rfloor/N$，它与 $\sum_{y<p\le N}1/p$ 之差绝对值不超过 $\pi(N)/N=O(1/\log N)$。两次使用素数倒数估计，后一个和为
$$
\log\log N-\log\log (N^{1/h})+O_h(1/\log N)
=\log h+O_h(1/\log N).
$$
所以期望趋向 $\log h$。点态上限与这个极限相容，因为 $\log h\le h-1$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 对任一取样，
$$
D_{N,p}^2=\sum_{j\ge2}(2j-3)\mathbf1_{\{p^j\mid U_N\}},
$$
因为最高指数为 $b$ 时，前 $b-1$ 个正奇数之和等于 $(b-1)^2$。对固定 $j$，该指示量期望趋于 $p^{-j}$，且对所有 $N$ 不超过 $p^{-j}$。可求和的上界 $\sum_{j\ge2}(2j-3)p^{-j}<\infty$ 允许逐项取极限。令 $x=1/p$，用等比级数及其导数得到
$$
\sum_{j\ge2}(2j-3)x^j
=x^2\left(\frac1{1-x}+\frac{2x}{(1-x)^2}\right)
=\frac{p+1}{p(p-1)^2}.
$$

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 充分大的 $N$ 满足 $L_N\ge2(k+1)$。若 $\omega(n)\le k$，偏差 $|\omega(n)-L_N|$ 至少为 $L_N/2$。由 (9.2)，该事件的比例至多 $4\mathbb E(\omega(U_N)-L_N)^2/L_N^2=O(1/L_N)$，因而趋零。因 $\Omega(n)\ge\omega(n)$，事件 $\Omega(n)\le k$ 包含于前一事件，沿用同一界即可。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** 展开三次方，任何用不同素数的项都有某个只出现一次，因独立与 $\mathbb E Y_p=0$ 而消失。对固定 $p$，$Y_p=1-q_p$ 的概率为 $q_p$，为 $-q_p$ 的概率为 $1-q_p$。故
$$
\mathbb E\left(\sum_pY_p\right)^3
=\sum_p\bigl[q_p(1-q_p)^3-(1-q_p)q_p^3\bigr]
=\sum_p v_p(1-2q_p).
$$
绝对值至多 $V_N$，除以 $V_N^{3/2}$ 后为 $O(V_N^{-1/2})$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** 有效项只有一个素数四次，或者两个不同素数各两次。后者的每对有 $\binom42=6$ 个位置安排。于是
$$
\mathbb E\left(\sum_pY_p\right)^4
=\sum_p\mathbb E Y_p^4+6\sum_{p<q}v_pv_q
=3V_N^2+\sum_p(\mathbb E Y_p^4-3v_p^2).
$$
因为 $|Y_p|\le1$，有 $0\le\mathbb E Y_p^4\le v_p$，且 $0\le v_p^2\le v_p$。每个差的绝对值至多 $4v_p$，求和即得。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** 若 $z_N=N^\alpha$，(10.1) 的未标准化误差界为 $2^m N^{\alpha m-1}$，在整数阶数 $m<1/\alpha$ 时趋零。若恰有 $\alpha m=1$，这个界并没有趋零；不过若再除以 $V_N^{m/2}$，有 $V_N\to\infty$，故该阶的标准化误差仍趋零。$\alpha m>1$ 时，连用这道界除以 $V_N^{m/2}=O_m(L_N^{m/2})$ 也不能推出结论。对 $z_N=N^{1/L_N^\beta}$，任意固定 $m$ 都有 $m/L_N^\beta\le1/2$ 最终成立，故未标准化误差也趋零。此时 $\log\log z_N=L_N-\beta\log L_N$，用素数倒数估计得被截去的期望不超过 $\beta\log L_N+O(1)=o(\sqrt{L_N})$。事实上，与倒数和之差至多 $\pi(N)/N$。因此固定正数 $\beta$ 的这种改变不影响证明。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 记 $X_N=(\omega(U_N)-L_N)/\sqrt{L_N}$。每个实端点 $u$ 都有 $\Pr(X_N\le u)\to\Phi(u)$。对任意 $\delta>0$，$\Pr(X_N=u)\le\Pr(u-\delta<X_N\le u)$，所以端点原子的上极限至多 $\Phi(u)-\Phi(u-\delta)$，令 $\delta\downarrow0$ 得其趋零。于是
$$
\Pr(-a\le X_N\le a)\longrightarrow\Phi(a)-\Phi(-a)=2\Phi(a)-1.
$$
边界取等或者不取等都给同一极限。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 因为 $\Omega\ge\omega$，若判断不同，必有 $\omega(U_N)\le L_N<\Omega(U_N)$。取任意 $\eta>0$，若 $D_N=\Omega(U_N)-\omega(U_N)\le\eta\sqrt{L_N}$，则 $-\eta<X_N\le0$，其中 $X_N=(\omega(U_N)-L_N)/\sqrt{L_N}$。因而判断不同的概率至多
$$
\Pr(-\eta<X_N\le0)+\Pr(D_N>\eta\sqrt{L_N}).
$$
第一项由定理 10.2 收敛到 $\Phi(0)-\Phi(-\eta)$，第二项由 $\mathbb E D_N^2\le7$ 至多为 $7/(\eta^2 L_N)$，趋零。最后令 $\eta\downarrow0$，所占比例趋零。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**1.** 每七项的代表恰是 $(2j+1)/14$，$j=0,\ldots,6$，因为 $2n\bmod7$ 跑完所有剩余类。小于 $1/2$ 的恰有 $1/14,3/14,5/14$，故频率是 $3/7$；$7/14$ 恰在右端点，不计。频率 $k=7$ 的指数为 $e(2n+1/2)=-1$，所以其平均不消失。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**2.** 假设 $k\sqrt2+\ell\sqrt3=m$，其中 $k,\ell,m$ 为整数。若 $k,\ell$ 同时非零，平方给 $m^2-2k^2-3\ell^2=2k\ell\sqrt6$，迫使 $\sqrt6$ 有理，矛盾。若其中一个为零，另一个非零也会迫使 $\sqrt2$ 或 $\sqrt3$ 有理。所以不可能有非零的 $(k,\ell)$ 满足整值关系，定理 11.2 给联合均匀。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**3.** $\alpha$ 与 $2\alpha+1/3$ 都无理，两个边缘各自均匀。在频率 $(2,-1)$，指数为 $e(-n/3)$，每连续三项之和为零，所以这一项本身通过测试。但其三倍 $(6,-3)$ 给指数 $e(-n)=1$，所有平均恒为一，故联合不均匀。判据要对所有非零频率而非少数频率成立。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**4.** 频率 $q$ 的第 $n$ 项为 $e(nq\alpha)=e(nq\epsilon)$，因为 $np$ 是整数。当 $1\le n\le N$，相位角绝对值 $2\pi nq|\epsilon|\le\pi/6$，故每项实部至少 $\cos(\pi/6)=\sqrt3/2$，平均也如此。固定非零 $\epsilon$ 以后，$Nq|\epsilon|\le1/12$ 只能维持有限长时间，并不阻挡 $N\to\infty$ 时抵消。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**5.** 子序列是以 $r\alpha$ 为初相位、$m\alpha$ 为步长的线性绕行；后者无理，否则除以 $m$ 就得到 $\alpha$ 有理。因此仍均匀。对频率 $k\ne0$，几何和上界为
$$
\left|\frac1N\sum_{j=1}^N e(k(mj+r)\alpha)\right|
\le\frac{2}{N|1-e(km\alpha)|},
$$
初始相位只乘模为一的系数。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**1.** 写 $n=6m+r$，$0\le r<6$，则
$$
(6m+r)^3/6=36m^3+18rm^2+3r^2m+r^3/6.
$$
前三项在整数 $m$ 上全为整数，可以删去。剩余的二次项由 $\sqrt2(6m+r)^2$ 提供，最高次系数是 $36\sqrt2$，仍无理。每个剩余类由定理 12.2 的第一部分均匀，故六类混合也均匀。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**2.** 差 $P(n+12)-P(n)=6n+36+2$ 是整数，所以模一后以 $12$ 为一个周期。取频率 $12$，有 $12P(n)=3n^2+2n+12\sqrt2$，因此指数恒为 $e(12\sqrt2)$，模为一，不趋零。无理常数只是把有限轨道整体平移。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**3.** 对前一个序列，非零频率 $(k,\ell)$ 给多项式 $\sqrt2(\ell n^2+k n)$；若 $\ell\ne0$ 则最高次系数无理，若 $\ell=0$ 则 $k\ne0$，一次系数无理。每个 Weyl 平均都消失，故联合均匀。后一个序列两坐标各自均匀，但频率 $(1,-1)$ 给常数相位 $-\sqrt2$，平均模为一；所以不联合均匀。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**4.** 若 $r$ 是 $\log_{10}(2^{n^2})$ 的小数部分，首两个数字为 $12$ 当且仅当 $10^r\in[1.2,1.3)$，故频率是 $\log_{10}(13/12)$。以 $90$ 开头时区间是 $[9,9.1)$，频率 $\log_{10}(91/90)$。前一频率较大，因为 $13/12=1+1/12>1+1/90=91/90$。这里用的是统一的对数相位分布，两个十进制区间长度相同并不足以同概率。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**5.** 展开得
$$
P(n+h)-P(n)=3h\theta n^2+(3h^2\theta+2h\gamma)n+\theta h^3+\gamma h^2+\delta h.
$$
当 $\theta$ 无理，固定 $h\ge1$ 以及频率 $k\ne0$ 后，差的二次系数乘 $k$ 仍无理。二次多项式的均匀性保证相关平均消失，引理 12.1 就给原三次相位的指数平均消失。若 $\theta$ 有理、$\gamma$ 无理，差的最高系数可能仍为有理，不能照用「最高项无理」这一步；可先沿 $\theta$ 的公分母剩余类拆开原相位，删去整数系数的三次贡献。每类余下的二次系数为一个正整数平方乘 $\gamma$，仍无理，得到结论。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1。** $a_0=1$，下一全商 $x_1=1/(\sqrt2-1)=\sqrt2+1$，整数部为二。再取倒数 $1/(\sqrt2+1-2)=1/(\sqrt2-1)$ 又回到同一全商。因此 $\sqrt2=[1;2,2,\ldots]$。式（13.1）给前四项
$$
1,\quad\frac32,\quad\frac75,\quad\frac{17}{12}.
$$
平方直接比较：$1^2<2$、$9/4>2$、$49/25<2$、$289/144>2$，四项都是正数，故下、上、下、上的方向与式（13.3）相符。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2。** 从 $17/12$ 先取一，倒数余量得 $12/5$；依次取二后得 $5/2$，再取二后得整数二。因此标准展开为 $[1;2,2,2]$。将最后的二写为 $1+1/1$，得到 $[1;2,2,1,1]$。用递推，标准展开的前两级为 $1/1,3/2$，下一级为 $7/5$，接入最后的二得 $17/12$。另一写法在同一截断 $7/5$ 后接两个一，先给 $10/7$，再给 $(10+7)/(7+5)=17/12$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3。** 下标 $0,1,2$ 的渐近分数是 $0,1/2,1/3$。按式（13.5），前缀区间是 $(1/3,2/5)$，长度 $2/5-1/3=1/15$。因 $(4/3)^2<2<(8/5)^2$，有 $4/3<\sqrt2<8/5$，除以四得 $1/3<\sqrt2/4<2/5$。输入无理，所以恰有该前缀。端点若是一份有限分数，不能不加区分地代入这条关于无理数的区间判据。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4。** 初值 $q_0=1=F_1$，$q_1=a_1\ge1=F_2$。对 $j\ge1$，$q_{j+1}=a_{j+1}q_j+q_{j-1}\ge q_j+q_{j-1}$，于是归纳给 $q_{j+1}\ge F_{j+2}$。故误差严格小于 $1/(F_{j+1}F_{j+2})$。初值允许 $q_1=q_0=1$，因为下界用的首两项也都是一；从下一步起额外加上一个正分母，严格增长自然开始。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5。** $a_0=-2$，下一全商为 $1/(2-\sqrt2)=1+\sqrt2/2$，故 $a_1=1$。再下一全商为 $\sqrt2$，故 $a_2=1$；其后为 $\sqrt2+1$，故 $a_3=2$。递推得
$$
-\frac21,\quad-\frac11,\quad-\frac32,\quad-\frac75 .
$$
它们依次在 $-\sqrt2$ 的下、上、下、上。事实上式（13.3）的分母由正的 $q_j$ 与 $x_{j+1}>1$ 决定，不依赖 $a_0$ 的正负；误差的符号仍由 $(-1)^j$ 给出。因此夹逼关系不是正数输入的特例。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1。** $u_j=q_{j+1}/q_j=a_{j+1}+q_{j-1}/q_j\ge2>\varphi$。若 $\theta_j,\theta_{j+1}$ 都不小于 $1/\sqrt5$，式（14.2）的加权间隔式会给
$$
1=u_j\theta_j+\theta_{j+1}/u_j
\ge (u_j+1/u_j)/\sqrt5>1 ,
$$
最后一项严格大于一，因为 $u+1/u$ 在 $u>1$ 严格递增。矛盾，所以这两项至少一项严格过关。这里用的是**两份误差拼成一**，不是单独从 $a_{j+1}=2$ 猜 $\theta_j$ 已经很小。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2。** $\sqrt2$ 的渐近分数依次有 $1/1,3/2,7/5,17/12$。令 $j=2$，下一分母 $q_{j+1}=12$。定理 14.1 对所有 $0<q<12$ 给 $|q\sqrt2-p|\ge|5\sqrt2-7|=5\sqrt2-7$，且仅在 $(p,q)=(7,5)$ 取等。这里 $5\sqrt2>7$ 因为 $50>49$。同一证书覆盖整个分母区间，因此不必逐一考察十一种分母。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3。** 对 $\sqrt2$，$x_{j+1}=1+\sqrt2$ 对 $j\ge0$ 恒成立，且 $t_j=q_{j-1}/q_j$ 递推为 $t_{j+1}=1/(2+t_j)$。该映射在非负半轴导数绝对值至多 $1/4$，固定点为 $\sqrt2-1$，故 $t_j$ 趋到它。于是 $\theta_j=1/(x_{j+1}+t_j)\to1/(2\sqrt2)$。取任意 $q$，令 $j$ 是满足 $q_j\le q<q_{j+1}$ 的最大下标，则由定理 14.1，$q|q\sqrt2-p|\ge\theta_j$；这给全部分数的下极限至少为 $1/(2\sqrt2)$。渐近分数达到同样下极限，所以值正是 $1/(2\sqrt2)$，小于黄金比例的 $1/\sqrt5$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4。** 每次 $a_{j+1}\ge A$，都有 $x_{j+1}>a_{j+1}$，因此
$$
q_j|q_jx-p_j|=\frac{1}{x_{j+1}+q_{j-1}/q_j}<\frac1A.
$$
除以 $q_j^2$ 就得到所求分数误差界，且无限多个这样的下标给无界的分母。若部分商无界，对每个固定 $A$，超过它的下标必无限多；否则有限的异常项再加上其余不超过 $A$ 的项会给统一上界。所以对任何 $c>0$，取 $1/A\le c$，有无穷多分数满足 $|x-p/q|<c/q^2$，即这一归一化误差的下极限为零。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5。** $x_{j+1}<a_{j+1}+1\le A+1$，而 $q_{j-1}/q_j\le1$，故 $\theta_j>1/(A+2)$。对给定 $q$，选择最大下标 $j$ 使 $q_j\le q<q_{j+1}$。式（14.1）给 $q|qx-p|\ge q_j|E_j|=\theta_j$，取回 $q^2$ 就得到所述下界。这证明部分商有界时有同一个正数控制所有分数的误差常数。反过来，若部分商无界，上一题给归一化误差可小于任意正数，而且可在任意大的分母上做到，故不存在这样的统一正下界。于是判据正是正下标部分商有界。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解 15.1。** 对每对 $(q,s)$ 用 $k=\lfloor(5+q)/s\rfloor$ 更新。循环依次为
$$
(1,5),(5,4),(4,3),(3,5),(5,2),(2,5),(5,3),(3,4),(4,5),(5,1),
$$
再回到 $(1,5)$。逐个固定 $q=1,2,3,4,5$，由 $q+s>5,1\le s\le5$ 并排除非互素值，分别有 $1,1,2,2,4$ 种，共十种；故列出的不同成员已经穷尽。这个计数也不会把 $(1,5)$ 与 $(5,1)$ 当成同一条间隙。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解 15.2。** $3\cdot3-1\cdot8=1$，而 $3+8=11>10$，故给定二者相邻。此时 $k=\lfloor(10+3)/8\rfloor=1$，后继为 $(3-1)/(8-3)=2/5$。再用 $3/8<2/5$，$k=\lfloor(10+8)/5\rfloor=3$，下一项为 $(3\cdot2-3)/(3\cdot5-8)=3/7$。两步的相邻交叉差仍是一，分母和分别为 $13,12$，均超过十。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解 15.3。** 在初始区间 $[0/1,1/1]$，坐标是 $(12-5,5)=(7,5)$。中项 $1/2$，目标在左，坐标变为 $(2,5)$；下一中项 $1/3$，目标在右，坐标成 $(2,3)$。再遇 $2/5$ 时向右得 $(2,1)$；遇 $3/7$ 时向左得 $(1,1)$，当前中项 $5/12$ 正是目标。故地址为左、右、右、左。末区间端点 $2/5,3/7$ 的分母和为十二，交叉差为一，所以首次插入的确是分母十二的这一个中项。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解 15.4。** 对（15.1）的分母，$qs=q+s-1+(q-1)(s-1)\ge N$，等号要求 $q+s=N+1$ 且至少一个分母为一，恰有 $(1,N),(N,1)$。因此最大间隔 $1/N$ 在首尾出现。互素性排除 $q=s=N$，故 $qs\le N(N-1)$，等号恰在 $(N,N-1),(N-1,N)$；它们互素且和大于 $N$，所以最短间隙确为 $1/[N(N-1)]$。当 $N=2$，这两类是同一对分母顺序，整个表只有两个间隙，长度均为 $1/2$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解 15.5。** $7,9\le12$、和为十六且互素，因此确有对应间隙。解 $7b\equiv1\pmod9$，在 $1,\ldots,9$ 取 $b=4$，左分子 $(7\cdot4-1)/9=3$，两端为 $3/7<4/9$。交叉差一，按第七章引理 7.6，最小中间分母为 $7+9=16$，唯一达到的是中项 $(3+4)/(7+9)=7/16$。这也解释了为什么 $N=12$ 的当前序列还没有中间项。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解 16.1。** 左分母事件对应 $x\ge1/2$，在 $\mathcal T$ 中横坐标 $x$ 的竖切片长度为 $x$。其面积是 $\int_{1/2}^1 x\,dx=3/8$，除以总面积 $1/2$，得极限概率 $3/4$。两个分母都大的区域是右上方正方形 $[1/2,1]^2$，仅左下角可在边界上，不影响面积 $1/4$；相应概率为 $1/2$。两者都由（16.1）应用到边界零面积的区域得出。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解 16.2。** 对 $t=2$，$h=1/2$，第一式给 $2(1/2+(1/2)\log(1/2))=1-\log2$。对 $t=4$，$h=1/4$，得 $2(3/4+(1/4)\log(1/4))=3/2-\log2$。第二式的 $\beta-\alpha\to0$ 且 $\beta/\alpha\to1$ 当 $t\downarrow4$，所以额外的两项都趋零，两式在接合处给出同一值。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解 16.3。** 对任意非负随机变量，点态写 $G^p=\int_0^G p t^{p-1}\,dt$，由非负积分的换序得 $\mathbb E G^p=p\int_0^\infty t^{p-1}\Pr(G>t)\,dt$，允许等于无穷。有限的初始区间积分有限，因为 $p>0$ 且尾概率至多一。远处由 $\Pr(G>t)\sim2/t^2$，积分和 $\int^\infty t^{p-3}dt$ 同敛散。故仅当 $p<2$ 时有限，临界 $p=2$ 为对数发散。这个结论是关于极限分布，并没有从弱收敛推出高阶矩收敛。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解 16.4。** $L_N$ 条间隙把 $[0,1]$ 分完，长度总和正好一，因此 $\mathbb E G_N=N^2/L_N\to\pi^2/3$。第十五章的极值说明 $G_N$ 最大为 $N$，最小为 $N/(N-1)$（$N\ge2$）。最大值只在首尾两个间隙取到（$N=2$ 恰只有这两个），故其抽中概率 $2/L_N$ 随 $N$ 增大趋零；其对平均的总贡献是 $2N/L_N$，也趋于零。不能从最大值线性增长推断平均同阶增长。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解 16.5。** 由（16.4），按位置抽样在极限中给任何事件乘以权重 $G$ 再除以 $\mathbb E G$，因此
$$
\Pr(G^{\rm pos}>t)=\frac{\mathbb E[G\,1_{\{G>t\}}]}{\mathbb E G}
=\frac{t\Pr(G>t)+\int_t^\infty\Pr(G>u)\,du}{\mathbb E G}.
$$
第二步把 $G$ 在 $\{G>t\}$ 上写成 $t+(G-t)$，对后项按尾概率积分。由均匀选间隙的尾式，分子两项分别渐近于 $2/t$ 与 $2/t$。除以 $\mathbb E G=\pi^2/3$ 得 $12/(\pi^2 t)$。尾从 $t^{-2}$ 变成 $t^{-1}$，所以后一种均值的尾部积分对数发散。这个差异完全来自按长度重加权，而不是分母上界的尺度变了。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

由 $R_n=n!(e-S_n)$ 及 $1/(n+1)<R_n<1/n$，有
$$
 \frac{1}{(n+1)!}<e-S_n<\frac{1}{n\,n!}
       =\frac{1+1/n}{(n+1)!}.
$$
故 $(n+1)!(e-S_n)$ 在 $1$ 与 $1+1/n$ 之间，趋于 $1$。首个缺失项不仅给下界，也给了等价量。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

用 $n=q$，则 $q!p/q$ 为整数，$q!e=B_q+R_q$，其中 $0<R_q<1/q\le1/2$。在此范围，$q!e$ 到整数的最近距离就是 $R_q$：左侧最近整数 $B_q$ 距离 $R_q$，右侧最近整数 $B_q+1$ 距离 $1-R_q>R_q$。因此
$$
 q!|e-p/q|\ge R_q>1/(q+1).
$$
若只知道 $R_q<1$，最近整数可能反在右边，就不能直接用 $R_q$ 作下界。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

$n=1$ 时 $f_1=b\pi x-bx^2$，所以 $F_1(0)=0-(-2b)=2b$。$n=2$ 时 $f_2=b^2(\pi^2x^2-2\pi x^3+x^4)/2$，故 $f_2''(0)=b^2\pi^2=ab$、$f_2^{(4)}(0)=12b^2$，得 $F_2(0)=12b^2-ab$。端点对称性给出 $I_1=4b,\ I_2=24b^2-2ab$，这些等式是在反设下的端点计算，不是把任意 $a,b$ 代入的积分公式。奇阶导数在 $F_n$ 的定义中没有出现；它们若出现在 $F_n'$，也被端点上的 $\sin x=0$ 消去。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

若 $P\ne0$，取 $J=\lfloor\deg P/2\rfloor$，令 $F=\sum_{j=0}^J(-1)^jP^{(2j)}$，则 $F''+F=P$ 由相邻项抵消；若 $P=0$ 可取 $F=0$。若两个多项式都满足方程，其差 $H$ 满足 $H''+H=0$。对于非零 $H$，最高次项不可能被低两次的 $H''$ 消掉，矛盾，因此多项式解唯一。取 $P=x^2$，得 $F=x^2-2$。边界公式给积分 $F(\pi)+F(0)=\pi^2-4$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

若 $e^{1/m}$ 是有理数，它非零，任何整数次幂（负次幂也一样）仍是有理数。取 $m$ 次幂就使 $e$ 有理，矛盾。对 $e^s$ 则不同：从一个整数次幂有理，不能推出底数有理，例如 $(\sqrt2)^2=2$。本题只说明这一步推理不能用，不是说较一般的指数无理性命题不成立。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

$D_2=2,\ D_3=6,\ D_5=60$。对 $n=5$，$\lceil n/2\rceil=3$，所以 $D_3\binom52=6\cdot10=60$，确是 $D_5$ 的倍数。若改用 $D_2$ 则只有 $20$，漏掉素因子 $3$。在原证明中，素幂 $3$ 并不大于较长一半的长度 $3$，因而不能指望二项式系数提供它所需的指数；它正是由 $D_3$ 而非 $D_2$ 提供。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

$n=1$ 的被积函数为 $-1+3/x-2/x^2$，积分为 $I_1=3\log2-2$。当 $n=2$，被积函数展开为 $x-6+13/x-12/x^2+4/x^3$，积分为
$$
 (4-1)/2-6+13\log2-12(1-1/2)+2(1-1/4)
 =13\log2-9.
$$
两个积分严格为正，所以 $\log2>2/3$、$\log2>9/13$，且 $9/13>2/3$（交叉相乘得 $27>26$）。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

此时 $4M=4(12-2\sqrt{35})<1$ 等价于 $47<8\sqrt{35}$。两边为正，平方后得 $2209<2240$，所以定理适用。把端点同时乘 $c$ 后，$M$ 变为 $cM$，而 $L$ 不变。由于 $M>0$，足够大的 $c$ 会使 $4cM\ge1$。这只是给定积分在新端点上的余量界不再够强；原来用 $a=5,b=7$ 得到的无理性结论当然不变。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

由 $I_n\le LM^n$ 得上极限不超过 $M$。反向取 $0<\eta<M$。被取幂的函数在内点 $\sqrt{ab}$ 达到 $M$，且连续，故存在一个正长度的子区间 $J_\eta\subset(a,b)$ 上函数皆不少于 $M-\eta$。于是
$$
 I_n\ge (M-\eta)^n\int_{J_\eta}\frac{dx}{x}.
$$
后一积分是固定正数，取 $n$ 次方根再令 $n\to\infty$，得下极限至少为 $M-\eta$；令 $\eta\downarrow0$ 得结论。乘公共分母后的 $4M$ 只是上界，不能由这里推出那个乘积的精确极限。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

设 $z_h=\binom nh a^{(n-h)/2}b^{h/2}\ge0$，则 $C_n=\sum_hz_h^2$，且 $\sum_hz_h=(\sqrt a+\sqrt b)^n$。由 Cauchy–Schwarz 及非负性，
$$
 \frac{(\sqrt a+\sqrt b)^{2n}}{n+1}
 \le C_n\le(\sqrt a+\sqrt b)^{2n}.
$$
取 $n$ 次方根得极限 $(\sqrt a+\sqrt b)^2$。有理逼近的误差为 $L-B_n/A_n=I_n/C_n>0$，故由第 4 题其 $n$ 次方根趋于
$$
 \frac{M}{(\sqrt a+\sqrt b)^2}
 =\left(\frac{\sqrt b-\sqrt a}{\sqrt b+\sqrt a}\right)^2 .
$$
这个极限依赖两端之比；同时按同一个因子缩放端点时，分子与分母上的缩放正好相消。

</div>

## 第十九章

### 平方根的全商与周期

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解 19.1。** 对 $\sqrt6$，整数部为二。取整与递推的结果为
$$
(P_1,Q_1,a_1)=(2,2,2),\qquad
(P_2,Q_2,a_2)=(2,1,4).
$$
再递推就回到 $(2,2,2)$，两种状态不同，故 $\sqrt6=[2;\overline{2,4}]$，最小周期二。

对 $\sqrt7$，整数部同为二，四个连续约化状态是
$$
(2,3,1),\quad(1,2,1),\quad(1,3,1),\quad(2,1,4).
$$
末状态再进一轮回到首状态，期间四个整数对互异，故最小周期四，$\sqrt7=[2;\overline{1,1,1,4}]$。两个例子的末项均为四，等于整数部的两倍，而末状态分母恰为一。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解 19.2。** 因 $m^2<m^2+1<(m+1)^2$ 对 $m\ge1$ 成立，故 $a_0=m$。递推给 $P_1=m,Q_1=1$，所以全商 $x_1=\sqrt{m^2+1}+m$ 的整数部是 $2m$。再递推得到
$$
P_2=2m-m=m,\quad Q_2=(m^2+1-m^2)/1=1.
$$
已经回到第一约化状态，因此最小正周期只能是一，所得连分数就是 $[m;\overline{2m}]$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解 19.3。** 这里仍有 $m^2<m^2+2<(m+1)^2$，其中最小的 $m=1$ 也成立。故整数部 $m$，第一约化状态为 $(P_1,Q_1)=(m,2)$。因为
$$
m<\frac{\sqrt{m^2+2}+m}{2}<m+\frac12,
$$
$a_1=m$，接着 $P_2=2m-m=m,Q_2=(D-m^2)/2=1$。此时 $a_2=2m$，再递推得到 $P_3=m,Q_3=D-m^2=2$，返回初态。两个状态分母不同，所以不能只有一项周期，确为二。于是 $\sqrt{m^2+2}=[m;\overline{m,2m}]$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解 19.4。** 若 $Q_j=1$ 且状态约化，正文判据的直接证明给 $P_j=a_0$，故 $a_j=2a_0$。反向若 $Q_j\ge2$，由 $P_j<\alpha$ 知 $x_j=(\alpha+P_j)/Q_j<\alpha<a_0+1\le2a_0$，所以整数部不可能为 $2a_0$。因此若整数部恰为 $2a_0$，正整数 $Q_j$ 只能为一。由式 (19.3)，$P_j$ 共有至多 $\lfloor\alpha\rfloor$ 种取值，$Q_j$ 共有至多 $\lfloor2\alpha\rfloor$ 种取值，最小周期内的整数状态互不相同，故
$$
\ell\le\lfloor\sqrt D\rfloor\,\lfloor2\sqrt D\rfloor.
$$
整除条件还能删掉许多矩形里的格点；这里仅给一个确定的有限上界。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解 19.5。** 把周期的起始全商记为 $y=[\overline{b_1,\ldots,b_k}]$，这里 $b_i$ 都为正整数，可以选取原连分数首项之后的一个周期。第十三章的矩阵计算给
$$
M=\prod_{i=1}^k
\begin{pmatrix}b_i&1\\1&0\end{pmatrix}
=\begin{pmatrix}A&B\\C&E\end{pmatrix}.
$$
因为周期末尾又回到 $y$，有 $y=(Ay+B)/(Cy+E)$，所以 $Cy^2+(E-A)y-B=0$。这里 $C>0$：第一矩阵下左项为一，之后右乘正部分商矩阵仍保持下左项严格为正（下右项非负）。因此得到非零二次整系数方程；$y$ 为无理数，不可能满足非零一次有理系数方程，故代数次数是二。原数 $x$ 由 $y$ 施加一段有限前缀的整数系数可逆分式变换得到，反变换也为有理系数，故 $\mathbb Q(x)=\mathbb Q(y)$。因此 $x$ 的代数次数同样为二，清分母即可得到二次整系数方程。这里只证明了最终周期蕴含二次无理性。

</div>

## 第二十章

### Pell 方程与最小生成元

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解 20.1。** $\sqrt2=[1;\overline2]$ 周期一，负一最小单位为 $\varepsilon_-=1+\sqrt2$，正一最小单位为 $\varepsilon_+=\varepsilon_-^2=3+2\sqrt2$。正一解来自 $\varepsilon_+$ 的正整数次幂：
$$
3+2\sqrt2,\qquad17+12\sqrt2,\qquad99+70\sqrt2.
$$
负一解来自 $\varepsilon_-\varepsilon_+^j$，$j=0,1,2,\ldots$，前三项为
$$
1+\sqrt2,\qquad7+5\sqrt2,\qquad41+29\sqrt2.
$$
每次乘 $\varepsilon_+$ 时系数按 $(u,v)\mapsto(3u+4v,2u+3v)$ 变化，而平方范数保持不变，因为 $N(\varepsilon_+)=1$。因此两组整数对分别是 $(3,2),(17,12),(99,70)$ 和 $(1,1),(7,5),(41,29)$，并按正分母递增。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解 20.2。** 由练习 19.2，$\sqrt{m^2+1}$ 的最小周期为一。第零个渐近分数 $m/1$ 给负一最小解 $(m,1)$，单位为 $m+\sqrt{m^2+1}$。平方为
$$
\varepsilon_+=2m^2+1+2m\sqrt{m^2+1}.
$$
由定理 20.3 与正单位证明，它给出正一最小解 $(2m^2+1,2m)$。也可直接验算
$$
(2m^2+1)^2-(m^2+1)(2m)^2=1.
$$
所有正一正整数解对应 $\varepsilon_+^r$（$r\ge1$）；负一解对应 $(m+\sqrt{m^2+1})\varepsilon_+^r$（$r\ge0$）。这里不只给两个可能的整数对，而是借周期与单位最小性说明了它们如何生成全部解。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解 20.3。** $\sqrt{13}$ 整数部为三，连续约化状态 $(P_j,Q_j,a_j)$ 为
$$
(3,4,1),(1,3,1),(2,3,1),(1,4,1),(3,1,6).
$$
下一项重新到 $(3,4,1)$，故最小周期五。第 $j-1=4$ 号渐近分数 $[3;1,1,1,1]=18/5$ 给负一最小单位 $18+5\sqrt{13}$，平方范数为 $324-325=-1$。把它平方得到
$$
(18+5\sqrt{13})^2=649+180\sqrt{13}.
$$
所以正一最小解为 $(649,180)$。直接核对 $649^2=421201$、$13\cdot180^2=421200$，平方差为一。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解 20.4。** 若 $u^2-3v^2=-1$，模三给 $u^2\equiv2\pmod3$，而模三平方只可能为零或一，矛盾。另一方面 $\sqrt3=[1;\overline{1,2}]$ 可由练习 19.3 中 $m=1$ 得到，故周期二。正一最小解来自 $[1;1]=2$，即 $(2,1)$。所有正一方程的正整数解都恰为
$$
u+v\sqrt3=(2+\sqrt3)^r,\qquad r=1,2,\ldots .
$$
最初两项是 $2+\sqrt3$ 和 $7+4\sqrt3$，故整数对为 $(2,1),(7,4)$。它们的平方差分别为 $4-3=1,\ 49-48=1$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解 20.5。** 对 $D=8$，取整给 $a_0=2$，第一约化状态是 $(2,4,1)$，第二是 $(2,1,4)$，然后返回第一状态，所以 $\sqrt8=[2;\overline{1,4}]$ 周期二。第一个正一解来自 $[2;1]=3$，即 $(u,v)=(3,1)$，验算 $9-8=1$。周期为偶数，负一没有解；也可以独立模八，若负一可解则 $u^2\equiv7\pmod8$，但平方余数只能为零、一、四。本章的证明只需要 $\sqrt D$ 无理，使 $1,\sqrt D$ 在有理数上线性独立，并且环 $\mathbb Z[\sqrt D]$ 在共轭与乘法下封闭。可逆性的证明仅在这个环内用整数范数为 $\pm1$，没有要求它含有数域中的全部代数整数。因此 $D$ 含平方因子并不破坏上述普通 Pell 方程结论。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解 21.1。** 除数的共轭乘进去可得
$$
 \frac{8+5i}{3+i}=\frac{29+7i}{10}.
$$
最近格点为 $3+i$，乘回得 $(3+i)(3+i)=8+6i$，所以余数为 $-i$，范数一，小于除数范数十。余数是单位，最大公因子因此可取一。将余数等式乘 $i$ 得 $1=i(8+5i)-(3i-1)(3+i)$，正是一个 Bézout 等式。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解 21.2。** 有 $(9+3i)-(6+2i)=3+i$，且 $6+2i=2(3+i)$，故算法最终的非零余数为 $d=3+i$。上面的减法式已是 Bézout 等式。乘四个单位得到所有相伴元素 $3+i,-3-i,-1+3i,1-3i$。它们互异且范数全为十；最大公因子的唯一性只到这些相伴写法为止。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解 21.3。** $2=-i(1+i)^2$；三为三模四，因此在环中仍素。其余三个都为一模四，分别有
$$
 13=(3+2i)(3-2i),\quad17=(4+i)(4-i),\quad29=(5+2i)(5-2i).
$$
各因子的范数分别是十三、十七、二十九，都是普通素数，故各自不可约。每对共轭因子中实部、虚部均非零且绝对值不等，因此不相伴。恰后三种有理素数对应两个不相伴的素因子。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解 21.4。** 此时 $h=6$，Wilson 等式给 $(6!)^2\equiv-1\pmod{13}$；$720\equiv5\pmod{13}$，可选 $m=5$。计算 $13/(5+i)=(5-i)/2$，取整为 $q=2$，则余数 $3-2i$，范数十三。再算 $(5+i)/(3-2i)=1+i$，恰整除。故最大公因子相伴于 $3-2i$，范数十三，且其共轭 $3+2i$ 给另一分裂因子。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解 21.5。** 乘共轭得
$$
 \frac{a+bi}{1+i}=\frac{a+b}{2}+i\frac{b-a}{2}.
$$
商是高斯整数恰当两个坐标奇偶性相同。又 $(1+i)^2=2i$ 相伴于二，所以它整除恰当二整除两坐标。按唯一分解写 $a+bi=(1+i)^e w$，其中 $1+i\nmid w$。由第一条，$w$ 的两个坐标一奇一偶，所以 $N(w)$ 为奇数。于是 $N(a+bi)=2^eN(w)$，证明所说指数等于 $e$（允许 $e=0$）。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解 22.1。** $325=5^2\cdot13$，两个分裂素数的指数为二、一；(22.1) 得 $r_2(325)=4\cdot3\cdot2=24$，(22.4) 得 $r_2^{\mathrm{prim}}(325)=16$。直接找到
$$
 (x,y)=(1,18),(6,17),(10,15).
$$
每对的坐标都不相等且非零，各可交换并独立换符号得到八点。由已证明的总数为二十四知列表已穷尽；前两对互素，最后一对最大公因子五，因此正好十六个本原格点。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解 22.2。** 依次考察素因子：
- $2$ 仅有一次二，故全体和本原表示数都是四。
- $8=2^3$ 无惰性素数，故全体表示数四，但被四整除，故本原表示数零。
- $225=3^2\cdot5^2$，三的指数偶，因此全体表示数 $4(2+1)=12$；然而含三模四的素因子三，所有格点至少两坐标同为三的倍数，本原表示数零。
- $65=5\cdot13$，全体表示数 $4\cdot2\cdot2=16$，本原表示数也为十六。
这些差异说明范数的可表示性允许偶次惰性因子或任意次二，而本原性还额外要求不能出现这种公共素因子。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解 22.3。** $100=2^2\cdot5^2$，其奇约数是 $1,5,25$，各 $\chi_4=1$；所有偶约数的 $\chi_4=0$，故 $r_2(100)=12$。平方整除的 $d$ 只有 $1,2,5,10$，Möbius 值依次为 $1,-1,-1,1$。故
$$
 r_2^{\mathrm{prim}}(100)=r_2(100)-r_2(25)-r_2(4)+r_2(1)
 =12-12-4+4=0.
$$
其中 $r_2(25)=12$ 来自一模四的平方素因子，$r_2(4)$ 与 $r_2(1)$ 都为四。此结果也符合四整除时不能本原的结论。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解 22.4。** 互素保证 $u,v$ 的正素因子集合不相交。若其中有任意一个含奇数次三模四素因子，$uv$ 也含同样的奇指数，三者的乘法关系变为零等于零。否则将 (22.1) 中的独立乘积拆成分别来自 $u,v$ 的两份，立即给 $r_2(uv)=r_2(u)r_2(v)/4$。本原计数同理：若 $u$ 或 $v$ 含禁用素因子或四为其因子，乘积也不满足本原条件；否则由互素知乘积也没有禁用因子，且二的指数仍不超过一，$\omega_1(uv)=\omega_1(u)+\omega_1(v)$，由 (22.4) 得乘法关系。互素条件不能去掉：取 $u=v=5$，则 $r_2(5)=8$，但 $r_2(25)=12\ne16$；本原表示数 $r_2^{\mathrm{prim}}(5)=8$，而 $r_2^{\mathrm{prim}}(25)=8\ne16$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解 22.5。** 设 $R=\sqrt X$、$c=\sqrt2/2$。此时 $R\ge1$，内外圆盘半径 $R-c,R+c$ 均非负。单位方格面积界给
$$
 \pi(R-c)^2-1\le\sum_{n\le X}r_2(n)
                 \le\pi(R+c)^2-1 .
$$
与 $\pi X$ 比较，两侧差的绝对值均至多 $2\pi Rc+\pi c^2+1=\sqrt2\pi\sqrt X+\pi/2+1$。本原计数借 (22.5) 作平方因子的有限反演，主项与误差分开即得 $\pi X\sum_{d\ge1}\mu(d)/d^2+O(\sqrt X\log(2X))=(6/\pi)X+O(\sqrt X\log(2X))$；其中尾项以 $\sum_{d>\sqrt X}d^{-2}=O(X^{-1/2})$ 控制。全体非零格点数为 $\pi X+O(\sqrt X)$，两式除以 $X$ 后相除，所求比例趋于 $(6/\pi)/\pi=6/\pi^2$，分母极限非零。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1 解。** 基矩阵为 $\begin{pmatrix}2&1\\0&3\end{pmatrix}$，故余体积为六。对非零向量 $u=(2m+n,3n)$，若 $n\ne0$，则 $\|u\|_\infty\ge3$；若 $n=0,m\ne0$，则 $\|u\|_\infty=2|m|\ge2$，取 $(m,n)=(1,0)$ 恰达二。因此最小最大坐标范数为二。用闭正方形 $[-\sqrt6,\sqrt6]^2$，面积为 $4\Delta=24$，由定理 23.2 只保证 $\|u\|_\infty\le\sqrt6$，约为 $2.45$，不必先知道实际最短向量。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2 解。** 该半开单位盒的体积是一，与 $\mathbb Z^d$ 的余体积相同。若 $x,y\in S$，每个坐标差都严格介于 $-1$ 和 $1$。若所有差都是整数，则每个差必为零，故 $x=y$。在引理的证明中，此时折叠后的重数函数恰为一，积分恰等于基本平行体体积，无法迫使某点有两个不同的平移见证。因此严格不等式不能一般地改成等号。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3 解。** 闭圆盘面积若等于 $4\Delta=36$，半径就是 $R=6/\sqrt\pi$，故得到某个非零向量的欧氏范数至多此值。闭正方形边长若为六，则面积也为三十六，取中心在原点，就得到某个非零向量的最大坐标范数至多三。这两项是
$$
 \min_{u\in\Lambda\setminus\{0\}}\|u\|_2\le\frac6{\sqrt\pi},
 \qquad
 \min_{u\in\Lambda\setminus\{0\}}\|u\|_\infty\le3 .
$$
后者只控制各坐标，不能据此声称欧氏范数也不超过三。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4 解。** 取十六个以 $(c_1,c_2)$ 为中心的开正方形，$c_i\in\{-3/2,-1/2,1/2,3/2\}$，每个正方形边长 $4/5$、边平行于坐标轴。它们互不相交，各坐标区间中没有整数，故没有任何整数格点。其并集中心对称，面积 $16(4/5)^2=256/25>4$。再与开正方形 $(-1/20,1/20)^2$ 取并，后者只含原点这一个整数格点。所得集合有界、开、中心对称，含原点，面积仍大于四，却没有非零格点。这并不反驳 Minkowski 定理，因为这些不相连的小正方形之并不是凸集。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5 解。** 两基向量组成的矩阵行列式为 $3\cdot2-1\cdot1=5$。给定闭矩形面积为 $(2\cdot5/2)(2\cdot2)=20=4\Delta$，因此本章闭凸体等号结论保证存在非零格点。具体计算两基向量之差，得到 $(3,1)-(1,2)=(2,-1)$，其两个坐标绝对值分别为二和一，故属于该矩形；而且二者均严格小于各自半边长，实际也在开矩形里。这里虽然开矩形的面积刚好等于门槛，但通过直接构造仍证实此特例成立，并不是从一般严格体积定理推出的。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1 解。** 当 $p=7$ 时，取 $a=2,b=3$，则 $a^2+b^2=4+9=13=2\cdot7-1$，满足要求。当 $p=11$ 时，取 $a=1,b=3$，则 $a^2+b^2=1+9=10=11-1$。两次都是整数同余，直接核对即可。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2 解。** 四个基向量依次为
$$
 (7,0,0,0),\quad(0,7,0,0),\quad(2,3,1,0),\quad(3,-2,0,1).
$$
其矩阵上三角，行列式为 $7\cdot7\cdot1\cdot1=49$，故余体积为四十九。取 $u=v=1$，条件给 $x\equiv5\pmod7$、$y\equiv1\pmod7$。选 $x=-2,y=1$，得到格点 $(-2,1,1,1)$，平方长度为 $4+1+1+1=7$。它的确等于第三、第四基向量之和减去第一基向量。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3 解。** 令 $a=(2,1,0,0)$、$b=(-2,1,1,1)$。由引理的矩阵乘法，
$$
 M(a)b=\begin{pmatrix}
 2&-1&0&0\\
 1&2&0&0\\
 0&0&2&-1\\
 0&0&1&2
 \end{pmatrix}\begin{pmatrix}-2\\1\\1\\1\end{pmatrix}
 =\begin{pmatrix}-5\\0\\1\\3\end{pmatrix}.
$$
所以 $35=(-5)^2+0^2+1^2+3^2=25+1+9$。其中每个输出坐标都来自乘法恒等式，而不是直接试凑四个平方。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4 解。** 平方数模八只能是 $0,1,4$。三个这样的数的和不可能模八等于七：若没有四，和至多三；若恰有一个四，和只能为四至六；若有两个四，和只能为八或九（第三项为零或一）；若有三个四，和为十二。故 $8m+7$ 不可能写成三平方。

若 $x^2+y^2+z^2$ 是四的倍数，平方数模四只能是零或一，三个数之和模四为零强制三个平方都模四为零，所以 $x,y,z$ 均为偶数。若 $4^k(8m+7)$ 有三平方表示，连续除以四，每次把三坐标同时除以二；重复 $k$ 次便将 $8m+7$ 表为三个平方，矛盾。这只证明给定形式的必要障碍，并没有证明不属于这一形式的整数都可三平方表示。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5 解。** 该球的体积为
$$
 \frac{\pi^2}2 R^4=\frac{361\pi^2}{200}p^2
     >\frac{3249}{200}p^2=16.245p^2>16p^2 .
$$
仍超过余体积 $p^2$ 的十六倍，因此存在非零格点。其平方长度是 $p$ 的正整数倍，但小于 $19p/10<2p$，故只能等于 $p$。缩小球并未破坏两个关键条件：体积须严格超过门槛，平方半径须至多为下一正倍数。在此开球中，半径平方甚至严格小于 $2p$。

</div>

## 第二十五章　虚二次域的理想画成一张格子，为什么每个理想类都有小代表

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

设 $\omega=(1+\sqrt{-11})/2$，则 $\mathcal O_K=\mathbb Z[\omega]$、$D=-11$；Minkowski 界为 $2\sqrt{11}/\pi$，介于二与三之间。$\omega$ 满足 $X^2-X+3=0$，模二约化为 $X^2+X+1$，在 $\mathbb F_2$ 没有根，故
$$
\mathcal O_K/(2)\simeq\mathbb F_2[X]/(X^2+X+1)\simeq\mathbb F_4 .
$$
若有范数二理想，它包含 $(2)$，因此对应这个域商中的极大理想，其进一步商必须为 $\mathbb F_2$。然而四元素域唯一极大理想为零，商仍是四元素域，矛盾。故没有范数二理想，范数界迫使每个类都由范数一理想代表，所以类数一。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

设 $\beta=\sqrt{-6}$，$\mathcal O_K=\mathbb Z[\beta]$、$D=-24$。范数界 $2\sqrt{24}/\pi$ 介于三和四之间。模二、模三的 $X^2+6$ 都变为 $X^2$，所以两素数各只有一个范数分别为二、三的素理想 $P=(2,\beta)$、$Q=(3,\beta)$，并由素理想分解及范数得到 $(2)=P^2,(3)=Q^2$。$\beta$ 同时属于 $P,Q$；因二者互素，$(\beta)\subseteq PQ$，而两个整理想范数都是六，故 $(\beta)=PQ$。因此 $[P]^2=1$、$[Q]=[P]^{-1}=[P]$。范数界表明各理想类只能是 $1,[P]$ 或 $[Q]$，即至多两类。若 $P$ 为主理想，需有 $a^2+6b^2=2$ 的整数解，这是不可能的。所以非平凡类确实存在，类数为二，非平凡类可由 $P$ 或 $Q$ 代表。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

$\mathcal O_K=\mathbb Z[\sqrt{-10}]$，$D=-40$。Minkowski 界 $2\sqrt{40}/\pi$ 介于四和五之间。设 $\beta=\sqrt{-10}$，模二的 $X^2+10$ 为 $X^2$，故二上方唯一素理想 $P=(2,\beta)$ 的范数二，且 $(2)=P^2$。模三多项式为 $X^2+1$，在 $\mathbb F_3$ 无根，故三的剩余商是九元素域，没有范数三的理想。范数四的理想分解成素理想乘积后，各素范数必须整除四，也只能在二上方；这里唯一素理想范数二，所以范数四理想仅为 $P^2=(2)$，属于单位类。至此范数界只留下 $1,[P]$ 两个候选。由于 $a^2+10b^2=2$ 不存在整数解，$P$ 不是主理想，类数为二。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

$\omega=(1+\sqrt{-3})/2$，$\mathcal O_K=\mathbb Z[\omega]$、$D=-3$，范数界 $2\sqrt3/\pi<2$，故类数一。又
$$
N(a+b\omega)=a^2+ab+b^2=(a+b/2)^2+3b^2/4.
$$
整数环元素为单位当且仅当范数一：若已是单位，元素范数为正整数且乘逆元范数得一；若范数一，$\bar\alpha$ 是整元素且 $\alpha\bar\alpha=1$。由方程得 $b=0,\pm1$。$b=0$ 时 $a=\pm1$；$b=1$ 时 $a=0,-1$；$b=-1$ 时 $a=0,1$。全部单位为 $\pm1,\pm\omega,\pm(\omega-1)$，共六个。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

$\omega^2-\omega+6=0$，故 $N(a+b\omega)=a^2+ab+6b^2=(a+b/2)^2+23b^2/4$。Minkowski 界 $2\sqrt{23}/\pi$ 介于三和四之间。模二与模三的多项式均为 $X(X-1)$，故范数二理想为 $P,\bar P=(2,\omega-1)$，范数三理想为 $Q,\bar Q=(3,\omega-1)$。有 $(2)=P\bar P$、$(3)=Q\bar Q$。$\omega\in P\cap Q=PQ$，而 $N(\omega)=6=N(PQ)$，因此 $(\omega)=PQ$，即 $[Q]=[P]^{-1}$。所以所有候选类仅为 $1,[P],[P]^{-1}$。

另一方面 $N(1+\omega)=1+1+6=8$，所以 $(1+\omega)$ 的素因子只可能在二上方。它模 $P$ 的像是一，模 $\bar P$ 的像为零，故从素理想分解与范数知 $(1+\omega)=\bar P^3$。因此 $[P]^3=1$。若 $[P]=1$，需有元素范数二，但上面的范数完成平方表明 $b\ne0$ 时范数至少 $23/4$，$b=0$ 时为整数平方，也不可能为二。故 $[P]\ne1$，其阶正好为三，三种候选类确实不同，类数三。

</div>

## 第二十六章　同一张理想格，怎样选出唯一的正定二次型

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

原判别式为 $6^2-4\cdot2\cdot7=-20$。取变量替换 $(x,y)=(u-v,v)$，矩阵 $\begin{pmatrix}1&-1\\0&1\end{pmatrix}$ 行列式一。代入得
$$
2(u-v)^2+6(u-v)v+7v^2
=2u^2+2uv+3v^2 .
$$
新系数为 $(2,2,3)$，满足 $|b|=a=2\le c=3$，且边界 $b\ge0$。判别式为 $4-24=-20$，与原型一致。因为该变量变换在 $\mathbb Z^2$ 上有整数逆，二者表示的值通过同一个格的基变换一一对应。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

由 $1\le a\le\sqrt{23/3}<3$，只需考察 $a=1,2$。判别式为奇数，$b$ 也是奇数。$a=1$ 时只能取 $b=1$（边界取正），$c=(1+23)/4=6$。$a=2$ 时可取 $b=\pm1$，各得 $c=(1+23)/8=3$。三型分别为
$$
(1,1,6),\qquad(2,1,3),\qquad(2,-1,3).
$$
都本原且满足约化条件。写 $\omega=(1+\sqrt{-23})/2$，按（26.2）它们对应整数环、$(2,\omega)$、$(2,\omega-1)$。它们是不同的约化型，故定理 26.2 说明彼此不能正规等价；因此也给三个不同的理想类。这里不用先算理想类的乘法也能核对类数。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

取保定向变量交换 $(x,y)=(-v,u)$，矩阵 $\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ 行列式一，则
$$
2x^2+xy+2y^2=2u^2-uv+2v^2 .
$$
所以两型正规等价。因 $a=c=2$，边界条件（26.3）要求 $b\ge0$，只有 $(2,1,2)$ 是约化型，另一个虽满足 $|b|\le a\le c$ 的两条不等式，却不满足符号约定。因此类数中只能计一次，不能把变量交换前后的同一类算成两个。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

该理想的基 $\alpha=2,\beta=1+\sqrt{-5}$ 在复平面有 $\operatorname{Im}(\bar\alpha\beta)=2\sqrt5>0$。相对于整基 $(1,\sqrt{-5})$，这两个向量的坐标矩阵为 $\begin{pmatrix}2&1\\0&1\end{pmatrix}$，故 $N(I)=2$。代入（26.1），
$$
q_I(x,y)=\frac{|2x+(1+\mathrm i\sqrt5)y|^2}{2}
=\frac{(2x+y)^2+5y^2}{2}
=2x^2+2xy+3y^2.
$$
判别式为 $2^2-4\cdot2\cdot3=-20$，系数最大公因数一，满足 $|b|=a=2\le c$ 且 $b\ge0$。所以恰是正文列出的第二种约化型。面积归一化中的分母二是理想指数，不是某个生成元的范数；这一理想实际上非主，正是上一章计算的例子。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

$D=-31$，约化型有 $1\le a\le\sqrt{31/3}<4$，且 $b$ 奇数。$a=1$ 时符号边界只保留 $b=1$，$c=(1+31)/4=8$。$a=2$ 时 $b=\pm1$，$c=(1+31)/8=4$，两个型均满足约化。$a=3$ 时可选 $b=-1,1,3$（$b=-3$ 边界排除），其中 $b^2+31$ 分别为三十二、三十二、四十，都不能被十二整除，不给整数 $c$。所以列表恰为
$$
(1,1,8),\qquad(2,1,4),\qquad(2,-1,4).
$$
均本原且约化，由唯一性它们代表三个不同的正规等价类。再由与理想类的双射，得到类数三，无需事先知道某个理想与其逆的乘法或由谁生成。这里使用的是集合的基数对应，不是从单个二次型的表示整数集合直接猜出理想乘法。

</div>

## 第二十七章　Eisenstein 整数、三角格上的范数与素数分解

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

用公式取 $a=2,b=-1,c=1,d=2$，乘积的常数项为 $2-(-2)=4$，$\omega$ 系数为 $4-1+2=5$，所以得到 $4+5\omega$。两因子范数分别为 $4+2+1=7$、$1-2+4=3$，乘积范数为 $16-20+25=21$，恰为 $7\cdot3$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

平方配方 $N(a+b\omega)=(a-b/2)^2+3b^2/4=1$ 给 $b=-1,0,1$。当 $b=0$，得 $a=\pm1$；当 $b=1$，得 $a(a-1)=0$，所以 $a=0,1$；当 $b=-1$，得 $a(a+1)=0$，所以 $a=0,-1$。六个元素为 $1,-1,\omega,1+\omega,-\omega,-1-\omega$，即 $\pm1,\pm\omega,\pm\omega^2$。若范数为一，共轭就是逆；若为单位，范数乘以逆的范数等于一，两个正整数必均为一。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

$2,5,11$ 模三余二，因此保持素元；$3$ 分歧；$7,13,19$ 模三余一，都分裂成两个不相伴共轭素元。七可取 $2-\omega$，范数 $4+2+1=7$。十三可取 $3-\omega$，范数 $9+3+1=13$。两者各与自己的共轭相乘，分别得到普通整数七、十三。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

在模七下，$2^2+2+1=7=0$，$4^2+4+1=21=0$，故恰有两个根 $2,4$。元素 $\omega-2$ 在第一评价映射中值为零，在第二中值为二非零。两个核不同，按定理27.5 各由范数为七的素元生成，且共轭交换二者；不相同的主理想意味着生成元不相伴。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

取 $a=3,b=2$，乘法矩阵

$$
M_z=\begin{pmatrix}3&-2\\2&1\end{pmatrix}
$$

的行列式为七。因此主理想指数与范数都为七。普通素数七不能分解为两个超过一的整数范数，故 $z$ 不可约，在此 Euclidean 环中便是素元。七模三余一，按定理27.5 分裂为两个不相伴的共轭素元。因为 $z\bar z=7$，唯一分解迫使 $z,\bar z$ 分别对应这两类，故不相伴。

</div>

## 第二十八章　六角二次型的表示数、本原表示与格点总数

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

根据分解类型，

$$
\begin{array}{c|rrrrrrrr}
n&1&3&4&7&9&10&21&28\\\hline
R(n)&6&6&6&12&6&0&12&12\\
R_{\rm prim}(n)&6&6&0&12&0&0&12&0
\end{array}
$$

其中 $4,28$ 含模三余二的素因子二且指数为偶数，故虽有表示却全非本原；$9$ 含三的平方；$10=2\cdot5$ 的两个模三余二素数指数为奇数，完全无表示。本原表示数不为零的整数是 $1,3,7,21$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

$84=2^2\cdot3\cdot7$，二保持素元，指数二满足表示条件；七分裂且指数一，因此 $R(84)=6(1+1)=12$。任一范数为 $84$ 的表示元素必须含因子 $2$ 恰一次，且由其他素数指数得知三不整除它、七也不可能同时含有两个分裂因子。因此其两坐标最大公因数恰为二。除以二后所得二次型值变为 $84/4=21$，是本原表示。反之 $21=3\cdot7$ 的每个本原表示乘二得到一个 $84$ 的表示，故 $R(84)=R(21)=12$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

两个素数七、十三均模三余一。全部表示数为

$$
R(n)=6(2+1)(1+1)=36.
$$

本原表示仅允许每个分裂素数的全部指数落于两相伴类别之一（准确地说，是两个不相伴的共轭素元之一），故 $R_{\rm prim}(n)=6\cdot2^2=24$。七的指数二有三种分配 $(2,0),(1,1),(0,2)$；其中 $(1,1)$ 使表示元素含普通因子七而非本原。十三指数一只有 $(1,0),(0,1)$ 两种分配，不会因十三造成公共坐标因子。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

$63=3^2\cdot7$，平方除数 $g^2$ 只对应 $g=1,3$，所以

$$
R_{\rm prim}(63)=R(63)-R(7)=12-12=0.
$$

这与含三的平方不能本原一致。$49=7^2$，平方除数对应 $g=1,7$，故

$$
R_{\rm prim}(49)=R(49)-R(1)=18-6=12.
$$

由本原乘法公式，后者仅含一个模三余一素数，确有 $6\cdot2=12$ 个本原表示。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

记 $C=2\pi/\sqrt3>0$。全部非零整数对的总数为 $CX+O(\sqrt X)$，本原总数为 $(C/\zeta(2))X+O(\sqrt X\log X)$，故两者之比满足

$$
\frac{(C/\zeta(2))X+O(\sqrt X\log X)}{CX+O(\sqrt X)}
=\frac1{\zeta(2)}+O\left(\frac{\log X}{\sqrt X}\right).
$$

这里对每个范数值 $n$ 计了 $R(n)$ 个整数对，含多个表示的整数获得多次权重。若换成只计可表示的不同整数，即每个 $n$ 不论有多少表示都计一次，则分子、分母都变了，无法从上式直接求得其比例。

</div>

## 第二十九章　Lagrange 常数与单模不变性

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

变换 $x\mapsto1/(x+2)$ 对应矩阵 $\begin{bmatrix}0&1\\1&2\end{bmatrix}$，行列式为负一，所以 $L(1/(x+2))=L(x)$。若原逼近为 $p/q$，新分数为 $q/(p+2q)$（当新分母非零时）。公因子若同时整除 $q$ 与 $p+2q$，也整除 $p$，故新分数既约；若新分母为负，可同时改变分子分母符号。原逼近趋近无理数 $x$ 时，分母 $p+2q$ 的绝对值趋于无穷，不会最终为零。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

令 $A=[\overline{1,3}]$、$B=[\overline{3,1}]$，则 $B=3A$，且 $A^2-A-1/3=0$，所以
$$
 A=\frac{3+\sqrt{21}}6,\qquad B=\frac{3+\sqrt{21}}2.
$$
两种尾项之和的极限分别为 $2A-1=\sqrt{21}/3$ 与 $2B-3=\sqrt{21}$。因此从部分商三开始的全商所对应的奇偶子序列决定上极限，$L(x)=\sqrt{21}$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

若正下标部分商无界，则存在下标趋于无穷的一列，使 $a_{j+1}\to\infty$。有 $\alpha_{j+1}\ge a_{j+1}$、$\beta_j\ge0$，故 $L(x)=+\infty$。反之若所有正下标部分商都不超过某个整数 $M$，则 $\alpha_{j+1}<M+1$、$0\le\beta_j\le1$，所以 $L(x)\le M+2<\infty$。两方向合在一起就是所要的等价关系。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

代入二周期公式得
$$
 L(x)=3\sqrt{1+4/(2\cdot3)}=\sqrt{15},\qquad c(x)=1/\sqrt{15}.
$$
常系数二给 $L=\sqrt8$ 及 $c=1/\sqrt8$。因为 $\sqrt{15}>\sqrt8$，前一个尾部允许渐近更小的平方尺度误差常数。这里比较的是无穷多个大分母可以接近的阈值，而非每一个分母都更好的结论。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

对两个连续的正整数 $u,v$，有
$$
 (T_v\circ T_u)'(s)=\frac1{(v(u+s)+1)^2}
 \le\frac14\qquad(0\le s\le1).
$$
且 $T_v,T_u$ 都将区间 $[0,1]$ 映入自身。把公共的 $2k$ 个递推动作两两组合，每一步组合都把此前两值之差缩小至多四分之一。初始差至多一，因此最终差至多 $4^{-k}$。在双向尾项公式中，若正向尾部保持不变，那么舍掉距当前位置至少 $2k$ 个递推动作的更远前缀，对相应和式的影响也至多 $4^{-k}$。

</div>

## 第三十章　Lagrange 谱的第一间隙

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

选每一次相邻的 $(1,2)$ 中部分商二作为 $a_{j+1}$。反向尾项以一开头，至少为 $1/2$；正向尾项在移去整数二后以一或二开头，至少为 $1/3$。故
$$
 \alpha_{j+1}+\beta_j\ge 2+\frac12+\frac13=\frac{17}6.
$$
这些位置无限多，上极限也至少为 $17/6$。平方后 $(17/6)^2=289/36$，而八为 $288/36$，故此下界严格大于 $\sqrt8$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

题意给出无穷多个 $j$ 满足 $a_{j+1}\ge4$。在这些位置 $\alpha_{j+1}\ge4$，加上非负 $\beta_j$ 后仍至少为四，故 $L(x)\ge4$，进而 $c(x)\le1/4<1/\sqrt8$。因此不可能等于 $1/\sqrt8$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

矩阵 $\begin{bmatrix}2&3\\1&2\end{bmatrix}$ 行列式为 $4-3=1$，故单模不变性给 $L(y)=L(\varphi)=\sqrt5$。第一谱点的分类表明它的部分商最终恒为一。也可直接计算：$y-1=(\varphi+1)/(\varphi+2)$，其倒数为 $1+1/(\varphi+1)$，再取余数倒数为 $\varphi+1=2+1/\varphi$。因此 $y=[1;1,2,1,1,\ldots]$，确实在有限前缀后只剩一。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

若 $c(x)>6/17$，则 $L(x)<17/6$。凡是部分商三或更大的数无穷多出现的情形，都有 $L(x)\ge3$；尾部只有一与二且两者无穷多出现时，也有 $L(x)\ge17/6$。这两种都被排除，故尾部最终恒一或恒二，相应 $c(x)$ 只能为 $1/\sqrt5$ 或 $1/\sqrt8$。若把假设放宽为不小于 $6/17$，本章的非严格下界未排除 $L(x)=17/6$ 的可能；要包括边界需要另外证明。这并不表示已经构造出该边界谱值。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

二周期公式给 $L(x)=2\sqrt{1+4/2}=\sqrt{12}=2\sqrt3$，故 $c(x)=1/(2\sqrt3)$。这个值满足换界引理的估计，因为 $2\sqrt3>17/6$。它证明 $\mathcal L$ 含一个大于 $\sqrt8$ 的有限值，却没有排除 $(\sqrt8,2\sqrt3)$ 中存在其他值，故不能据此断言它是第三个谱点。本章只精确确定了最小的两个谱点。

</div>

## 第三十一章　约化二次无理数与 Lagrange 周期定理

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

令 $z=[\overline{3}]$，则 $z=3+1/z$，所以 $z^2-3z-1=0$，判别式为十三，非平方，故这个多项式为最小多项式。较大根为 $(3+\sqrt{13})/2>1$，共轭为 $(3-\sqrt{13})/2$。由 $3<\sqrt{13}<5$ 得共轭严格介于负一与零之间，所以较大根约化。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

首先 $x_0=\sqrt7$、$a_0=2$。于是
$$
 \begin{aligned}
 x_1&=(\sqrt7+2)/3,&a_1&=1,\\
 x_2&=(\sqrt7+1)/2,&a_2&=1,\\
 x_3&=(\sqrt7+1)/3,&a_3&=1,\\
 x_4&=\sqrt7+2,&a_4&=4,\\
 x_5&=(\sqrt7+2)/3=x_1.
 \end{aligned}
$$
这些等式由逐步减去整数部再取倒数、用共轭有理化分母得到。$x_0'=-\sqrt7<-1$，未约化；$x_1'=(2-\sqrt7)/3$ 已介于负一与零，且 $x_1>1$，所以第一个约化全商是 $x_1$。上述四个状态不同，故循环的最短周期为 $(1,1,1,4)$，整个展开为 $[2;\overline{1,1,1,4}]$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

约化界要求 $A=1,2,3$、负整数 $B$ 满足 $-\sqrt{13}<B<0$，且因判别式十三模四为一，$B$ 必为奇数，故只能为负一或负三。若 $B=-1$，则 $C=-3/A$，整数候选为 $(1,-1,-3)$ 与 $(3,-1,-1)$；前者共轭 $(1-\sqrt{13})/2<-1$，后者较大根 $(1+\sqrt{13})/6<1$，二者都不约化。若 $B=-3$，则 $C=-1/A$，只有 $(1,-3,-1)$ 可取。由第1题它约化，而且较大根满足 $z=3+1/z$，因此唯一状态的周期为 $(3)$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

$\beta'=(1-\sqrt5)/2=-1/\beta$，故 $-1/\beta'=\beta$。整数部为一，唯一约化前驱为 $\alpha=1+1/\beta=\beta$。其整数部为一，下一全商 $1/(\alpha-1)=\beta$，完全返回自身。这正是周期数字恒为一的情形。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

部分商 $1,2,3,\ldots$ 无界，因此不可能最终周期（任何最终周期序列都只能出现有限多个不同数字）。Lagrange 定理说明它不是实二次无理数。无穷正则连分数给无理数，因而还可排除一次代数数。但是本章定理只刻画次数二，不能独立排除所有次数三及以上的代数无理数；不能仅凭这里的结论断言该数超越，即使借其他更深结果可能进一步判定它。

</div>

## 第三十二章　Serret 尾等价与约化周期

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

$\sqrt2=[1;\overline{2}]$，这里第二个数字二大于等于二，改变符号的第一分支给 $-\sqrt2=[-2;1,1,2,2,\ldots]$。而 $\varphi=[1;\overline{1}]$ 的第二个数字为一，第二分支给 $-\varphi=[-2;2,1,1,\ldots]$。二者各只改变有限个开头数字，分别与原来的正无理数有共同无穷尾部。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

有
$$
 y=2-\frac1{x+1},
$$
故可依次将 $x$ 加一、取倒数、改变符号、加二，每一步都保持尾等价。从而整个复合将 $x$ 变为一个与它尾等价的无理数。相应矩阵 $\begin{bmatrix}2&1\\1&1\end{bmatrix}$ 行列式为一，与 Serret 定理直接给出的结论一致。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

共同全商为 $z=[\overline{4,1}]$。用有限前缀矩阵 $M(a)=\begin{bmatrix}a&1\\1&0\end{bmatrix}$，有
$$
 M_x=M(2)M(3)=\begin{bmatrix}7&2\\3&1\end{bmatrix},
 \qquad M_y=M(-1)M(5)=\begin{bmatrix}-4&-1\\5&1\end{bmatrix}.
$$
二者分别将 $z$ 送到 $x,y$。故
$$
 M_yM_x^{-1}
 =\begin{bmatrix}-4&-1\\5&1\end{bmatrix}
  \begin{bmatrix}1&-2\\-3&7\end{bmatrix}
 =\begin{bmatrix}-1&1\\2&-3\end{bmatrix}.
$$
此矩阵行列式为一，变换为 $y=(1-x)/(2x-3)$，即所求。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

四组 $(A,B,C)$ 分别取 $(1,-6,-1)$、$(2,-4,-3)$、$(3,-4,-2)$、$(3,-2,-3)$，由根式及 $6<\sqrt{40}<7$ 可判定其较大根的整数部依次为 $6,2,1,1$。若旧整数部为 $m$，去掉整数部并取倒数给新三元组
$$
 (-(Am^2+Bm+C),\,-(2Am+B),\,-A).
$$
代入第一组及 $m=6$ 得原第一组；代入第二组及 $m=2$ 得第三组；代入第三组及 $m=1$ 得第四组；代入第四组及 $m=1$ 得第二组。因此有一个周期字 $(6)$ 与一个周期字 $(2,1,1)$，它们不可能在删去有限前缀后相同。于是依据 Serret 判据，两圈代表不单模等价，尽管判别式都为四十。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

若最短周期字互为循环移位，删去合适数量的开头数字就可以使两个周期数字流完全同步，所以尾等价。反过来，尾等价给出一个共同的无穷数字流。这个数字流的最短周期长度和周期字由该流决定，两个纯周期原流只有起点相位可能不同，因此最短周期字互为循环移位。对于题中三个周期字，$(1,2)$ 与 $(2,1)$ 互为循环移位，故对应的两个数等价；$(1,1,2)$ 的最短周期为三，与前两个长度二的最短周期字不能互为循环移位，故第三个数不与它们等价。

</div>

## 第三十三章　不定二次型稳定子与广义 Pell 方程

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

$A=1,B=-3,C=-1,D=13$，代入 $(t,u)=(3,1)$ 得
$$
 M=\begin{bmatrix}3&1\\1&0\end{bmatrix},
 \qquad\det M=(9-13)/4=-1.
$$
较大根线上的特征值为 $(3+\sqrt{13})/2$。直接计算
$$
 F(3X+Y,X)=(3X+Y)^2-3(3X+Y)X-X^2
 =-X^2+3XY+Y^2=-F(X,Y).
$$
故它是负范数的稳定子。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

判别式为八、$B=0$，令 $t=2r$，得到
$$
 M(r,u)=\begin{bmatrix}r&2u\\u&r\end{bmatrix},\qquad
 r^2-2u^2=\pm1.
$$
取 $r=u=1$，相应矩阵 $\begin{bmatrix}1&2\\1&1\end{bmatrix}$ 行列式为负一，故使 $F$ 变号。平方为 $\begin{bmatrix}3&4\\2&3\end{bmatrix}$，行列式为一，且直接有 $(3X+4Y)^2-2(2X+3Y)^2=X^2-2Y^2$，故保持 $F$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

此时 $A=2,B=-4,C=-3,D=40$。矩阵和平方分别为
$$
 M=\begin{bmatrix}5&3\\2&1\end{bmatrix},\qquad
 M^2=\begin{bmatrix}31&18\\12&7\end{bmatrix}.
$$
原矩阵行列式为负一，因为 $36-40=-4$；平方的行列式为一。原矩阵固定 $F$ 的较大根线及共轭根线，平方也固定二者，因此按第33.3节保持 $F$。也可直接计算
$$
 2(31X+18Y)^2-4(31X+18Y)(12X+7Y)-3(12X+7Y)^2
 =2X^2-4XY-3Y^2.
$$

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

把方程模四化为 $t^2\equiv Du^2\bmod4$，而判别式满足 $D\equiv B^2\bmod4$，故 $t^2\equiv(Bu)^2\bmod4$。整数平方在模四下只可能为零或一，分别对应偶数与奇数，所以 $t$ 与 $Bu$ 同奇偶，正是矩阵整数性的要求。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

若 $u=0$，方程变成 $t^2=\pm4$，整数解只有 $t=\pm2$ 且取正号。矩阵公式便成为 $M=\pm I$。对第二个问题，以 $l_1=X-\alpha Y,l_2=X-\alpha'Y$ 作实线性坐标，二次型是 $A l_1 l_2$。若交换两条根线，则坐标变换在此基下为 $\begin{bmatrix}0&r\\s&0\end{bmatrix}$。保持二次型需要 $rs=1$，但矩阵行列式此时为 $-rs=-1$，与行列式一的假设矛盾。

</div>

## 第三十四章　离散单位对数与基本稳定子

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

判别式五，基本特征值是 $\varphi=(1+\sqrt5)/2$，参数 $(1,1)$ 给基本矩阵 $\begin{bmatrix}1&1\\1&0\end{bmatrix}$，它的行列式负一。保持原二次型则需要偶数幂，所以基本保持矩阵为其平方 $\begin{bmatrix}2&1\\1&1\end{bmatrix}$，对应的基本正特征值是 $\varphi^2=(3+\sqrt5)/2$。$\varphi$ 本身的范数为负一，所以它不是保持原二次型的特征值。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

取 $t=2,u=1$，有 $t^2-8u^2=-4$，得到合法特征值 $\lambda_*=1+\sqrt2>1$。若有 $1<\lambda<\lambda_*$，则由共轭的绝对值为 $1/\lambda$，
$$
 0<u\le(\lambda+1/\lambda)/\sqrt8
       <(\lambda_*+1/\lambda_*)/\sqrt8=1,
$$
而 $u$ 为整数，矛盾。故它是基本值，基本矩阵为 $\begin{bmatrix}1&2\\1&1\end{bmatrix}$。范数负一，保持者需要平方，基本保持矩阵为 $\begin{bmatrix}3&4\\2&3\end{bmatrix}$，正特征值为 $3+2\sqrt2$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

判别式十二，取 $(t,u)=(4,1)$，得到合法正特征值 $\lambda_*=2+\sqrt3$、范数正一。对任何 $1<\lambda\le\lambda_*$，有
$$
 0<u\le(\lambda+1/\lambda)/\sqrt{12}
 \le4/\sqrt{12}<2 .
$$
故 $u=1$，Pell 型方程只能有 $t^2=12+4=16$ 或 $t^2=12-4=8$。后一种不是整数平方，而前一种的正迹为四，所以唯一候选就是 $\lambda_*$。它是基本值且范数一，保持者无须平方，基本矩阵已为 $\begin{bmatrix}2&3\\1&2\end{bmatrix}$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

两圈可分别取本原形式 $(1,-6,-1)$ 与 $(2,-4,-3)$。同参数 $(6,1)$ 给
$$
 M_1=\begin{bmatrix}6&1\\1&0\end{bmatrix},\qquad
 M_2=\begin{bmatrix}5&3\\2&1\end{bmatrix}.
$$
二者在各自较大根线的特征值均为 $\lambda_*=(6+\sqrt{40})/2=3+\sqrt{10}$，且范数负一。若更小的合法 $\lambda>1$ 存在，则 $0<u\le(\lambda+1/\lambda)/\sqrt{40}<(\lambda_*+1/\lambda_*)/\sqrt{40}=1$，矛盾。所以它们均为基本稳定子。矩阵不同是因为所固定的根及二次型系数不同，判别式只是决定了所允许的特征值集合。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

递推在 $\epsilon=-1$ 时是连续前两项相加。带入 $t_0=2,t_1=1$、$u_0=0,u_1=1$，依次得到
$$
 (t_2,u_2)=(3,1),\quad
 (t_3,u_3)=(4,2),\quad
 (t_4,u_4)=(7,3).
$$
直接验证 $3^2-5\cdot1^2=4$、$4^2-5\cdot2^2=-4$、$7^2-5\cdot3^2=4$，正好是 $4(-1)^n$ 三个连续的符号。这也说明保持二次型的是偶数幂。

</div>

## 第三十五章　不定二次型表示的有限轨道

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

取 $U=3+2\sqrt2$，半开区间为 $1\le v<U$。由于 $u=1/v$，有
$$
 0\le Y=\frac{v-1/v}{2\sqrt2}<\frac{U-U^{-1}}{2\sqrt2}=2.
$$
整数 $Y$ 只能为零或一。$Y=0$ 时 $X=\pm1$，正 $v$ 条件只允许 $(1,0)$；$Y=1$ 时 $X^2=3$ 无解。所以唯一轨道代表为 $(1,0)$。全体整数解就是 $\pm M^k(1,0)^\mathsf T$，其中 $k\in\mathbb Z$、$M=\begin{bmatrix}3&4\\2&3\end{bmatrix}$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

仍取 $1\le v<U$，但 $u=-1/v$。所以 $Y=(v+1/v)/(2\sqrt2)$。函数 $v+1/v$ 在 $v\ge1$ 上递增，且 $U+U^{-1}=6$，得
$$
 \frac1{\sqrt2}\le Y<\frac3{\sqrt2}.
$$
故整数 $Y$ 只能为一或二。$Y=1$ 时 $X^2=1$，对应 $X=1$ 的 $v=1+\sqrt2$ 在区间内，而 $X=-1$ 的 $v=\sqrt2-1<1$。$Y=2$ 时 $X^2=7$ 无解。唯一代表为 $(1,1)$。基本保持矩阵 $M$ 满足 $F(Mz)=F(z)$，它保持所有表示值，包括负数，不需要另换负范数的返回矩阵。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

两根为 $\varphi,\alpha'=-1/\varphi$，根差 $\sqrt5$，$U=\varphi^2=(3+\sqrt5)/2$。对表示值一，有 $1\le v<U$、$u=1/v$。
$$
 0\le Y=\frac{v-1/v}{\sqrt5}
 <\frac{U-U^{-1}}{\sqrt5}=1.
$$
所以 $Y=0$，原方程令 $X=\pm1$，再由正 $v$ 只保留 $X=1$。唯一代表为 $(1,0)$，整个轨道使用基本保持矩阵 $\begin{bmatrix}2&1\\1&1\end{bmatrix}$ 的任意整数幂及整体变号生成。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

由 $X^2-2Y^2=8$ 模二得 $X$ 偶，代回模四得 $2Y^2\equiv0\bmod4$，所以 $Y$ 也偶。除以二后，两坐标满足 $x^2-2y^2=2$。反过来每个后一方程的整数解都可乘二恢复原方程，且与任意保持矩阵作用可交换，故两者轨道双射。

对表示值二，半开区间为 $\sqrt2\le v<U\sqrt2$，由 $u=2/v$ 得 $0\le y<2\sqrt2<3$，故 $y=0,1,2$。考察 $x^2=2+2y^2$，只有 $y=1$ 时取完全平方四，正 $v$ 及区间给 $x=2$。代表为 $(2,1)$，是原始表示，所以表示值二的所有解均原始且只有一个轨道。表示值八代表为 $(4,2)$，所有解坐标公因数为二，轨道也只有一个，但没有原始表示。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

任意行列式一保持矩阵为 $\pm M^k$，其对根线坐标 $v$ 的作用是乘以 $\pm U^k$。一个非零表示值的解有 $v\ne0$。若保持该向量，则必须 $\pm U^k=1$。由于 $U>1$，只能取正号与 $k=0$，对应 $I$。如果两个不同的符号及指数作用给出同一个向量，作它们矩阵的商便得到一个固定该向量的非单位矩阵，与刚才结论矛盾。因此轨道参数表示无重复。

</div>

## 第三十六章　不定表示的对数计数

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

上一章第1题已得到唯一代表 $(1,0)$ 与基本保持矩阵 $M=\begin{bmatrix}3&4\\2&3\end{bmatrix}$。从非负指数算出前几个正坐标向量
$$
 (1,0),\quad(3,2),\quad(17,12),\quad(99,70),\quad(577,408).
$$
保持矩阵的所有元素为正，非负指数的坐标严格增长；且此方程有 $|X|>|Y|$，高度就是 $|X|$。负指数保留正的 $X$，将 $Y$ 变号，这由直接计算 $M^{-1}=\begin{bmatrix}3&-4\\-2&3\end{bmatrix}$ 并归纳可见。故 $v>0$ 的可行指数为 $-3$ 至三，总共七个，整体变号再给七个，全部解数十四。第一象限内只有正指数一、二、三，共三个。两计数的主项分别为 $4\log R/\log(3+2\sqrt2)$ 和 $\log R/\log(3+2\sqrt2)$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

表示值七的轨道代表为 $(3,1)$ 与 $(5,3)$，二者均原始，故 $r_F(7)=r_F^{\mathrm{prim}}(7)=2$。令 $U=3+2\sqrt2$，全部表示及原始表示的方框计数均为 $8\log R/\log U+O(1)$。又因为 $\sqrt2>0>-\sqrt2$，每个轨道仅保留一个第一象限的无穷方向，故第一象限表示数为 $2\log R/\log U+O(1)$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

设 $\alpha=\varphi,\alpha'=-1/\varphi$，$U=\varphi^2$。半开区间为 $1\le v<U$，且 $u=-1/v$，所以
$$
 0<2/\sqrt5\le Y=(v+1/v)/\sqrt5
 <(U+U^{-1})/\sqrt5=3/\sqrt5<2.
$$
只能 $Y=1$，代回方程得 $X^2-X-1=-1$，所以 $X=0,1$。$X=0$ 给 $v=1/\varphi<1$，$X=1$ 给 $v=\varphi$ 在区间内。故唯一代表为 $(1,1)$。两根异号，所以第一象限计数主系数为 $1/\log U$，全部方框为 $4/\log U$。即便 $N<0$ 使 $u$ 为负，当 $k\to+\infty$ 时仍有正的 $v$ 主宰两个整数坐标，因而该无穷方向最终位于第一象限。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

整数平方模八只能为零、一、四，而二倍平方模八只能为零或二。两者相减的候选剩余类是 $0,1,4,6,7,2$，其中没有三。所以原方程无整数解。此时 $r_F(3)=0$，对数项的系数也是零，实际计数对所有高度都为零。计数定理的有界误差式没有蕴含存在整数解的意思。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

平方因子整除八的正根只有 $d=1,2$。因此
$$
 r_F^{\mathrm{prim}}(8)=r_F(8)-r_F(2)=1-1=0.
$$
故没有任何原始表示，而全部表示仍然来自一个无限轨道。原始计数恒为零；全部方框计数却为 $4\log R/\log(3+2\sqrt2)+O(1)$。两者差异在轨道代表的坐标公因数，并不在基本保持矩阵的增长率。

</div>

## 第三十七章　有限域 Gauss 和及二次配方

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

在 $\mathbb F_3$ 中，非零平方只有一，故 $\tau=\zeta-\zeta^2=i\sqrt3$；也可由平方公式 $\tau^2=-3$ 及虚部为正得此结果。在 $\mathbb F_5$ 中，非零平方为一、四，所以
$$
 \tau=\zeta+\zeta^4-\zeta^2-\zeta^3
 =2\cos(2\pi/5)-2\cos(4\pi/5).
$$
前一个余弦严格大于后一个，故该表达式为正实数。此时负一为平方，平方公式给 $\tau^2=5$，取正值得 $\tau=\sqrt5$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

二在模五乘法群中的幂依次为一、二、四、三，故 $-1=4=2^2$，$\chi(-1)=i^2=-1$。这个特征标不平凡，所以 $|\tau(\chi)|=\sqrt5$，乘积公式给 $\tau(\chi)\tau(\bar\chi)=-5$。变量代换 $y=2x$ 使新和乘以 $\bar\chi(2)=-i$，因此新和正好为 $-i\,\tau(\chi)$。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

在模七下，$4a=8=1$、$b^2=9=2$，故 $c-b^2/(4a)=1-2=-1=6$。非零平方是 $\{1,2,4\}$，所以 $\chi_2(2)=1$。代入配方公式得 $\psi(6)\tau$，系数为 $\zeta^6$。由于 $\zeta^6$ 的模为一，而二次 Gauss 和的模为 $\sqrt7$，所得和的模也是 $\sqrt7$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

当 $a\ne0$，由配方公式和非零二次特征标，和一定有模 $\sqrt p$；当 $a=0,b\ne0$，加法正交性给和为零；当 $a=b=0$，和为 $p\psi(c)$，模为 $p$。例如在模三下 $a=0,b=1$ 的和为 $\psi(c)(1+\zeta+\zeta^2)=0$，若 $a=b=0$，则三项均等于 $\psi(c)$，和就为 $3\psi(c)$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

按本章统一约定，$\chi_0(0)=0$、非零元素上恒为一。因此
$$
 \tau(\chi_0)=\sum_{x\ne0}\psi(x)=-1,
$$
模为一，不是 $\sqrt p$。模平方证明的最后一步使用 $\sum_t\chi(t)=0$，而平凡特征标的这个和为 $p-1$。若直接代回证明中展开式，得到 $p-1-(p-2)=1$，与直接计算一致。

</div>

## 第三十八章　有限域二次型点数

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

在模三下，负一不是平方，$\chi(-1)=-1$，所以 $N_0=3+(3-1)(-1)=1$，$N_1=N_2=3-(-1)=4$。平方只有零与一，故零值确实只能由原点产生。在模五下，$-1=2^2$、$\chi(-1)=1$，于是 $N_0=5+4=9$，其他四个目标各有四点。零值对应两条直线 $x=2y$ 与 $x=-2y$，每条五点、交于原点，合计九点。两种域中分别有总数九与二十五，均符合全空间大小。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

这里 $n=3,m=1,\delta=1$，因此 $N_0=5^2=25$。非零目标的公式为 $N_t=25+5\chi(-t)$。模五的负一为平方，故 $\chi(-t)=\chi(t)$；一与四为平方，分别有三十点，二与三不是平方，分别有二十点。总和 $25+2\cdot30+2\cdot20=125=5^3$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

最后两个变量不出现，秩为二。非退化部分的系数乘积为负一，偶数维符号 $\epsilon=\chi((-1)\cdot(-1))=1$。故二维部分零目标有 $7+6=13$ 点，非零目标有 $7-1=6$ 点。两个自由变量给因子 $7^2=49$，所以原四维型的零目标有 $637$ 点，各非零目标有 $294$ 点。总和 $637+6\cdot294=2401=7^4$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

令 $u=x+y,v=x-y$，可逆性来自行列式负二不为零。此时 $xy=(u^2-v^2)/4$，系数乘积为 $-1/16$，故二维符号 $\epsilon=\chi(1/16)=1$。于是零目标有 $2p-1$ 点，非零目标 $p-1$ 点。直接核对：若 $xy=0$，是两条坐标轴的并集，含 $2p-1$ 点；若 $xy=t\ne0$，任选非零 $x$ 后 $y=t/x$ 唯一，共 $p-1$ 点。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

此时 $n=4,m=2,\delta=1$，所以 $\epsilon=\chi((-1)^2\delta)=1$。偶数维公式给
$$
 N_0=7^3+(7-1)7=385,\qquad N_t=7^3-7=336\quad(t\ne0).
$$
六个非零目标加上零目标总和为 $385+6\cdot336=2401=7^4$。这也是对系数符号的核对：每个目标的修正项加总必须为零。

</div>

## 第三十九章　Jacobi 和与乘法特征标卷积

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

因二次特征标等于自己的共轭，$J(\chi,\chi)=-\chi(-1)$。模五的负一为平方，所以值为负一；模七的负一不是平方，所以值为正一。直接计算时，模五对 $x=2,3,4$ 的贡献分别为 $-1,1,-1$，和为负一。模七对 $x=2,3,4,5,6$ 的贡献分别为 $-1,1,1,1,-1$，和为一。零与一处的贡献均为零。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

模七的三的幂依次为 $1,3,2,6,4,5$，所以相应的特征标值依次为 $1,\omega,\omega^2,1,\omega,\omega^2$。在 $x=2,3,4,5,6$ 的顺序下，$\chi(x)\chi(1-x)$ 分别为 $\omega^2,1,\omega^2,1,\omega^2$。于是
$$
 J(\chi,\chi)=2+3\omega^2.
$$
将每个特征标值平方等同于取共轭，因为它们均为三次单位根，故 $J(\chi^2,\chi^2)=2+3\omega$。两者互为共轭，乘积为 $7$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

两个平凡特征标给 $p-2=9$；恰有一个平凡时给负一。最后模十一的非零平方集合为 $\{1,3,4,5,9\}$，$-1=10$ 不为平方，故 $\chi(-1)=-1$，$J(\chi,\bar\chi)=1$。三个例外值分别为九、负一、一，不能将它们统一写成平方根大小。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

若 $a\ne0$，令 $x=au$，则 $\chi(x)\bar\chi(x-a)=\chi(a)\bar\chi(a)\chi(u)\bar\chi(u-1)=\bar\chi(-1)\chi(u)\bar\chi(1-u)$。因此求和等于
$$
 \bar\chi(-1)J(\chi,\bar\chi)
 =-\bar\chi(-1)\chi(-1)=-1 .
$$
若 $a=0$，每个非零 $x$ 的贡献都为一，零处为零，故总和为 $p-1$。两种情况恰是相消与完全对齐的区别。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

积特征标平凡，且 $\chi(-1)=\chi(3^3)=1$。当 $t=0$，卷积公式给 $C_{\chi,\bar\chi}(0)=p-1=6$；当 $t\ne0$，乘法群上的积特征标值为一，Jacobi 和为负一，所以各非零目标的值均为负一。将所有目标相加为 $6+6(-1)=0$，也正等于 $(\sum_x\chi(x))(\sum_y\bar\chi(y))=0$。

</div>

## 第四十章　Fermat 曲线点数与无穷远抵消

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

当 $m=2$，阶整除二的乘法特征标只有平凡者与二次特征标；唯一一对两个都非平凡的参数，其积却平凡，所以射影计数中的修正和为空，$\#C_t(\mathbb F_p)=p+1$。仿射公式给 $A_t=p-\chi_2(-1)$，无穷远点数为 $1+\chi_2(-1)$。当负一为平方时无穷远有两点、仿射有 $p-1$ 点；当负一不是平方时无穷远无点、仿射已有 $p+1$ 点。两者相加相同。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

模七的立方值只可能为零、一、负一，原像数分别为一、三、三。目标一的非零贡献来自有序值对 $(0,1),(1,0)$，每对有三种原像，所以仿射点数为六。目标二的唯一值对为 $(1,1)$，仿射有九点。无穷远要解 $X^3=-1$，有三个根，故射影点数分别为九与十二。以 $p+1=8$ 为主项，偏差分别为一与四，均不超过 $2\sqrt7$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

模五的非零元素的四次幂全为一。目标二只可能由两个非零变量产生，共 $4^2=16$ 个仿射点。无穷远方程 $X^4=-1=4$ 无解，故射影点数也为十六。主项为六，偏差为十；偏差界为 $(4-1)(4-2)\sqrt5=6\sqrt5$，其平方为 $180>100$，确实大于十。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

写负一为生成元的 $(p-1)/2$ 次幂，所以只有当 $m$ 整除 $(p-1)/2$ 时它才有 $m$ 个 $m$ 次根；不整除时无根。零目标中 $y=0$ 只给原点；$y\ne0$ 后比值 $x/y$ 有 $R_m(-1)$ 个选择。因此零目标仿射点数分别为 $1+m(p-1)$ 和一。模五取 $m=4$ 时四不整除二，因此零目标只有 $(0,0)$。此时齐次方程不含 $Z$，在 $[0:0:1]$ 处所有偏导为零，已不是前文的光滑情形，不能照搬非零目标的射影点数结论。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

非平凡参数为 $\chi,\chi^2$；积非平凡的两对正好是 $(\chi,\chi),(\chi^2,\chi^2)$。因此射影点数为
$$
 8+\chi^2(t)(2+3\omega^2)+\chi(t)(2+3\omega).
$$
当 $t=1$，附加项等于 $4+3(\omega+\omega^2)=1$，故点数为九。当 $t=2=3^2$，有 $\chi(t)=\omega^2,\chi^2(t)=\omega$，附加项等于 $\omega(2+3\omega^2)+\omega^2(2+3\omega)=6+2(\omega+\omega^2)=4$，故点数为十二。与直接枚举完全相同。

</div>

## 第四十一章　Hasse–Davenport 提升与多项式 Euler 积

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

底域元素都满足 $a^p=a$，所以 $\operatorname{Tr}_n(a)=na$、$\operatorname{N}_n(a)=a^n$。若 $p\mid n$，迹在底域元素上确实全部取零，但扩域中还有其他元素。迹多项式 $X+X^p+\dots+X^{p^{n-1}}$ 非零，次数 $p^{n-1}<p^n$，所以不可能在整个扩域的 $p^n$ 个元素上消失。它是取值于 $\mathbb F_p$ 的非零线性映射，因而满射。即使底域限制为零，迹提升的加法特征标仍非平凡。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

$(X-a)(X-b)=X^2-(a+b)X+ab$，所以 $w((X-a)(X-b))=\chi(ab)\psi(a+b)=\chi(a)\psi(a)\chi(b)\psi(b)$，等于两个一次权重之积。所有首一二次多项式 $X^2+c_1X+c_0$（$c_0\ne0$）的权重总和则为
$$
 \sum_{c_0\ne0,c_1}\chi(c_0)\psi(-c_1)
 =\left(\sum_{c_0\ne0}\chi(c_0)\right)\left(\sum_{c_1}\psi(-c_1)\right)=0.
$$
后一个加法和为零。因而 $E(T)=1+G_1T+0T^2+\cdots$，形式对数的二次项为 $-G_1^2T^2/2$，与 $G_2T^2/2$ 比较得到 $G_2=-G_1^2$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

在底域，二次 Gauss 和满足 $G_1^2=\chi(-1)p$。提升到二次扩域时，由提升公式 $G_2=-G_1^2=-\chi(-1)p$。对模三，负一不是平方，$\chi(-1)=-1$，因此提升 Gauss 和为三。这比仅知道其模为三更精确，因为符号已经固定。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

平凡乘法特征标在非零元素上均为一。因加法特征标 $\psi_n$ 非平凡，全部扩域元素的和为零；去掉零元素贡献的一，得到 $G_n=-1$，特别是 $G_1=-1$。提升公式的右边为 $(-1)^{n-1}(-1)^n=-1$，与直接计算相同。这也验证了提升公式不要求底域乘法特征标非平凡。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

从形式对数的系数式可得
$$
 \begin{aligned}
 G_2&=\sum_{\deg P=1,\ P\ne X}w(P)^2
       +2\sum_{\deg P=2}w(P),\\
 G_3&=\sum_{\deg P=1,\ P\ne X}w(P)^3
       +3\sum_{\deg P=3}w(P).
 \end{aligned}
$$
所有 $P$ 均取首一不可约。次数因子二或三来自相应不可约多项式在该扩域内有两个或三个不同共轭根；每个根的范数和迹权重相同，但 Gauss 和按元素逐个求和，所以这些贡献必须分别计入。次数一的权重在扩域中则分别平方与立方，体现了共轭轨道的重复。

</div>

## 第四十二章　Fermat 曲线扩域计数及 zeta 分子

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

$m=2$ 时指标集的大小 $(m-1)(m-2)=0$，所以 $P(T)=1$，并有
$$
 Z_{C_t}(T)=1/((1-T)(1-pT)),\qquad N_n=p^n+1.
$$
底域负一是否为平方只影响仿射点数及无穷远点数各自的数值；所有积平凡的 Jacobi 项均在射影公式中被无穷远部分抵消，因而不影响射影点数或 zeta 分子。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

这里两个倒根记为 $\alpha,\beta$，其和 $s=p+1-N_1=8-9=-1$，乘积为七。因此 $P(T)=1+T+7T^2$。令 $S_n=\alpha^n+\beta^n$，则 $S_0=2,S_1=-1$，由共同二次方程得 $S_n=-S_{n-1}-7S_{n-2}$。所以 $S_2=1-14=-13$，$S_3=13+7=20$。于是
$$
 N_2=49+1-(-13)=63,\qquad N_3=343+1-20=324.
$$

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

底域点数为十二，倒根和为 $8-12=-4$，倒根积仍为七，所以 $P(T)=1+4T+7T^2$。此时 $S_0=2,S_1=-4$、$S_n=-4S_{n-1}-7S_{n-2}$。得到 $S_2=16-14=2$、$S_3=-8+28=20$。相应点数为 $N_2=50-2=48,N_3=344-20=324$。两曲线的底域及二次扩域点数不同，但三次扩域的点数恰好相同。也可用域中换元核对：扩域乘法群为三百四十二阶循环群，底域非零元素所在的六阶子群由生成元的五十七次幂生成；五十七可被三整除，所以底域元素二是扩域中的立方。将 $X,Y$ 同乘它的一个立方根便在这两条曲线之间给出双射。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

令 $F(n)=N_n,G(n)=nb_n$，则已知公式为 $F(n)=\sum_{d\mid n}G(d)$。Möbius 反演给
$$
 b_n=\frac1n\sum_{d\mid n}\mu(n/d)N_d.
$$
对第2题，长度一的轨道个数为 $b_1=9$，长度二为 $b_2=(63-9)/2=27$，长度三为 $b_3=(324-9)/3=105$。各数均非负且为整数，正符合它们的轨道计数解释。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

$m=4$ 时指标集有 $(4-1)(4-2)=6$ 个元素，每个倒根不为零，故分子次数为六。指标成三对无固定点的共轭对，每对倒根的乘积为 $p$，相应二次因子的最高次系数为 $p$；三个二次因子相乘，最高次系数为 $p^3$。所有倒根的模等于 $\sqrt p$，因此六个第 $n$ 次幂的和之模至多 $6p^{n/2}$。扩域点数等于 $p^n+1$ 减去这些幂和，故偏差界即为所述结果。

</div>

## 第四十三章　对角射影超曲面计数与特征标元组

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

模七的立方值及原像数为零一个、一三个、负一三个，所以
$$
 \sum_x\psi(x^3)=1+3(\zeta+\zeta^{-1}).
$$
另一方面若 $\chi$ 为非平凡三次特征标，$\chi(x)+\chi^2(x)$ 在非零立方值上为二、在其他非零值上为负一。故
$$
 \tau(\chi)+\tau(\chi^2)
 =2(\zeta+\zeta^{-1})-\sum_{x\ne0,1,-1}\zeta^x
 =1+3(\zeta+\zeta^{-1}).
$$
最后一步用所有非零单位根之和为负一。这就是次幂指数和中平凡部分抵消后的表达式。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

由 $B_1=0$ 得 $B_2=m-1$。继续代入，
$$
 B_3=(m-1)^2-(m-1)=(m-1)(m-2),
$$
$$
 B_4=(m-1)^3-(m-1)(m-2)
     =(m-1)(m^2-3m+3).
$$
三元组总积平凡，给定前两个非平凡特征标以后，第三个只能是它们积的逆。第三个还必须非平凡，这正等价于原来的两元参数的积非平凡；因此 $B_3$ 对应前文 Fermat 曲线修正和中的项数。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

$r=4,m=2$ 时只有四个参数都为二次特征标的唯一元组，Gauss 因子为 $\tau^4/p=p$。系数因子为 $\chi_2(a_1a_2a_3a_4)$。若全为一，修正为 $p$，所以射影点数 $1+p+p^2+p=(p+1)^2$。若最后为非平方 $d$，系数因子为负一，修正为 $-p$，故点数 $1+p+p^2-p=p^2+1$。不同的判别信息恰被这个元组的一个符号记录下来。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

可用 $\chi,\chi^2$ 两个非平凡参数。若四个位置中有 $k$ 个为 $\chi$，其余为 $\chi^2$，积的指数是 $k+2(4-k)=8-k$。它模三为零恰当且仅当 $k\equiv2\bmod3$，在零至四范围只能为二。因此共有 $\binom42=6$ 个合法元组，符合公式 $(2^4+2)/3=6$。每份修正项的模为 $p^{(4-2)/2}=p$，所以相对于 $1+p+p^2$ 的偏差至多 $6p$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

三个参数都是非平凡者，但其总积 $\chi^3$ 平凡。因此应使用 $J(\chi,\chi,\chi)=-\tau(\chi)^3/7$。由 $|\tau(\chi)|=\sqrt7$，它的模为 $7^{3/2}/7=\sqrt7$。乘积非平凡的情形才允许将 Gauss 乘积除以积特征标的 Gauss 和；这里积特征标平凡，和为零的变量组有额外非零贡献。若忽略这一组，就会得到错误的分母与错误的模。

</div>

## 第四十四章　扩域 zeta 与维数奇偶因子

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

当四系数全为一时 $\alpha=7$，故
$$
 Z(T)=\frac1{(1-T)(1-7T)^2(1-49T)}.
$$
底域点数为 $(7+1)^2=64$，二次扩域点数为 $(49+1)^2=2500$。最后一个系数换成非平方时，唯一参数为 $-7$，于是
$$
 Z(T)=\frac1{(1-T)(1-7T)(1-49T)(1+7T)}.
$$
底域点数为 $1+7+49-7=50$，二次扩域点数为 $1+49+2401+49=2500$。两种模型的奇次扩域点数不同，偶次扩域则相同。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

取前两个特征标为 $\chi,\eta$，令 $\theta=\chi\eta$，第三个由总积平凡唯一决定为 $\bar\theta$，且 $\theta$ 非平凡。系数 $(1,1,-t)$ 使第三个共轭特征标值为 $\theta(-t)$。故
$$
 \begin{aligned}
 \beta
 &=\theta(-t)\tau(\chi)\tau(\eta)\tau(\bar\theta)/p\\
 &=\theta(-t)J(\chi,\eta)\tau(\theta)\tau(\bar\theta)/p\\
 &=\theta(-t)J(\chi,\eta)\theta(-1)
   =\theta(t)J(\chi,\eta).
 \end{aligned}
$$
这里使用了 Gauss 乘积定理及 $\theta(-1)^2=1$。因 $r=3$ 为奇数，新参数 $\alpha=-\beta=-\chi\eta(t)J(\chi,\eta)$，完全一致。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

按上章第4题，每个合法元组恰含两个 $\chi$ 和两个 $\bar\chi=\chi^2$。四系数皆为一，故
$$
 \beta=(\tau(\chi)\tau(\bar\chi))^2/p
       =(\chi(-1)p)^2/p=p.
$$
因 $r$ 为偶数，$\alpha=\beta=p$。六个元组全部如此，所以
$$
 N_n=1+7p^n+p^{2n},\qquad
 Z(T)=\frac1{(1-T)(1-pT)^7(1-p^2T)}.
$$
其中 $N_n$ 的系数七由几何主项自身的一份 $p^n$ 与六个修正项相加所得；zeta 中的指数七也来自相同的合并。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

$m=2$ 时唯一非平凡特征标为 $\chi_2$。若有合法五元组，只能五个全部取 $\chi_2$，其总积为 $\chi_2^5=\chi_2$ 非平凡，所以指标集为空、$P=1$。公式给 $N_n=1+p^n+p^{2n}+p^{3n}$，且
$$
 Z(T)=\frac1{(1-T)(1-pT)(1-p^2T)(1-p^3T)}.
$$
虽然 $r$ 为奇数，因分子本身为空乘积，这里并没有额外修正因子。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

合法元组个数为 $(3^4+3)/4=21$，各参数非零，因此 $P$ 次数为二十一。由于 $m,r$ 都为偶数，唯一固定元组为四个二次特征标；四系数都为一时 $\alpha_{\mathrm{fix}}=\chi_2((-1)^2)p=p$。其余二十个指标形成十对，且每对两个参数之积为 $p^2$。固定因子 $1-pT$ 最高次系数为 $-p$，十个共轭二次因子的最高次系数均为 $p^2$。相乘得整个分式修正多项式的最高次系数为 $-p^{21}$，无需确定其他根的相位。

</div>

## 第四十五章题解

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

$\mathbb F_7^\times$ 为六阶循环群。幂次 $m=0$ 时求和为 $7\cdot1=0$；$m=1,5$ 不是六的正倍数，因此求和均为零；$m=6,12$ 是六的正倍数，因此求和均为 $-1=6$（在域中）。零次幂作为常数多项式，包括 $x=0$ 时也取一，故此时七个加数均为一，而非仅六个非零域元素贡献，答案为零。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

一条齐次二次方程的次数为二，小于变量数三。零向量必为解，由 Chevalley–Warning 得解数被五整除，故至少有五个解，必存在非零解。若另加一条齐次线性方程，总次数变为三，与变量数相等，不再满足严格次数条件，也确实未必存在非零共同解。例如
$$
 x^2-2y^2=0,\qquad z=0
$$
在 $\mathbb F_5^3$ 中只有零解：若 $y\ne0$ 则 $(x/y)^2=2$，但模五非零平方只有一、四，因此不可能。故 $y=0,x=0$，再由线性方程得 $z=0$。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

指示多项式为
$$
 I(x)=\prod_{i=1}^n(1-x_i^{q-1}).
$$
它只在零向量取值一，而其他所有向量至少一个坐标非零，相应因子为零。所以全格求和在域中为一，对应整数解数也是一。方程次数和为 $n$，不是严格小于 $n$；相应指示多项式的最高项次数为 $n(q-1)$，达到幂和引理的临界值。确实该最高项在全格求和为
$(-1)^n(-1)^n=1$，其他项因某个变量指数零而消失。因此这不违反 Chevalley–Warning 定理，而是说明不能普遍把严格不等号更换为非严格不等号。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

$G\simeq\mathbb F_5^3$，故 Davenport 常数为 $3(5-1)+1=13$。给出长度十二的反例：取四个 $e_1=(1,0,0)$、四个 $e_2=(0,1,0)$、四个 $e_3=(0,0,1)$。若选择某个子列，三个坐标的取值是所选三种基向量各自的次数模五；每种次数都在零到四之间，故同时为零只能是三个次数均零，即空子列。因此该序列没有非空零和子列。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

写 $a_i=(a_{1i},a_{2i},a_{3i})$，构造
$$
 \sum_{i=1}^7a_{1i}x_i^2=0,\qquad
 \sum_{i=1}^7a_{2i}x_i^2=0,\qquad
 \sum_{i=1}^7a_{3i}x_i^2=0.
$$
总次数至多六，小于变量数七，因此存在非零共同解。对 $\mathbb F_3$ 中每个非零 $x_i$，平方均为一；对零坐标平方为零。选择 $J=\{i:x_i\ne0\}$，它非空，且三条方程直接说明 $\sum_{i\in J}a_i=0$。若使用 $x_i$ 本身作选取系数，可能出现系数二（即负一），这只给一个任意标量线性关系，并不等价于每个指标至多选一次的通常子列和。

</div>

## 第四十六章题解

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

在 $\mathbb F_3$ 全格上每个坐标满足 $x^3=x,\ y^3=y$。故 $x^5=x^3=x$，$y^4=y^2$。题中多项式函数的逐变量约化代表为
$$
 R(x,y)=xy^2+x+2y.
$$
每变量次数都不超过二。它的 $xy^2$ 项系数为一，故多项式本身非零；由约化代表的唯一性，函数也不可能全格恒零。也可直接代入 $(1,0)$ 得值一作为非零见证。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

$q=5,n=4,d=7=1\cdot4+3$，所以 $h=1,r=3$。支撑下界为
$$
 (q-r)q^{n-h-1}=(5-3)5^2=50.
$$
取
$$
 F(x_1,x_2,x_3,x_4)
 =(1-x_1^4)x_2(x_2-1)(x_2-2).
$$
其总次数为七，非零条件为 $x_1=0$ 且 $x_2\in\{3,4\}$，其余两个坐标任意。因此非零值恰有 $1\cdot2\cdot5^2=50$ 个，达到下界。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

按题中指定的最高项系数递归，得到一个非零系数的单项式为 $xy^3z^2$。对于最高项系数中的一元 $x$ 多项式，在七个点中至少有 $7-1=6$ 个非零值。对每个这种前缀点，关于 $y$ 的次数恰三，至少有 $7-3=4$ 个值使 $z$ 的最高项系数非零。再对每个这种二坐标前缀，关于 $z$ 的次数恰二，至少有 $7-2=5$ 个非零值。因此乘积下界为 $6\cdot4\cdot5=120$。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

这里 $q=4,n=6,D=2+2=4<6$。由于共同零点集非空，Warning 第二定理给
$$
 N\ge4^{6-4}=16.
$$
同时 $\mathbb F_4$ 的特征为二，第一定理的幂和消去论证给整数 $N$ 可被二整除。下界与这一整除信息是不同的约束；两者都来自同一指示函数，只是一个利用支撑数估计，另一个利用全格求和的特征消去。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

码长为 $3^5=243$。因为 $q-1=2$，总次数限制 $d=4$ 写为 $h(q-1)+r=2\cdot2+0$。最小非零支撑下界等于 $3^{5-2}=27$，线性码的最小距离即为最小非零重量。确切可达的多项式为
$$
 F=(1-x_1^2)(1-x_2^2).
$$
其总次数四，在 $\mathbb F_3$ 上非零当且仅当 $x_1=x_2=0$，其余三个坐标任意，因此取值向量的非零位置恰有二十七个。这给出最小 Hamming 距离二十七。

</div>

## 第四十七章题解

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

三项的和模三为零，只有三项同一余数或分别为 $0,1,2$ 两种情况：若两项相同、第三项不同，则和不可能为零。题中每类余数的出现次数都小于三，故同余数的情况不可行。各选一个时，有 $2\cdot2\cdot1=4$ 种指标集合，因为两个零与两个一各自均处于不同位置。所以 $(3\mid X)=4\equiv1\pmod3$，与定理计数相符。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

当 $N=3p-1$ 时，能被 $p$ 整除的选取长度仅有 $0,p,2p$，其中空集计一。两条方程次数和至多 $2(p-1)<N$，由 Chevalley–Warning 及选取位置的非零坐标数计数得到
$$
 1-(p\mid X)+(2p\mid X)\equiv0\pmod p .
$$
若两个非空长度的计数都为零，左边为一而非零，因此至少一种存在。仅仅这一个同余并不能排除 $(p\mid X)=0$：若其为零，关系只要求 $(2p\mid X)\equiv-1\pmod p$。这不意味着这样的序列真的存在；事实上将素数情形的定理用于任取的 $2p-1$ 个位置即可保证长度 $p$ 的零和。这里讨论的是单条同余自身的逻辑强度。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

设原序列取整数代表。因为模三的定长零和阈值为五，可反复从剩余位置选择三项，其和被三整除。所需块数为 $2n-1=7$；开始选最后一个块前，剩余位置数 $23-6\cdot3=5$，所以七次选择均可完成。各块和除三得到七个整数。应用模四的定长零和阈值 $2\cdot4-1=7$，从这七个商中选择四个，其和被四整除。对应四块的并具有 $4\cdot3=12$ 个位置，原整数之和被 $3\cdot4=12$ 整除。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

取七个零与七个一。任取八个位置，零与一都必须被选到（任何一类都不足八个）。一的数目因此介于一到七，原选取和恰等于这个数，不能被八整除。于是存在长度十四的反例，而定理保证十五个位置总能选出八项零和，故十五是精确阈值。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

任给七个模四元素的整数代表，先把它们取模二。在至少三个位置时，两个位置必同奇偶性，从而构成一个二项零和。取出这样的两个位置后，再从剩余位置取，直到有三个互不相交的二项块；每次开始时至少还有三个位置，因为第三次之前恰剩 $7-4=3$。每块原整数和均为偶数，记三个整数商为 $b_1,b_2,b_3$。三个商中必有两个同奇偶性，设为 $b_i,b_j$，则其和被二整除。取回所对应的两块，四个原位置的和为 $2(b_i+b_j)$，被四整除。虽然两个提升因子均为二且并不互素，结论仍然成立；证明只用整数倍数性质，不涉及中国剩余定理。

</div>

## 第四十八章题解

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

此时 $14=3p-1$，三条方程的次数和至多十二，严格小于十四。计数同余 (48.2) 为
$$
 1-(5\mid J)+(10\mid J)\equiv0\pmod5.
$$
代入假设 $(5\mid J)=0$，得到 $(10\mid J)\equiv-1\equiv4\pmod5$。计数是非负整数，所以至少为四，尤其不为零；故必然存在长度十的零和子列。这个推论是素数证明中在反设下使用的条件推论。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

利用 $(1+x)^{5a+b}\equiv (1+x^5)^a(1+x)^b\pmod5$，其中 $0\le b<5$，取相应指数的系数：
$$
\begin{aligned}
 \binom{17}{12}&\equiv\binom32\binom22=3,\\
 \binom{13}{8}&\equiv\binom21\binom33=2,\\
 \binom{12}{7}&\equiv\binom21\binom22=2,\\
 \binom83&\equiv\binom10\binom33=1,\\
 \binom72&\equiv\binom10\binom22=1 .
\end{aligned}
$$
因此，分别从长度为 $0,4,5,9,10$ 的固定指标集合扩展到长度十二的指标集合时，其重数恰同余于 $3,2,2,1,1$，正是对式 (48.4) 按所有长度十二的子序列求和所需的系数。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

固定零和指标集 $K$，其大小为 $3p-1$。选择 $J\subset K$，满足 $|J|=2p$ 且 $J$ 零和。由于要求 $I,J$ 不交且并集为 $K$，$I$ 只能是 $K\setminus J$，其大小 $|K|-|J|=p-1$。它的和为
$$
 \sum_{i\in I}x_i=\sum_{i\in K}x_i-\sum_{i\in J}x_i=0-0=0.
$$
最后一步正是使用 $K$ 总和为零之处；若无此条件，补集不一定零和。反之，每一对满足题设的 $I,J$ 的并也是零和，且固定该并与 $J$ 后不会重复计数。因此按这种次序确是对同一有序对集合进行计数。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

模六二维情形的精确阈值为 $4\cdot6-3=21$。长度二十的反例是四种角点向量 $(0,0),(1,0),(0,1),(1,1)$ 各五份：若六个已选向量的两坐标和均为六的倍数，则每个坐标的六个零一数必全为零或全为一，故六个向量必全相同；而每类仅五份，不可能。

证明保证长度二十一时，取 $m=2,n=3$，需先选 $4n-3=9$ 个二元块，每块两坐标和为偶数。选最后一个块之前剩 $21-8\cdot2=5=4m-3$ 个位置，仍能使用模二的结论。把每块的两坐标和均除二，得到九个模三向量，再用模三定理选择三个块，其商向量的和模三为零。三个块的并含恰六个原始位置，其两坐标和都被六整除。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

反设九个二维模三向量中不存在长度三的零和。辅助引理排除长度九的零和，因此 (48.5) 给 $(6\mid X)\equiv-1\equiv2\pmod3$。令
$$
 A=(2\mid X),\quad B=(5\mid X),\quad C=(8\mid X).
$$
由 (48.6)–(48.8) 分别有
$$
 2-2A+B\equiv0,\qquad -A+B-C\equiv0,\qquad A\equiv C
 \pmod3.
$$
后两式给 $B\equiv2A$，代入第一式即 $2\equiv0\pmod3$，矛盾。证明用到的二项式同余对 $p=3$ 仍成立：相关展开中 $p-3=0$，允许低位指数零，且 $(1+x)^{ap+b}\equiv(1+x^p)^a(1+x)^b\pmod p$ 对任意非负整数 $a$ 成立，不要求 $a<p$。唯一需要 $p$ 为奇素数的最后一步是 $2\not\equiv0\pmod p$，模三满足此条件。

</div>

## 第四十九章题解

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

由于 $\gcd(5,7-1)=1$，$f=X^5$ 在 $\mathbb F_7$ 上是置换多项式。因为 $5\cdot5=25=4\cdot6+1$，取逆多项式 $g=Y^5$ 即可。对于任意非零域元素 $x$，$x^6=1$，所以 $x^{25}=x$；对零也成立。因此两个方向的复合均为恒等函数。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

在域中 $x^2=0$ 当且仅当 $x=0$，所以唯一零点条件满足。但是取 $k=3$，它属于 $1,\ldots,q-2=5$，则 $[f^3]_7=X^6$，最高项系数为一，故 $\sum_{x\in\mathbb F_7} f(x)^3=-1\ne0$。这违反 Hermite 判据。也可直接见到 $1$ 与 $-1$ 是不同的原像但平方同为一，所以 $f$ 不是置换。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

由于 $\gcd(3,4)=1$，$x\mapsto x^3$ 是 $\mathbb F_5$ 上的双射；再复合平移 $t\mapsto t+2$，所以 $f(x)=x^3+2$ 也是双射。逆函数先减去二，再取三次幂，故
$$
 g(Y)=(Y-2)^3=Y^3+4Y^2+2Y+2\quad\text{在 }\mathbb F_5[Y]\text{ 中}.
$$
其次数小于五。对每个 $x$，$g(f(x))=(x^3)^3=x^9=x$，其中零处直接成立，非零处利用 $x^4=1$。对任意 $y$，同理 $(y-2)^9=y-2$，故 $f(g(y))=(y-2)^9+2=y$。于是两方向均为恒等。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

在 $q=3$ 时，指标范围 $1\le k\le q-2$ 只含 $k=1$，所以唯一的非平凡条件是 $\sum_x f(x)=0$。取常数多项式 $f(X)=1$，则求和为域中的 $1+1+1=0$，满足这个幂和条件，但每个原像都映到一，不是双射；同时它没有零点。因而仅有幂和条件不充分，必须另检查零恰有一个逆像。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

当 $y\in\mathbb F_5$ 时，条件 $2a+1=y$ 的唯一解是 $a=3(y-1)$（因为 $2\cdot3=1$ 在域中）。公式 (49.6) 的每个求和项带有指示函数，恰只有这个 $a$ 对应的项非零，所以公式定义的逆在每个 $y$ 处正好取 $3(y-1)$。右侧已是次数小于五的多项式，依规范代表唯一性，公式的整个多项式就等于 $3Y-3$，无需展开。直接核对：
$$
 g(f(x))=3(2x+1)-3=x,\qquad
 f(g(y))=2(3y-3)+1=y
$$
均在 $\mathbb F_5$ 上成立。

</div>

## 第五十章题解

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

计算
$$
 \det\begin{pmatrix}v&w\\v^q&w^q\end{pmatrix}
 =v^{q+1}\big((w/v)^q-w/v\big).
$$
因为 $v\ne0$，行列式为零当且仅当 $w/v$ 是 $X^q-X$ 的根。该多项式已经在 $F$ 上有全部 $q$ 个根，故其在 $K$ 中的根也恰为 $F$。另一方面 $v,w$ 的 $F$-线性相关等价于 $w=cv$ 对某个 $c\in F$ 成立：任何非平凡关系 $\alpha v+\beta w=0$ 中 $\beta\ne0$（否则 $\alpha=0$），可解为 $c=-\alpha/\beta$。因此二者等价，且行列式不为零恰对应线性无关。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

若 $b=0$，因系数不全为零，$a\ne0$，乘以 $a$ 的映射为双射，所以核维数为零。若 $b\ne0$，则多项式次数为 $q$，最多有 $q$ 个根；它的核是 $F$-子空间，大小为 $q^r$（$r$ 为维数），所以 $r\le1$。当 $a=0$ 时，方程化成 $x^q=0$，在域中只有零为解，因此核维数实际为零。这也表明上界一不必达到。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

唯一表示将这些规范线性化多项式与 $F$-线性算子一一对应，故只需数有序 $F$-基作为一个固定基的像。第一个基向量的像不能为零，有 $q^n-1$ 种；选好 $i$ 个独立像后，它们张成大小为 $q^i$ 的子空间，下一个像必须在此空间之外，有 $q^n-q^i$ 种。每个有序独立的 $n$ 元组唯一确定一个线性双射。故所求数为
$$
 |\operatorname{GL}_n(F)|=\prod_{i=0}^{n-1}(q^n-q^i).
$$
各代表的系数元组不同就给出不同算子，因此这个计数也是不同多项式代表的确切数目。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

$\omega$ 不是零或一，因为二者都不是所给三次多项式的根，故 $1,\omega$ 在 $\mathbb F_2$ 上独立。先取 $V=\mathbb F_2\cdot1$，其子空间多项式为 $P_V=X^2+X$。记 $a=P_V(\omega)=\omega^2+\omega$，则 $a\ne0$。由递推，在特征二中
$$
 \begin{aligned}
 P_U(X)&=P_V(X)^2-aP_V(X)\\
       &=X^4+(1+a)X^2+aX .
 \end{aligned}
$$
这是首一次数四的线性化多项式。它在零处为零，在一处为 $1+(1+a)+a=0$，在 $\omega$ 处为 $a^2-a^2=0$，并由加法线性性在 $1+\omega$ 处也为零。四者不同，多项式次数为四，不再有其他根。因此它的根恰为 $U$，与定义一致。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

在特征三下，$\operatorname{Tr}(1)=1+1+1=0$。不过迹多项式 $X+X^3+X^9$ 非零，且次数九严格小于域的二十七个元素，所以它不能在所有域元素上消失。对每个 $x$，取迹的三次幂得
$$
 (\operatorname{Tr}(x))^3=x^3+x^9+x^{27}
 =x^3+x^9+x=\operatorname{Tr}(x).
$$
因此迹值属于 $\mathbb F_3$，并且由 Frobenius 加法律可知它是 $\mathbb F_3$-线性的。由于此映射非零且目标一维，其像是整个 $\mathbb F_3$，共三个元素；核维数为 $3-1=2$，共九个元素。迹在一处为零并不与迹满射矛盾。

</div>

## 第五十一章题解

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

模五的非零平方为 $1,4$，非平方为 $2,3$，故
$$
 \tau_5=\zeta+\zeta^4-\zeta^2-\zeta^3.
$$
使用 Galois 符号公式，$\chi_5(2)=-1$ 而 $\chi_5(4)=1$，所以 $\sigma_2(\tau_5)=-\tau_5$，$\sigma_4(\tau_5)=\tau_5$。高斯和平方为
$$
 \tau_5^2=(-1)^{(5-1)/2}5=5.
$$
这与 $\sigma_4$ 为复共轭并保持高斯和、而另一个共轭改变平方根符号的现象完全吻合。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

由于 $\tau_p^2=\varepsilon_p p$，其中 $\varepsilon_p=\pm1$。当 $\ell\ne p$ 时，整数 $\varepsilon_p p$ 与 $\ell$ 互素，所以存在整数 $c$ 满足 $c\varepsilon_p p\equiv1\pmod\ell$。于是
$$
 \tau_p\cdot c\tau_p=c\varepsilon_p p\equiv1\pmod{\ell R},
$$
这说明 $c\tau_p$ 在商环中是一个逆元。若 $\ell=p$，则 $\tau_p^2\equiv0\pmod{pR}$，而 $1\not\equiv0\pmod{pR}$ 因为 $R$ 是自由整数模且基含单位元。于是 $\tau_p$ 在商环中不可能可逆，消去它便无合法依据。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

$11\equiv4\pmod7$，而 $4=2^2$，故 $\left(\frac{11}{7}\right)=1$。两个素数 $7,11$ 都模四余三，因此互反律的符号为 $-1$，得到
$$
 \left(\frac7{11}\right)=-\left(\frac{11}{7}\right)=-1 .
$$
直接列模十一的非零平方余数 $\{1,3,4,5,9\}$，其中不含七，也核对了后一结论。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

$p=13$，$m=6$，数字 $2,4,6,8,10,12$ 的对称整数代表分别为 $2,4,6,-5,-3,-1$。恰有三个负代表，所以 Gauss 引理给 $\left(\frac2{13}\right)=(-1)^3=-1$。补充律的指数为
$$
 \frac{13^2-1}{8}=\frac{168}{8}=21,
$$
亦为奇数，所得符号同为负一。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

模十一的二次 Gauss 和满足 $\tau_{11}^2=(-1)^5\cdot11=-11$，故 $\mathbb Q(\tau_{11})=\mathbb Q(\sqrt{-11})$（它不是有理数）。由 $\sigma_b(\tau_{11})=\chi_{11}(b)\tau_{11}$，因为 $\tau_{11}\ne0$，稳定它的自同构恰对应平方子群，阶为五，指数为二。圆分域的 Galois 群是十阶循环群，唯一的指数二子群正是这个平方子群。因此唯一的二次子域是其固定域 $\mathbb Q(\sqrt{-11})$。

</div>

## 第五十二章题解

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

两个陪集分别是模十一的非零平方与非平方。令周期 $\eta_0,\eta_1$ 分别对这两类求和，则 $\eta_0+\eta_1=-1$，而 $\eta_0-\eta_1=\tau_{11}$。因此
$$
 4\eta_0\eta_1=(\eta_0+\eta_1)^2-(\eta_0-\eta_1)^2
 =1-(-11)=12,
$$
故 $\eta_0\eta_1=3$。两个周期的共同最小多项式为
$$
 (T-\eta_0)(T-\eta_1)=T^2+T+3.
$$
它的次数恰为二也可由高斯周期稳定子及 Galois 轨道定理直接得知。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

$p-1=12$，$h=3$，故 $k=4$。阶四循环子群 $H$ 含唯一的阶二元素 $-1$，因而 $t_0=0$。迹矩阵为
$$
 A=13I-4J=\begin{pmatrix}
 9&-4&-4\\-4&9&-4\\-4&-4&9
 \end{pmatrix}.
$$
常数方向上的特征值为 $13-4\cdot3=1$；其余两个中心化方向的特征值均为十三。于是周期基判别式为 $1\cdot13^2=169$，与 $p^{h-1}$ 一致。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

$p=7,h=2$，故 $k=3$，阶三子群不含阶为二的 $-1$，所以 $t_0=1$。相应的平移置换矩阵是二阶交换矩阵，
$$
 A=7\begin{pmatrix}0&1\\1&0\end{pmatrix}-3J
   =\begin{pmatrix}-3&4\\4&-3\end{pmatrix}.
$$
行列式为 $9-16=-7$，故判别式为负，绝对值恰为七。这里交换两个陪集的置换符号为负一，所以判别式的符号也与通式一致。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

展开
$$
 \begin{aligned}
 \beta\gamma&=(\zeta^3+\zeta^{-3})(\zeta^2+\zeta^{-2})
 =\zeta^5+\zeta+\zeta^{-1}+\zeta^{-5}
 =\gamma+\alpha,\\
 \gamma^2&=(\zeta^2+\zeta^{-2})^2
 =2+\zeta^4+\zeta^{-4}=2+\beta .
 \end{aligned}
$$
最后两个等号分别用 $\pm5\equiv\mp2$ 与 $\pm4\equiv\mp3\pmod7$。此外本章已有 $\alpha\beta=\beta+\gamma$ 和 $\alpha+\beta+\gamma=-1$，故
$$
 \alpha\beta\gamma=(\beta+\gamma)\gamma
 =(\alpha+\gamma)+(2+\beta)=1.
$$

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

由 $\sum_i\eta_i=-1$，可知 $1=-\sum_i\eta_i$ 是周期的整数线性组合。任意两周期的乘积依式 (52.5) 是整数常数加上周期的整数线性组合，将常数换为 $1$ 的上述表达，就得到周期的整数线性组合。所以整数张成空间 $\mathcal O=\sum_i\mathbb Z\eta_i$ 在乘法下封闭，且含单位元，是 $L$ 的子环。周期是代数整数，故 $\mathcal O$ 也包含在 $L$ 的代数整数环内。

由于周期构成 $\mathbb Q$-基，它们同时作为整数加法群的一组自由基，把 $\mathcal O$ 的秩变成 $h=[L:\mathbb Q]$，故为数域中的一个阶。要证明它是最大阶，仍须证明每个 $L$ 中的代数整数都在这个整数格内（或者证明该格在最大整数环中的指数为一），这并不能只由乘法封闭或有理基性质单独推出。

</div>

## 第五十三章题解

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

由最小多项式的平移，
$$
 \Phi_5(1+T)=\frac{(1+T)^5-1}{T}
 =T^4+5T^3+10T^2+10T+5.
$$
故 $\pi^4=-5u$，其中
$$
 u=1+2\pi+2\pi^2+\pi^3.
$$
在局部环 $A=\mathbb Z_{(5)}[\pi]$ 中，其基表示的常数项为一，模五时非零，由单位判据 $u$ 可逆。于是 $5$ 恰为 $\pi^4$ 乘一个局部单位。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

任一代数整数 $\alpha=\sum_i c_i\pi^i$ 与各基元素相乘所得迹皆为整数。因此令 $M$ 为迹矩阵，系数向量满足 $Mc=b$ 且 $b$ 为整数向量。因为 $M$ 是整数矩阵且 $\det M$ 的绝对值恰为 $p^{p-2}$，伴随矩阵公式给
$$
 c=\frac{\operatorname{adj}(M)b}{\det M}.
$$
分子是整数向量，故分母至多为 $p^{p-2}$（约分后仍是 $p$ 的幂）。取 $p=7$，统一公共分母可取 $7^5=16807$。这一估计只是迹配对给出的限制，并不意味着代数整数真的需要这样大的分母。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

$p=5$ 时，指数 $n=p-1=4$。三个非零项分别具有指数
$$
 4v_5(5^2)+1=9,\qquad
 4v_5(5)+2=6,\qquad
 4v_5(1)+3=3.
$$
最小指数为三，并且唯一由 $\pi^3$ 取得；其他两项均至少含 $\pi^6$。提出 $\pi^3$ 后，剩余因子模 $\pi$ 恰为一，故是单位。因此整个元素 $v_\pi=3$，没有最低阶项相互消去的问题。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

对分子 $\pi^3+5\pi$，两个非零项的指数分别为三与 $4+1=5$，最小值为三且唯一。所以分子的赋值为三。由于 $v_\pi(5)=4$，
$$
 v_\pi(z)=3-4=-1.
$$
因此 $z\notin A=\mathbb Z_{(5)}[\pi]$。若它是代数整数，就会整于 $A$，而上一节已经证明 $A$ 在圆分域中整闭，必迫使 $z\in A$，矛盾。故它不是代数整数。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

若 $c\in p^{-r}\mathbb Z$，则最简分母是 $p$ 的某次幂。如果 $c$ 同时属于 $\mathbb Z_{(p)}$，其最简分母又与 $p$ 互素。一个 $p$ 的幂与 $p$ 互素当且仅当该幂为一，所以 $c$ 是整数。

在全局整数环证明中，迹矩阵先保证所有代数整数的基系数属于 $p^{-(p-2)}\mathbb Z$，而局部整闭性保证它们同时属于 $\mathbb Z_{(p)}$。两类限制相交便得到各系数均为整数，故代数整数本身属于 $\mathbb Z[\pi]=\mathbb Z[\zeta_p]$，完成反向包含关系。

</div>

## 第五十四章题解

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

当 $p=7,h=2$ 时，$k=3$；奇数阶子群不含 $-1$，因此该二次子域为虚二次域。上一章高斯周期基的判别式为 $(-1)^{h/2}p^{h-1}=-7$；由本章整基定理，这也是域自身的实际判别式。全分歧定理给 $7\mathcal O_L=(\theta)^2$，其中 $\mathcal O_L/(\theta)\simeq\mathbb F_7$。故素数七的分歧指数为二、残余度数为一，只有一个上方素理想。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

$p=13,h=3$ 时 $k=(13-1)/3=4$，该偶数阶循环子群含 $-1$，故实际域判别式为 $13^{3-1}=169$。由 $\theta=\prod_{a\in H}(1-\zeta^a)$，每个因子恰有 $v_\pi=1$，于是 $v_\pi(\theta)=k=4$。若非零 $x\in L$ 写成 $\pi^r u$（$u$ 局部单位），则其对 $H$ 的不变性与 $\sigma_a(\pi)/\pi\equiv a\bmod\pi$ 一起给出 $a^r=1$ 对所有 $a\in H$。取一个阶为四的元素，推出 $4\mid r$。反过来 $\theta$ 的任意整数次幂给出每个四的倍数作为赋值，故赋值群恰为 $4\mathbb Z$。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

由有限几何级数，
$$
 \frac{\zeta^a-1}{\zeta-1}=1+\zeta+\cdots+\zeta^{a-1}.
$$
模 $\pi=\zeta-1$ 时，每项都等于一，故该比值的残余类为 $a$。由于 $1\le a<p$，其残余类非零，故是局部单位。于是 $\sigma_a(\pi)/\pi$ 是残余类为 $a$ 的单位。若 $x=\pi^r u$ 属于固定子域，则对每个 $a\in H$，
$(\sigma_a(\pi)/\pi)^r(\sigma_a(u)/u)=1$；后一个比值残余类为一（自同构作用在残余域为恒等），所以 $a^r=1$。由 $H$ 阶为 $k$，取其生成元便证明 $k$ 整除 $r$。这解释了该局部单位的残余类为何直接控制固定子域中元素的赋值。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

因 $\zeta\zeta^{-1}=1$，
$$
 \theta=(1-\zeta)(1-\zeta^{-1})
        =2-(\zeta+\zeta^{-1})=2-\alpha .
$$
$\alpha$ 的三个共轭都由最小多项式 $P(T)=T^3+T^2-2T-1$ 给出，所以
$$
 \operatorname{Norm}_{L/\mathbb Q}(2-\alpha)
 =P(2)=8+4-4-1=7.
$$
该情形 $h=3$，全分歧证明给 $\theta\mathcal O_L$ 为范数七的素理想，且 $7/\theta^3$ 是 $\mathcal O_L$ 的单位，因此 $7\mathcal O_L=(\theta)^3$。这是一条理想等式；整数七与 $\theta^3$ 本身只需相差一个单位，并不声称两个元素相等。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

次数二的子域对应阶为 $k=(p-1)/2$ 的唯一子群，即平方子群。若 $p\equiv1\pmod4$，则 $k$ 为偶数，因该子群循环并含唯一二阶元素 $-1$，所以复共轭固定其固定域 $L$，它是实二次域；实际判别式由 (54.3) 为 $p$。若 $p\equiv3\pmod4$，则 $k$ 为奇数，不含 $-1$，所以复共轭在 $L$ 上非平凡，$L$ 为虚二次域，判别式为 $(-1)^{2/2}p=-p$。与之前 Gauss 和的证明一致，两个情形分别为 $\mathbb Q(\sqrt p)$ 与 $\mathbb Q(\sqrt{-p})$。

</div>

## 第五十五章题解

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**解。** 由于九次本原单位根是九次单位根中非三次单位根的部分，
$$
 \Phi_9(T)=\frac{T^9-1}{T^3-1}=1+T^3+T^6 .
$$
展开平移式得
$$
 \Phi_9(T+1)
 =T^6+6T^5+15T^4+21T^3+18T^2+9T+3 .
$$
首项系数是一，其余每个系数均为三的倍数，常数项三却不是九的倍数。因此平移式符合素数三处的 Eisenstein 判据，在有理数域上不可约，原多项式同样不可约，且 $[\mathbb Q(\zeta_9):\mathbb Q]=6$。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**解。** $\Phi_8(T)=T^4+1$，导数 $\Phi_8'(\zeta_8)=4\zeta_8^3$。这是四次域，单位根的范数绝对值为一，故导数的范数绝对值等于 $4^4=256$。由幂基判别式与导数范数的关系，
$$
 |\operatorname{disc}(1,\zeta_8,\zeta_8^2,\zeta_8^3)|=256=2^8 .
$$
直接代入素数幂公式也得 $N=2^{3-1}(2-1)=4$，指数 $3\cdot4-2^{3-1}=8$，与前面的计算一致。该幂基由整基定理确为整基，所以这也是域判别式的绝对值。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**解。** $m=25=5^2$，故 $N=5(5-1)=20$。$\zeta_{25}^5$ 是五次本原单位根，所得子域次数为四；由塔式次数公式，大域在该子域上的次数是五。因此
$$
 |\operatorname{Norm}_{K_{25}/\mathbb Q}(\zeta_{25}^{5}-1)|
 =|\operatorname{Norm}_{K_5/\mathbb Q}(\zeta_5-1)|^5
 =5^5 .
$$
导数表达式的分子范数绝对值为 $25^{20}$，分母范数如上，所以判别式绝对值为 $5^{40-5}=5^{35}$。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**解。** 由该 Eisenstein 扩张的次数四，归一化一致化元赋值满足 $v_\theta(3)=4$。三个非零项分别具有赋值
$$
 v_\theta(3\theta)=5,\qquad v_\theta(\theta^2)=2,\qquad
 v_\theta(9\theta^3)=11 .
$$
最小值二唯一取得，将和式除以 $\theta^2$ 后模 $\theta$ 的余数是一个单位，故和式 $x=3\theta+\theta^2+9\theta^3$ 的赋值恰为二。继而
$$
 v_\theta(x/3)=2-4=-2 .
$$
这是负赋值，因而 $x/3$ 不属于 $A$。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**解。** 幂基的迹矩阵是整数矩阵，若其行列式绝对值为 $p^a$，则通过逆矩阵的伴随矩阵表达可知，每个代数整数在该基中的系数分母至多含素数 $p$。这只约束了可能的分母，不保证它们都消失：即使幂基张成的格子在整数环中具有有限指数，仍可能存在指数为 $p$ 的真扩张。要排除这一可能性，使用 Eisenstein 局部引理，证明 $A=\mathbb Z_{(p)}[\pi]$ 在其分式域中整闭。每个全局代数整数也整于 $A$，因而属于 $A$，在平移幂基中的系数没有 $p$ 因子作分母。与前述分母只能含 $p$ 的结论合并，遂知系数均为整数。这才完成整基证明。

</div>

## 第五十六章题解

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**解。** 当 $p\nmid n$ 时，模 $p$ 的导数 $nT^{n-1}$ 不为零，且与 $T^n-1$ 互素：后者的常数项为负一，故没有因子 $T$。这保证 $T^n-1$ 无重不可约因子，才能将两个不同整数多项式因子在模 $p$ 下具有公共因子的假设化为矛盾。若 $p\mid n$，取例如 $n=p$，则
$$
 T^p-1=(T-1)^p\quad\text{于 }\mathbb F_p[T].
$$
因 $p\ge2$，右边含平方因子，且导数为零。可见上述反证此时失去关键条件，并非原不可约多项式必然在有理数域上变得可约。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**解。** 选相容本原根，使 $\zeta_8=\zeta_{24}^3,\zeta_3=\zeta_{24}^8$。由 $3\cdot3-8=1$，有 $\zeta_{24}=\zeta_8^3\zeta_3^{-1}$；两边包含关系给出 $K_8K_3=K_{24}$。次数分别为四、二、八，即满足乘法关系。素数幂判别式绝对值分别为 $2^8,3$，故互素；各自的标准幂基均为整基。乘积整基引理于是给出八个基元素
$$
 1,\zeta_8,\zeta_8^2,\zeta_8^3,\,
 \zeta_3,\zeta_8\zeta_3,\zeta_8^2\zeta_3,\zeta_8^3\zeta_3 .
$$
这八个元素是一个有理数基，又因引理保证整系数张成全部代数整数，从而构成 $K_{24}$ 的整基。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**解。** 整数七和十三之间有 Bezout 等式 $2\cdot7-13=1$，因此
$$
 c=2(7c)-(13c).
$$
括号内两个量都是整数，则右边是整数的线性组合，故 $c$ 为整数。判别式的负号不改变该结论，因为 $-7c$ 为整数等价于 $7c$ 为整数。这正是互素判别式为何可以排除乘积基所有可能分母的算术原因。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**解。** $20=2^2\cdot5$，$\varphi(20)=2\cdot4=8$；指数公式给出二的指数 $2\cdot8-8/(2-1)=8$，五的指数 $8-8/(5-1)=6$。因 $20>2$，判别式符号为 $(-1)^4=1$，故
$$
 \operatorname{disc}K_{20}=2^8 5^6,\qquad
 \mathcal O_{K_{20}}=\mathbb Z[\zeta_{20}].
$$
从已证的素数幂公式，$K_4$ 的判别式是 $-4$，$K_5$ 的判别式是 $5^3$，次数分别为二和四。张量公式给出
$$
 (-4)^4(5^3)^2=2^8 5^6,
$$
与统一公式的符号与大小均一致。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**解。** $45=3^2\cdot5$，次数 $N=\varphi(9)\varphi(5)=6\cdot4=24$。由判别式指数公式，三的指数是 $2\cdot24-24/(3-1)=36$，五的指数是 $24-24/(5-1)=18$。任一嵌入将 $\zeta_{45}$ 送至另一本原四十五次单位根；实数中的单位根只有正一与负一，阶分别为一和二，故没有实嵌入。二十四个嵌入分成十二对共轭，判别式符号为 $(-1)^{12}=1$。综上
$$
 \operatorname{disc}K_{45}=3^{36}5^{18}.
$$

</div>

## 第五十七章题解

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**解。** 在特征二中直接展开，
$$
 \begin{aligned}
 (T^3+T+1)(T^3+T^2+1)
 &=T^6+T^5+T^4+T^3+T^2+T+1\\
 &=\overline{\Phi_7}(T).
 \end{aligned}
$$
两个三次因子在零和一处的值均为一，没有线性因子，故不可约。由整数环 $A_7=\mathbb Z[\zeta_7]$ 得到两个不同的素理想
$$
 \mathfrak p_1=(2,\zeta_7^3+\zeta_7+1),\qquad
 \mathfrak p_2=(2,\zeta_7^3+\zeta_7^2+1).
$$
它们的积是 $2A_7$，分别取商都得到一个八元域，因为两个不可约因子次数均为三。这里二模七的阶也确实是三（$2,4,1$），与分裂公式一致。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**解。** $\varphi(15)=8$，三个素数都不整除十五，所以分歧指数均为一。
$$
 \begin{array}{c|c|c|c|c}
 \ell&\ell^2\bmod15&f&g&|A_{15}/\mathfrak p|\\ \hline
 2&4&4&2&16\\
 7&4&4&2&2401\\
 11&1&2&4&121
 \end{array}
$$
其中二、七的平方均为四，四的平方模十五为一，且此前没有达到一，所以阶都是四；十一平方为一，但十一不等于一，故阶为二。因而各自的素理想数依次为 $8/4=2,2,8/2=4$，剩余域大小按 $\ell^f$ 计算如表。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**解。** 模八的单位类为 $1,3,5,7$。每个奇整数 $a=2k+1$ 满足
$$
 a^2-1=4k(k+1)\equiv0\pmod8
$$
（连续两个整数的积为偶数），故任何奇素数模八的阶只能是一或二。若 $\ell\equiv1\pmod8$，阶为一，四个素理想完全分裂；否则阶为二，恰产生 $4/2=2$ 个素理想，每个剩余次数为二。因为没有任何元素的阶可以达到 $\varphi(8)=4$，所以没有奇素数保持为单一素理想。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**解。** $n>2$ 保证模 $n$ 的负一不等于一；既然 $\ell\equiv-1\pmod n$，其平方等于一，乘法阶恰为二。所以分裂为 $\varphi(n)/2$ 个不同的素理想，各剩余次数为二，剩余域大小为 $\ell^2$。任一本原单位根 $\alpha$ 的 $\ell$ 次幂为 $\alpha^{-1}$，二次迭代回到 $\alpha$。因为 $\alpha=\alpha^{-1}$ 将迫使它的阶整除二而矛盾，故每条轨道恰为两个不同元素 $\{\alpha,\alpha^{-1}\}$。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**解。** 若 $x=P(\zeta_n)=\sum_j a_j\zeta_n^j$，则自同构固定整数系数，所以
$$
 \sigma_\ell(x)=\sum_j a_j\zeta_n^{j\ell}.
$$
在特征 $\ell$ 的商环 $A_n/\ell A_n$ 内，Frobenius 保持加法和乘法，而整数系数的余类满足 $a_j^\ell=a_j$，所以右边等于 $x^\ell$ 的余类，证明 (57.7)。进一步到任一剩余域，$\zeta_n$ 的像 $\alpha$ 为本原 $n$ 次单位根。若该诱导映射的第 $k$ 次幂是恒等映射，则特别有 $\alpha^{\ell^k}=\alpha$，亦即 $\ell^k\equiv1\pmod n$，故 $f\mid k$。反过来第 $f$ 次幂固定 $\alpha$ 与全部 $\mathbb F_\ell$ 元素，剩余域恰由 $\alpha$ 生成，因此固定全域。故诱导映射的阶恰为 $f$。

</div>

## 第五十八章题解

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**解。** 对素数三，$45=3^2\cdot5$，$e=\varphi(9)=6$；模五的三依次产生 $3,4,2,1$，故 $f=4,g=\varphi(5)/4=1$。因此
$$
 3A_{45}=\mathfrak P^6,\qquad A_{45}/\mathfrak P\simeq\mathbb F_{81}.
$$
对素数五，$45=5\cdot9$，$e=4$。五模九的幂依次为 $5,7,8,4,2,1$，故 $f=6,g=\varphi(9)/6=1$。因而
$$
 5A_{45}=\mathfrak Q^4,\qquad A_{45}/\mathfrak Q\simeq\mathbb F_{5^6}=\mathbb F_{15625}.
$$
两种情形都满足 $efg=24=\varphi(45)$，但分歧指数与剩余次数不同。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**解。** $6=2^1\cdot3$，而 $\varphi(2)=1$，因此 $e=1$。事实上 $K_6=K_2K_3=K_3$，因为 $K_2=\mathbb Q$；引入二次单位根负一并未扩大原域。二模三的阶为二，所以 $f=2,g=\varphi(3)/2=1$。由 (58.3)，$2A_6$ 是一个素理想（指数一），其剩余域为 $\mathbb F_4$。这说明整数阶数中出现一个素因子与域中出现非平凡分歧并不是总等价的。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**解。** $24=2^3\cdot3$，所以 $e=4$。二模三的阶为二，$f=2$、$g=1$。由于 $\langle2\bmod3\rangle=(\mathbb Z/3\mathbb Z)^\times$，分解群是整个群：
$$
 \begin{aligned}
 D&=(\mathbb Z/8\mathbb Z)^\times\times(\mathbb Z/3\mathbb Z)^\times,
       &|D|&=8,\\
 I&=(\mathbb Z/8\mathbb Z)^\times\times\{1\},&|I|&=4 .
 \end{aligned}
$$
商群由第二分量给出，为二阶循环群，对应 $\mathbb F_4/\mathbb F_2$ 的两个自同构。尽管二上方只有一个素理想，剩余域仍非平凡，故惯性群并不是整个分解群。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**解。** $21=3\cdot7$，$e=\varphi(3)=2$。三模七的幂依次为 $3,2,6,4,5,1$，恰遍历模七全部六个单位类。因此
$$
 \langle3\bmod7\rangle=(\mathbb Z/7\mathbb Z)^\times,\quad f=6.
$$
分解群大小为 $ef=12$，惯性群大小为二；整个 Galois 群的大小也是 $\varphi(21)=12$，故 $g=12/12=1$。也可直接由 $g=\varphi(7)/6=1$ 得出。于是三上方的素理想唯一，分解指数二，剩余次数六。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**解。** 令 $\pi=\zeta_{p^r}-1$，根据 (58.1)，$pA_{p^r}=(\pi)^e$ 且 $A_{p^r}/(\pi)\simeq\mathbb F_p$，其中 $e=\varphi(p^r)$。因此任何包含 $p$ 的素理想也必包含 $\pi$，而 $(\pi)$ 已是极大理想，所以唯一的素理想为 $(\pi)$。其分歧指数为 $e$，剩余次数为一。所有 Galois 自同构均保持唯一的位于 $p$ 上方的素理想，所以分解群为整个 Galois 群。剩余域仅为 $\mathbb F_p$，自同构固定所有整数余类，而这些余类就是整个剩余域，因此所有分解群元素都在剩余域上恒等。故惯性群等于分解群，皆为 $(\mathbb Z/p^r\mathbb Z)^\times$。

</div>

## 第五十九章题解

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**解。** 令 $\omega=e^{2\pi i/3}$。因为 $a$ 阶为三，$\chi(a)$ 必是 $1,\omega,\omega^2$ 三个数之一。每个值都唯一确定 $\langle a\rangle$ 的一个特征标，并由延拓引理恰有 $[G:\langle a\rangle]=12/3=4$ 个延拓。因此
$$
 \prod_{\chi\in\widehat G}(1-\chi(a)X)
 =[(1-X)(1-\omega X)(1-\omega^2 X)]^4
 =(1-X^3)^4.
$$
这个结论不依赖 $G$ 的具体循环因子分解。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**解。** $U(8)=\{1,3,5,7\}$，其中 $-1\equiv7$，$-5\equiv3$。每个特征标可指定 $\chi(-1),\chi(5)$ 两个独立的正负号。约化到模四的核为 $\{1,5\}$，因此两个 $\chi(5)=1$ 的特征标能下降到模四：其中 $\chi(-1)=1$ 时导子一，$\chi(-1)=-1$ 时导子四。其他两个特征标均因 $\chi(5)=-1$ 不能下降到模四，而所有真因子都整除四，故导子均为八。题给特征标有
$$
 \chi(1)=1,\quad\chi(3)=\chi((-1)5)=-1,\quad
 \chi(5)=-1,\quad\chi(7)=1 .
$$
这组值的导子为八。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**解。** 五和七都是一次幂素数，所以各坐标的最小指数只能为零或一。五坐标非平凡，不能下降到平凡的模一单位群，故 $c_5=1$；七坐标恒为一，可以下降到平凡群，故 $c_7=0$。由导子定理 $d=5^1 7^0=5$。能下降的模数恰为三十五的因子中五的倍数，因此只有五、三十五。这两个模数对应的特征标在模三十五单位类上的值都等于原特征标。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**解。** 原始模三特征标在余类一取一，在余类二取负一，所以在二、五处都取负一。提升到模十二后，二不与十二互素，按模十二的整数函数定义必须取零；五与十二互素，且五模三为二，故仍取负一。综合为
$$
 \begin{array}{c|cc}
 &a=2&a=5\\\hline
 \chi\ \text{模十二}&0&-1\\
 \chi^\ast\ \text{模三}&-1&-1
 \end{array}
$$
差异来自原始特征标可以在额外的大模数素因子处仍有非零值。群意义的提升只在模十二的单位类上要求值相同，并不保留全部正整数处的取值。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**解。** $\widehat{U(p^r)}$ 的个数为 $\varphi(p^r)$。所有导子严格小于 $p^r$ 的特征标，其导子都整除 $p^{r-1}$，故恰为能下降到模 $p^{r-1}$ 的特征标。由于约化映射满射，从该较小模数的特征标提升就是一个单射，像恰为可下降者，所以它们个数为 $\varphi(p^{r-1})$。减去即可得到
$$
 \#\{\text{导子恰为 }p^r\}
 =\varphi(p^r)-\varphi(p^{r-1})
 =p^{r-2}(p-1)^2 .
$$
代入 $p=3,r=3$，得到 $\varphi(27)-\varphi(9)=18-6=12$。

</div>

## 第六十章题解

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**解。** 模五单位群有四个特征标，唯一的主特征标导子一，其他三个非平凡特征标不能下降到模五的唯一真因子一，故导子都是五。因而
$$
 \zeta_{K_5}(s)=\zeta(s)\prod_{\substack{\chi\bmod5\\\chi\ne1}}L(s,\chi)
$$
含四个 L 因子（包括 zeta 函数）。在素数五处，只有导子一的主特征标取非零值一，其他三个为零，故局部因子为 $(1-5^{-s})^{-1}$。在素数二处，二模五的阶为四，各特征标在二上恰取得四个四次单位根一次，于是乘积的倒数为 $(1-2^{-4s})^{-1}$。这也吻合五全分歧且剩余次数一、二不分歧且剩余次数四的理想分解。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**解。** 素数二处 $8=2^3$，所以全分歧指数为四，剩余次数一，素理想数一；仅导子一的特征标在二处非零，局部因子为 $(1-2^{-s})^{-1}$。对素数 $p=3,5,7$，模八的每个对应单位类都是非平凡二阶元素，所以 $f_p=2$、$g_p=4/2=2$，给出三个局部因子
$$
 (1-3^{-2s})^{-2},\qquad
 (1-5^{-2s})^{-2},\qquad
 (1-7^{-2s})^{-2}.
$$
(59.1) 已保证每个二阶元素的特征标值为两个正一、两个负一，无须逐个列出特征标函数。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**解。** 写 $15=3\cdot5$。对三，互素部分模数为五，三模五的阶为四，所以 $f_3=4,g_3=1$，局部因子 $(1-3^{-4s})^{-1}$。模十五特征标中，在模三坐标上平凡的特征标恰等同于模五的全部四个特征标，故恰有四个关联原始特征标在三处取非零值；它们在三上的取值均为四次单位根，每个一次。类似地，对五，互素部分模数为三，五模三的阶为二，故 $f_5=2,g_5=1$，局部因子 $(1-5^{-2s})^{-1}$。恰有两个在模五坐标上平凡的特征标在五处取非零值，对应该模三群的两个特征标，取值为正一、负一。其余原始特征标的导子分别含对应的素数，因此在该素数处取零。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**解。** 由于 $d\mid n$，每个素数 $p\nmid n$ 都与两个模数互素，故 $\chi(p)=\chi^\ast(p)$，两者的局部 L 因子相同。若 $p\mid d$，两整数函数在 $p$ 处都取零，局部因子均为一。最后若 $p\mid n$ 而 $p\nmid d$，则模 $n$ 的整数函数 $\chi(p)=0$，原始函数 $\chi^\ast(p)$ 是单位根，此时 $L(s,\chi)$ 的局部因子为一，而 $L(s,\chi^\ast)$ 的局部因子是 $(1-\chi^\ast(p)p^{-s})^{-1}$。因此将后者乘上 $1-\chi^\ast(p)p^{-s}$ 即可恢复相等。对全部这类素数取有限乘积，在其余素数处保留相同的绝对收敛 Euler 积，得到题中的公式。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**解。** 模十二的四个整数特征标在二、三处都取零，所以四个 L 函数的乘积在这两个素数处的局部因子均为一。真正的 Dedekind zeta 函数在二、三处的因子分别为 $(1-2^{-2s})^{-1}$ 与 $(1-3^{-2s})^{-1}$。在其他素数处，各原始特征标及其模十二提升取值相同，因此所有局部因子均与真正的 zeta 函数匹配。综上在 $\operatorname{Re}s>1$，
$$
 \prod_{\chi\bmod12}L(s,\chi)
 =(1-2^{-2s})(1-3^{-2s})\,\zeta_{K_{12}}(s),
$$
其中左边的特征标按模十二的非单位取零。这说明将所有 L 因子使用同一个大模数延伸，将恰好错误删除二、三两处的 Euler 因子。

</div>

## 第六十一章题解

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**解。** $15=3\cdot5$，没有二部分的非平凡特征标。第三、第五素数坐标各有唯一的非平凡二次特征标，分别为 $\chi_3,\chi_5$。三种非平凡组合与对应构造为
$$
 \begin{array}{c|c|c|c}
 \text{特征标}&\text{生成元}&d&\text{二次子域}\\\hline
 \chi_3&\tau_3&-3&\mathbb Q(\sqrt{-3})\\
 \chi_5&\tau_5&5&\mathbb Q(\sqrt5)\\
 \chi_3\chi_5&\tau_3\tau_5&-15&\mathbb Q(\sqrt{-15})
 \end{array}
$$
因为 $3^\ast=-3,5^\ast=5$，所以最后一个平方为负十五，而非正十五。根据局部分类，这三种组合已经覆盖全部二次子域。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**解。** $24=2^3\cdot3$。素数二坐标允许 $\delta=1,-1,2,-2$；素数三坐标允许不选或选择 $\tau_3$，其平方为负三。空选择与 $\delta=1$ 的组合为平凡特征标，不对应二次域；其余组合给出如下七个无平方因子整数：
$$
 -1,\ 2,\ -2,\ -3,\ 3,\ -6,\ 6.
$$
相应的二次域就是 $\mathbb Q(\sqrt d)$，$d$ 分别取上述七值。各值不同，且根据上一章证明的完整对应得到七个不同二次子域。也可从群的角度核对：$U(8)\times U(3)$ 为三个二阶循环群的直积，一共有 $2^3-1=7$ 个非平凡二次特征标。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**解。** 对 $13$，有 $13^\ast=13$，所以 $\delta=1$，可取 $\tau_{13}$，其平方十三，最小圆分阶数为十三。对 $-13$，同一奇素数因子之外需要 $\delta=-1$，取 $u_{-1}\tau_{13}$，其平方为负十三，最小阶数 $4\cdot13=52$。对 $-14$，由于 $7^\ast=-7$，取 $\delta=2$，生成元 $u_2\tau_7$ 的平方为 $2(-7)=-14$，最小阶数 $8\cdot7=56$。因此分别为十三、五十二、五十六。最小性不是仅由构造得到，而是由 (61.6) 的必要性保证。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**解。** $a=7$ 时 $a^2=49\equiv17\pmod{32}$，但 $49-17=32$ 不被六十四整除，因此还不是模六十四的平方根。此时 $k=5$，按提升步骤 $a'=a+2^{k-1}=7+16=23$。平方差为
$$
 (23)^2-7^2=480\equiv32\pmod{64}.
$$
所以 $23^2=529\equiv17\pmod{64}$（$529-8\cdot64=17$），补上了高一位的误差。该计算展示了模 $2^k$ 的奇平方根可通过翻转恰当的高位提升到模 $2^{k+1}$。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**解。** $K_9$ 的单位群只有素数三这一局部坐标；非平凡二次特征标必下降到模三，且唯一，为 $\chi_3$。因此 $K_9$ 只有一个二次子域，即 $\mathbb Q(\sqrt{-3})$。对 $K_{12}$，它的最小圆分阶数 $|-3|=3$ 整除十二，故 $\mathbb Q(\sqrt{-3})\subseteq K_{12}$。于是两个域的共同二次子域恰为这一个。也可由整除判据直接说明：任何共同二次子域的最小导子必须整除九与十二的最大公因数三；非平凡的可能只有导子三，对应 $d=-3$。这是导子的信息，并非由两个域的次数直接推出。

</div>

## 第六十二章题解

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**解。** 因 $17\equiv1\pmod4$，按二次整数环公式，整基为
$$
 1,\quad \omega=\frac{1+\sqrt{17}}2 .
$$
其判别式为 $D=17$，原始二次特征标的导子是 $|D|=17$。又因 $17\equiv1\pmod8$，生成元的最小多项式 $T^2-T-4$ 模二化为 $T(T+1)$，为两个不同线性因子。因此二分裂成两个不同的素理想，每个剩余域为 $\mathbb F_2$，分歧指数均为一。与此相对，若只用 $\sqrt{17}$ 生成的子环，模二将得到平方因子而误判分歧，这说明准确整基的重要性。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**解。** $d=-6\equiv2\pmod4$，故整基为 $1,\sqrt{-6}$，判别式 $D=4d=-24$。整数生成元的多项式为 $T^2+6$。模二、模三均化为 $T^2$，因此二、三都是一个素理想的平方，分歧指数二。对于素数五，$D=-24\equiv1\pmod5$，为非零平方，所以五分裂为两个不同素理想。对于七，$D=-24\equiv4\pmod7$，也为非零平方，所以七同样分裂。总结：
$$
 \begin{array}{c|c|c|c}
 p&e&f&g\\\hline
 2&2&1&1\\
 3&2&1&1\\
 5&1&1&2\\
 7&1&1&2
 \end{array}
$$

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**解。** $13\equiv1\pmod4$，故 $D=13$。因为十三模八为五，$\chi_D(2)=-1$，而十三模三为一，是非零平方，所以 $\chi_D(3)=1$。十三整除判别式，故 $\chi_D(13)=0$。分别代入统一局部因子 $[(1-p^{-s})(1-\chi_D(p)p^{-s})]^{-1}$，得到
$$
 E_2(s)=(1-2^{-2s})^{-1},\qquad
 E_3(s)=(1-3^{-s})^{-2},\qquad
 E_{13}(s)=(1-13^{-s})^{-1}.
$$
对应的理想分解依次为保持素理想、完全分裂、全分歧。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**解。** 在特征二的剩余域中 $-1=1$，所以即使知道 $\sigma_2(\sqrt d)=\chi_D(2)\sqrt d$，模二以后也无法区分 $\chi_D(2)=1$ 与 $-1$。但因 $D$ 为奇数，$d=D\equiv1\pmod4$，整数环的生成元为 $\omega=(1+\sqrt d)/2$。若特征标取正一，自同构固定 $\omega$，Frobenius 同余给出 $\bar\omega^2=\bar\omega$；故 $\bar\omega$ 落在 $\mathbb F_2$ 中，生成元多项式模二为 $T^2+T$。若特征标取负一，自同构将 $\omega$ 送至 $1-\omega$，故模二为 $\bar\omega^2=1+\bar\omega$，生成元多项式模二为 $T^2+T+1$。后一多项式不可约，因此两种符号现在可由是否有两个线性因子精确判别，而不需要在特征二中分辨正负一。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**解。** $d=-3\equiv1\pmod4$，所以实际判别式 $D=-3$，原始二次特征标导子三。这恰是 $U(3)$ 上唯一非平凡特征标，作为正整数函数为
$$
 \chi_{-3}(a)=
 \begin{cases}
 0,&a\equiv0\pmod3,\\
 1,&a\equiv1\pmod3,\\
 -1,&a\equiv2\pmod3.
 \end{cases}
$$
因而 $\zeta_{\mathbb Q(\sqrt{-3})}(s)=\zeta(s)L(s,\chi_{-3})$。二、三、七的特征标值依次为负一、零、正一，对应 Euler 因子为
$$
 (1-2^{-2s})^{-1},\qquad
 (1-3^{-s})^{-1},\qquad
 (1-7^{-s})^{-2}.
$$
这些因子分别对应剩余次数二的单素理想、剩余次数一的重素理想、两个剩余次数一的不同素理想。

</div>

## 第六十三章题解

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**解。** $n=3^3$，$r=3,m=1,N=18$。根据 (63.2)，导子分布为
$$
 \begin{array}{c|rrrr}
 c&1&3&9&27\\\hline
 \text{个数}&1&1&4&12
 \end{array}
$$
因为 $\varphi(3)-\varphi(1)=1$，$\varphi(9)-\varphi(3)=4$，$\varphi(27)-\varphi(9)=12$。个数之和十八吻合特征标总数。故导子乘积为
$$
 1\cdot3^1\cdot9^4\cdot27^{12}=3^{1+8+36}=3^{45}.
$$
通过指数尾和公式也得到 $3\cdot18-18/(3-1)=54-9=45$。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**解。** $12=4\cdot3$，$U(12)$ 分解为 $U(4)\times U(3)$，两个二阶群各有一个平凡、一个非平凡特征标。模四的非平凡特征标导子四，模三的非平凡特征标导子三。因此四组选择的导子分别为一、四、三、十二，乘积为 $144$。另一方面 $N=\varphi(12)=4$，完整域判别式的二指数为 $2N-N/(2-1)=4$，三指数为 $N-N/(3-1)=2$，所以
$$
 |\operatorname{disc}K_{12}|=2^4 3^2=144 .
$$
两种独立计算吻合。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**解。** $40=2^3\cdot5$，$N=\varphi(8)\varphi(5)=4\cdot4=16$。由导子指数尾和公式，二的指数总和是
$$
 3\cdot16-\frac{16}{2-1}=32,
$$
五的指数总和是 $16-16/(5-1)=12$。不存在其他素数的导子指数，因为每个导子均整除四十。因此完整导子乘积为 $2^{32}5^{12}$。重新按分布核对二的指数：局部模八两个导子八、一个导子四、一个导子一，这四种各有四个模五特征标搭配，故 $4(3+3+2+0)=32$；五的非平凡特征标有三个，每种搭配四个模八特征标，故指数为十二。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**解。** $18=2\cdot3^2$，$N=\varphi(18)=6$。对二，$r=1,m=9>2$，故 $b_2=0$，完整导子乘积的二指数也为 $6-6=0$。对三，$r=2,m=2$，$j$ 只能为零或一，其中 $j=0$ 使 $3^j m=2$，$j=1$ 则为六，故 $b_3=1$。完整判别式中的三指数为 $2\cdot6-6/2=9$。由 (63.7)，偶特征标导子乘积的三指数为 $(9-1)/2=4$，所以 $B_{18}=3^4=81$。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**解。** 固定任意 $p\mid n$，写 $n=p^rm$、$p\nmid m$。因为 $n$ 至少具有两个不同的奇素因子，即使 $p$ 是其中一个奇素数，$m$ 仍包含另一个奇素数；若 $p=2$，则 $m$ 保留全部奇素因子。因此始终 $m\ge3$，对所有 $0\le j<r$ 都有 $p^jm\ge m>2$，不可能出现定义中的例外，所以 $b_p=0$。由 (63.8) 得
$$
 B_n^2=|\operatorname{disc}K_n|,
 \qquad B_n=\sqrt{|\operatorname{disc}K_n|}.
$$
换言之，这种情形下所有局部降模群都不会退化为模一、模二的平凡单位群，偶特征标计数可逐项严格减半。

</div>

## 第六十四章题解

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**解。** 令 $\eta=\zeta_7+\zeta_7^{-1}$，完全实子域次数为 $h=\varphi(7)/2=3$。根据整基定理，一组实际整基为 $1,\eta,\eta^2$。完整七次圆分域判别式绝对值为 $7^{7-2}=7^5$，又因为 $n=7$ 为奇素数，$t=7$、$M_7=\Phi_7(1)=7$。故
$$
 \operatorname{disc}F=\sqrt{7^5/7}=7^2=49.
$$
模七共有六个特征标，其中三个偶特征标；平凡特征标导子一，其余两个非平凡特征标因为模七为素数，均具有导子七。因此偶导子乘积 $1\cdot7\cdot7=49$，恰为实子域的判别式。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**解。** $t=20/\gcd(20,2)=10$，有两个不同素因子，故 $\Phi_{10}(1)=1$，由范数公式得到 $M_{20}=1$。完整圆分域的次数 $N=\varphi(20)=8$，其判别式二的指数为 $2\cdot8-8=8$，五的指数为 $8-8/4=6$，故
$$
 |\operatorname{disc}K_{20}|=2^8 5^6.
$$
完全实子域次数四，实际判别式为
$$
 \operatorname{disc}F=\sqrt{2^8 5^6/1}=2^4 5^3=2000.
$$
这里的平方根没有相对范数修正，因为单位根之差的范数绝对值就是一。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**解。** $10=2\cdot5$，$N=\varphi(10)=4$，二的判别式指数为零，五的指数为 $4-4/4=3$，故完整圆分域判别式绝对值为 $5^3$。但 $t=5$，$\varphi(10)/\varphi(5)=1$，所以 $M_{10}=\Phi_5(1)=5$，相对判别式范数不能忽略。代入公式，
$$
 \operatorname{disc}F=\sqrt{5^3/5}=5.
$$
模十特征标全部来自模五（模二部分平凡），其中两个偶特征标为平凡特征标与唯一非平凡二次特征标，其导子分别是一和五。乘积为五，恰等于真正实子域的判别式，而非完整判别式绝对值的平方根。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**解。** 设 $x=a+\zeta b$，其中 $a,b\in\mathcal O_F$。复共轭固定 $a,b$，所以
$$
 \overline x=a+\zeta^{-1}b .
$$
条件 $\overline x=-x$ 等价于 $2a+(\zeta+\zeta^{-1})b=0$，即 $2a=-\eta b$。反之该等式成立也会直接给出变号性质。对 $\zeta-\zeta^{-1}=2\zeta-\eta$，选择 $a=-\eta,b=2$，两者都是实子域中的代数整数且满足 $2a=-\eta b$，因此它是一个确实变号的代数整数。一般变号元素的 $b$ 是否为二的倍数，还取决于 $\eta b$ 的整除性质；上述等式并没有无条件证明所有变号元素都为该元素的整系数倍数。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**解。** $n=24$ 时 $t=12$ 有两个不同素因子，故 $\Phi_{12}(1)=1$、$M_{24}=1$。$N=\varphi(24)=8$，完整域判别式二指数为 $3\cdot8-8=16$，三指数为 $8-8/2=4$。因此
$$
 \operatorname{disc}F=\sqrt{2^{16}3^4}=2^8 3^2=2304.
$$
下面独立地核对偶导子。$U(8)$ 的两个偶特征标为平凡特征标和 $\chi_2$（导子一、八），两个奇特征标为 $\chi_{-1}$ 和 $\chi_{-2}$（导子四、八）。$U(3)$ 只有平凡的偶特征标（导子一）及非平凡奇特征标 $\chi_3$（导子三）。因为总特征标在 $-1$ 处的值是两坐标符号之积，要么两边都偶，要么两边都奇。因此四个偶特征标的导子为
$$
 1,\quad8,\quad4\cdot3=12,\quad8\cdot3=24.
$$
乘积 $1\cdot8\cdot12\cdot24=2304$，与实子域判别式相等。

</div>

## 第六十五章题解

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**解。** 每个 $\sigma(x)$ 都是上层数域中的代数整数，故其有限乘积 $y$ 是代数整数。对任意 $\tau\in G$，$\tau(y)=\prod_{\sigma\in G}\tau\sigma(x)$，而 $\tau\sigma$ 随 $\sigma$ 遍历 $G$，所以 $\tau(y)=y$。由 $L/K$ 的 Galois 性，固定域为 $K$，故 $y\in K$，结合整性得到 $y\in A=\mathcal O_K$。由于 $x\in\mathfrak P$ 且乘积其余因子均在整数环内，$y\in\mathfrak P\cap A=\mathfrak p$，又因 $\mathfrak Q$ 位于 $\mathfrak p$ 上方，得到 $y\equiv0\pmod{\mathfrak Q}$。但 $x\equiv1\pmod{\sigma^{-1}\mathfrak Q}$ 对所有 $\sigma$ 成立，所以 $\sigma(x)\equiv1\pmod{\mathfrak Q}$，相乘得 $y\equiv1\pmod{\mathfrak Q}$。这两个同余互相矛盾，因为 $\mathfrak Q$ 是真理想。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**解。** 当 $\sigma\notin D_{\mathfrak P}$ 时，$\sigma^{-1}\mathfrak P$ 是另一个上方素理想，题设 $a$ 在其模下为零，因此 $\sigma(a)$ 在 $\mathfrak P$ 模下为零。若剩余域生成元 $\bar a$ 非零，它的所有剩余 Galois 共轭也非零，故任何实现这些共轭值的 Galois 自同构 $\sigma$ 必属于分解群。若选的是零元素（例如在平凡剩余扩张中零也能生成底层域），则非分解群元素的零模值与目标零值无法通过这个识别论证区分。因此在该证明中应选非零生成元。结合 $F_a(T)$ 的模化简包含全部剩余共轭根，就确立了每个剩余自同构都有一个属于分解群的提升。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**解。** 基本次数关系 $efg=[L:K]$ 给出 $3\cdot2\cdot g=24$，故 $g=4$。分解群的大小 $|D_{\mathfrak P}|=ef=6$，惯性群的大小 $|I_{\mathfrak P}|=e=3$。由剩余自同构满射定理，商群
$$
 D_{\mathfrak P}/I_{\mathfrak P}
 \simeq\operatorname{Gal}(\mathbb F_{q^2}/\mathbb F_q)
$$
是二阶循环群，其生成元是 $q$ 次 Frobenius 映射。这里 $q$ 表示底层剩余域的元素个数。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**解。** 循环群中不同阶子群的交，其大小是两个阶数的最大公因数，故
$$
 |D_L\cap H|=\gcd(12,6)=6,\qquad
 |I_L\cap H|=\gcd(4,6)=2.
$$
限制到固定域后，$|D_M|=12/6=2$，$|I_M|=4/2=2$。所以
$$
 e_M=2,\quad f_M=2/2=1,\quad
 g_M=[G/H:D_M]=(24/6)/2=2.
$$
检验 $e_M f_M g_M=2\cdot1\cdot2=4=[M:K]$，与次数关系吻合。注意上层分歧指数四、剩余次数三，在取该子域后变为分歧指数二、剩余次数一。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**解。** 若 $L/K$ 在该素理想处不分歧，则其惯性群大小等于分歧指数一，因而 $I_L$ 平凡。子域中 $I_M=\pi(I_L)$ 仍为平凡群，所以 $e_M=|I_M|=1$，也不分歧。若上层完全分裂，则不仅 $e_L=1$，而且 $f_L=1$，故 $D_L$ 的大小 $e_L f_L=1$。限制到子域后 $D_M=\pi(D_L)$ 平凡，惯性群作为其子群也平凡，故 $e_M=f_M=1$，而 $g_M=[M:K]$。这恰是完全分裂的定义。

</div>

## 第六十六章题解

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**解。** $G=U(7)$ 为六阶循环群，$H=\{1,6\}$，子域的商群阶三。素数三不分歧，在模七中阶六，而且三的三次幂 $27\equiv6=-1$，所以其类在 $G/H$ 中阶三。故 $e_F=1,f_F=3,g_F=1$，局部因子为 $(1-3^{-3s})^{-1}$。素数二十九模七为一，故其类在商群中也为恒等元素，$e_F=1,f_F=1,g_F=3$，局部因子 $(1-29^{-s})^{-3}$。也就是说三在该子域中保持素理想，而二十九完全分裂。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**解。** $G=U(8)$ 有四个元素，$H=\{1,7\}$，子域次数二。对素数二，完整域中 $I=D=G$，所以 $I\cap H=H$，$e_F=4/2=2$，$f_F=g_F=1$，在二次子域全分歧。对三，因为 $3$ 在 $U(8)$ 中阶二且不在 $H$，故在商群中阶二，$e_F=1,f_F=2,g_F=1$。对七，因 $7\in H$，其类在商群中平凡，故 $e_F=1,f_F=1,g_F=2$。另一方面 $\zeta_8+\zeta_8^{-1}=\sqrt2$，二次域判别式为八。它的 Kronecker 特征标在二、三、七处分别为零、负一、正一，与分歧、保持素理想、完全分裂三种情况完全匹配。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**解。** $K_{15}$ 是 $K_3$ 和 $K_5$ 的合成域，$H=U(3)\times\{1\}$ 的所有自同构都固定 $K_5$，而 $[K_{15}^H:\mathbb Q]=|G|/|H|=8/2=4=[K_5:\mathbb Q]$。因此固定域恰是 $K_5$。当 $p=3$，完整惯性群是 $I=H$，所以 $e_F=1$；三模五阶四，完整分解群为整个 $G$，故 $f_F=4,g_F=1$，局部因子 $(1-3^{-4s})^{-1}$。当 $p=5$，完整惯性群为 $\{1\}\times U(5)$，与 $H$ 的交平凡，因而 $e_F=4$。五模三阶二，分解群仍为整个 $G$，所以 $f_F=g_F=1$，局部因子 $(1-5^{-s})^{-1}$。这与五次圆分域的直接分裂计算吻合。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

**解。** $U(7)=\langle3\rangle$ 阶六，$H=\{1,3^3\}=\{1,6\}$。一个特征标由生成元三上的值 $z$ 决定，且 $z^6=1$。在 $H$ 上平凡还要求 $z^3=1$，所以恰有三种取值：$1,\omega,\omega^2$，其中 $\omega=e^{2\pi i/3}$。值为一的是主特征标，导子一；另外两个非平凡特征标不能下降到素数七的真因子一，故导子均为七。记后两者分别为 $\chi,\bar\chi$，则
$$
 \zeta_F(s)=\zeta(s)L(s,\chi)L(s,\bar\chi),\qquad\operatorname{Re}s>1.
$$
在素数三处，这三个特征标的取值正是三个三次单位根各一次，故局部因子为 $(1-3^{-3s})^{-1}$，与子域的剩余次数三一致。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

**解。** 根据 (66.2)，$e_F=|I|/|I\cap H|$。它等于一当且仅当 $I\cap H=I$，即 $I\subseteq H$，这就是不分歧的充要条件。在此条件下，子域惯性群平凡，因而完全分裂恰等价于子域的分解群也平凡（此时 $e_F=f_F=1$ 且 $g_F=[F:\mathbb Q]$）。子域分解群为 $DH/H$，它平凡恰当 $DH=H$，即 $D\subseteq H$。反过来若 $D\subseteq H$，因为 $I\subseteq D$，不分歧自然随之成立，子域也确实完全分裂。

</div>

## 第六十七章题解

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

**解。** $P(T)=T^2-p$ 为 Eisenstein 多项式，若 $B=\mathbb Z_p[\theta]$，其实际整数基是 $1,\theta$。因为 $P'(\theta)=2\theta$，单生成不同公式给出
$$
 C_{L/\mathbb Q_p}=(2\theta)^{-1}B,\qquad
 \mathfrak D_{L/\mathbb Q_p}=(2\theta)B.
$$
一致化元 $\theta$ 的赋值为一，而 $v_L(p)=2$，故不同指数为 $v_L(2)+1$。若 $p$ 为奇素数，二是单位，$v_L(2)=0$，所以不同指数为一；若 $p=2$，$v_L(2)=2$，所以不同指数为三。这两个扩张均全分歧、$f=1$，故对应的判别式指数分别也是一与三。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

**解。** 标准幂基为 $1,\theta,\theta^2$，矩阵项为 $T^{i+j}$ 模 $P$ 的余式中 $T^2$ 的系数（$i,j=0,1,2$）。对于指数零和一，该系数为零；指数二时为一。又 $T^3\equiv-aT-b$、$T^4\equiv-aT^2-bT\pmod P$，故指数三时系数零，指数四时系数 $-a$。于是
$$
 M=\begin{pmatrix}
 0&0&1\\
 0&1&0\\
 1&0&-a
 \end{pmatrix}.
$$
沿第一行展开，得到 $\det M=-1$。所以矩阵在整数系数环上可逆，与单生成不同公式中使用的完美配对一致。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

**解。** 由 (67.5)，局部判别式指数为剩余次数乘以不同指数，即 $fd=3\cdot4=12$。从格子角度看，余不同和原整数环的商模有四层一致化元幂商；每一层虽然在上层剩余域上只有一维，但在底层剩余域上维数为三，所以每一层给出三个长度单位。因此判别式指数是十二，而不是从上层赋值直接读取的四。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

**解。** 由不同指数的塔式乘法公式，
$$
 d_{L/K}=d_{L/M}+e(L/M)d_{M/K}=2+3\cdot5=17.
$$
系数三来自上层归一化赋值对中间域的限制：对于 $u\in M^\times$，$v_L(u)=e(L/M)v_M(u)=3v_M(u)$。因此 $M$ 中指数五的不同理想扩张到 $L$ 后指数为十五，再与 $L/M$ 的不同指数二相加，得到十七。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

**解。** $P(T)=T^5-5$ 为素数五处的 Eisenstein 多项式，所以扩张次数五、全分歧且 $\theta$ 为一致化元，$\mathcal O_L=\mathbb Z_5[\theta]$。导数 $P'(\theta)=5\theta^4$，而 $v_L(5)=5$、$v_L(\theta)=1$，故不同指数
$$
 d=v_L(P'(\theta))=5+4=9.
$$
因为全分歧扩张的剩余次数为一，判别式指数也为九。若不考虑导数系数五的额外赋值而仅取次数减一，就会错误得到四。

</div>

## 第六十八章题解

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

**解。** 不分歧意味着 $e=1$，次数关系 $N=ef$ 给出 $f=4$。由于底域一致化元在上层仍是一致化元，模它后的整数基是剩余扩张的一组基；乘法矩阵与域迹模一致化元后恰变成对应的有限域乘法矩阵和迹。有限域扩张可分，故剩余迹矩阵可逆。因此整数迹矩阵行列式是单位，判别式指数为零；由 $v_K(\mathfrak d)=f d$ 及 $f=4$，不同指数也为零。这里次数为四并不意味着必有非零不同指数。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

**解。** 因扩张次数三且全分歧，$v_L(\pi_K)=3$、$v_L(\pi)=1$。三个非零项的赋值分别为
$$
 3,\quad1,\quad -3+2=-1 .
$$
它们模三的余数不同，最小值负一唯一取得，所以和式的赋值恰为 $-1$。因此 $x\notin\mathcal O_L$。也可直接从全分歧整数基判断：标准幂基中 $\pi^2$ 的系数是 $\pi_K^{-1}$，不是底域整数，故不能是上层代数整数。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

**解。** $n=8=2^3$，惯性群为 $U(8)=\{1,3,5,7\}$。对三个非恒等元素，$v_2(3-1)=1$、$v_2(5-1)=2$、$v_2(7-1)=1$，一致化元差的赋值依次为 $2,4,2$。所以低编号分歧群的大小为
$$
 |G_0|=|G_1|=4,\qquad |G_2|=|G_3|=2,\qquad
 |G_j|=1\ (j\ge4).
$$
确实在阈值 $j+1=1,2$ 时三个非恒等元素均保留；阈值为三和四时只保留元素五；再高就没有非恒等元素。由 Hilbert 不同公式
$$
 d=(4-1)+(4-1)+(2-1)+(2-1)=8,
$$
也等于三个赋值的和 $2+4+2$。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

**解。** $25=5^2$，$e=\varphi(25)=20$，惯性群中非恒等元素总数十九。$k=0$ 时模五可以取二、三、四，每类有五个模二十五的提升，故个数为十五，差赋值为一。$k=1$ 的元素满足 $a\equiv1\pmod5$ 但不是模二十五的一，恰有四个，差赋值为五。于是
$$
 d=15\cdot1+4\cdot5=35 .
$$
由一般公式也得到 $2\varphi(25)-5^{2-1}=40-5=35$。这里较深分歧元素只有四个，却贡献了二十的不同指数。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

**解。** $12=3\cdot4$，对素数三有 $r=1,m=4$，分歧指数 $e=\varphi(3)=2$；三模四的阶为二，故 $f=2$，素理想数 $g=\varphi(4)/2=1$。惯性群 $U(3)$ 的唯一非恒等元素为二，其一致化元差的赋值为 $3^{v_3(2-1)}=1$，所以局部不同指数 $d=1$。局部判别式的三指数为 $fd=2$；因为只有一个位于三上方的素理想，全部贡献就是二。完整圆分判别式公式也给出 $N(r-1/(p-1))=4(1-1/2)=2$，与该局部分歧计算吻合。

</div>

## 第六十九章题解

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

**解。** 每个完备化的判别式指数等于其剩余次数与不同指数的乘积。因此三个贡献分别为 $1\cdot0=0$、$2\cdot3=6$、$2\cdot1=2$。由全局迹格的块分解，三者相加得到
$$
 v_p(|D_F|)=0+6+2=8 .
$$
未贡献判别式指数的第一个完成化仍是全局整数环完备化的一部分，不能将它与其他贡献重复计数。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

**解。** 因为 $F/\mathbb Q$ 为 Galois，同一素数上方的素理想具有相同的局部数据。公式 (69.3) 给出
$$
 v_p(|D_F|)=\frac{12}{3}\cdot4=16.
$$
也可由次数关系 $e_F f_F g_F=12$ 得到 $f_Fg_F=4$，而每个上方素理想的判别式贡献为 $f_F\cdot4$，共有 $g_F$ 个，因此仍得到十六。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

**解。** $I=U(8)$ 有四个元素，固定子群 $H=\{1,7\}$，故 $J=H$。完整局部不同指数为八；$J$ 中唯一非恒等元素七满足 $v_2(7-1)=1$，其贡献为二。由 (69.5)，实子域局部不同指数为
$$
 d=(8-2)/2=3.
$$
又子域次数二、分歧指数二、剩余次数一且只有一个素理想，故全局判别式指数也为三，绝对值八。该子域为 $\mathbb Q(\sqrt2)$，实际整基 $1,\sqrt2$ 的判别式为 $(2\sqrt2)^2=8$，与局部计算相同且为正。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

**解。** $K_{16}$ 的惯性群 $I=U(16)$ 有八个元素，其完整不同指数按 (68.8) 为 $4\cdot8-8=24$。$J=H=\{1,9\}$，元素九的差赋值为 $2^{v_2(9-1)}=2^3=8$。故固定域的局部不同指数为 $(24-8)/2=8$，固定域次数四且全分歧，所以全局判别式绝对值为 $2^8$。事实上 $H$ 恰为降模映射 $U(16)\to U(8)$ 的核，且该核固定 $\zeta_{16}^2=\zeta_8$；$K_8$ 的次数四恰等于固定域次数，所以固定域就是 $K_8$，其已知判别式绝对值确为 $2^8$。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

**解。** 完整域 Galois 群为 $U(3)\times U(5)$，固定域次数为 $8/2=4$。对三，完整惯性群 $I=U(3)\times\{1\}$ 恰等于 $H$，故 $J=I$，(69.6) 的元素和为空，三指数为零。换言之，完整域中的三处惯性在子域 Galois 群中成为恒等。对五，$I=\{1\}\times U(5)$ 阶四，$J$ 平凡，$r=1$，所以 $I$ 中三个非恒等元素的差赋值均为一，(69.6) 给出 $v_5(|D_F|)=(4/4)\cdot3=3$。故判别式绝对值为 $5^3$。这个固定域就是 $K_5$，与它的直接判别式公式一致。

</div>

## 第七十章题解

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

**解。** 当 $H=G$ 时，固定域为 $\mathbb Q$；在整个 $G$ 上恒等于一的特征标只有主特征标，其导子一，故乘积一，吻合 $\operatorname{disc}\mathbb Q=1$。当 $H=\{1\}$ 时，固定域为完整圆分域 $K_n$，而在平凡子群上恒等于一是每个特征标都自动满足的条件，因此 $X_H=\widehat G$。公式成为
$$
 |\operatorname{disc}K_n|=\prod_{\chi\in\widehat{U(n)}}c(\chi),
$$
即第六十三章通过完整圆分判别式指数和导子分布证明过的恒等式。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

**解。** $G=U(8)$ 阶四，$H=\{1,7\}$，$N_F=2$。在 $j=0,1$ 时，模一与模二的单位群都平凡，故每次只有一个可下降特征标（平凡特征标）。当 $j=2$ 时，目标群 $U(4)$ 阶二，$H$ 中非恒等元素七模四为三，生成整个目标单位群；为了在 $H$ 上平凡，仍然只能选唯一的平凡特征标。因此三次累积个数都是一。按尾和公式，
$$
 v_2(|D_F|)=(2-1)+(2-1)+(2-1)=3 .
$$
没有其他判别式素因子，而该固定域全实，故实际判别式为 $2^3=8$。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

**解。** $U(5)$ 和 $U(7)$ 的阶分别为四、六，平方子群分别为二阶、三阶，所以 $|H|=6$，$N_F=24/6=4$。每个坐标上能在平方子群平凡的特征标，只有平凡与唯一的 Legendre 特征标。因此四个导子为 $1,5,7,35$，乘积
$$
 |D_F|=1\cdot5\cdot7\cdot35=1225=5^2 7^2.
$$
从局部公式核对：对五，惯性群阶四、与 $H$ 的交阶二，所以 $I\setminus J$ 有两个元素，且 $r=1$ 时每个差赋值为一，得到五指数 $(4/4)\cdot2=2$；对七，惯性群阶六、与 $H$ 的交阶三，所以 $I\setminus J$ 有三个元素，七指数 $(4/6)\cdot3=2$。两种计算都吻合。这里 $-1$ 模七不是平方，故 $F$ 非全实，但次数四使其两对复嵌入仍贡献正的判别式符号。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

**解。** $k=v_p(a-1)=2$ 表示该元素恰出现在降模核 $I_0,I_1,I_2$ 中，而不在下一层 $I_3$ 中。因为 $|I_0|=p^{r-1}(p-1)$、$|I_1|=p^{r-1}$、$|I_2|=p^{r-2}$，所以
$$
 |I_0|\left(\frac1{|I_0|}+\frac1{|I_1|}+\frac1{|I_2|}\right)
 =1+(p-1)+p(p-1)=p^2.
$$
这正是该元素移动圆分一致化元的差赋值。该相等是尾和计数连接局部不同公式的关键，而不是将每层权重直接视作同一个常数。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

**解。** $n=12=4\cdot3$，$G=U(4)\times U(3)$，$H=\{(1,1),(-1,-1)\}$，$N_F=2$。对二，降模核 $I_0,I_1$ 都等于 $U(4)\times\{1\}$，阶二，且与 $H$ 的交平凡。故两层可下降特征标数均为 $N_F/2=1$，导子指数总和 $(2-1)+(2-1)=2$。对三，只有 $j=0$ 一层，核为 $\{1\}\times U(3)$，阶二，与 $H$ 的交也平凡，故可下降特征标数一，导子指数总和 $2-1=1$。因此判别式绝对值 $2^2\cdot3=12$。因为 $H$ 包含复共轭，固定域完全实，判别式为正。它就是 $\mathbb Q(\sqrt3)$，其实际整数基 $1,\sqrt3$ 判别式十二，故与直接整基计算完全吻合。

</div>

## 第七十一章题解

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

**解。** 四次完全虚数域没有实嵌入，故 $r_1=0$，由 $r_1+2r_2=4$ 得 $r_2=2$。选取每对复嵌入的一个代表，两者都使用权重二，于是对数向量 $(2\log|\tau_1(u)|,2\log|\tau_2(u)|)$ 满足坐标和为零。该超平面维数为 $s-1=(0+2)-1=1$。本章的离散格论证给出单位自由秩最多为一，尽管数域次数为四。是否恰达到一则由下一章 Dirichlet 单位定理的秩下界保证。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

**解。** $K=\mathbb Q(\sqrt{-5})$ 的整基为 $1,\sqrt{-5}$，判别式 $D=-20$，$(r_1,r_2)=(0,1)$。因此 Minkowski 整数格协体积为
$$
 2^{-1}\sqrt{20}=\sqrt5.
$$
其单位秩上界为零，所以全部单位都是单位根。若有非实单位，它的迹可能为负一、零、正一，对应的最小多项式分别为 $T^2+T+1,T^2+1,T^2-T+1$，生成的二次域只能是 $\mathbb Q(\sqrt{-3})$ 或 $\mathbb Q(i)$。当前数域与这两个域不同，所以没有非实单位，实单位只有正负一。直接用范数 $a^2+5b^2=1$ 也给出 $b=0,a=\pm1$，与结论相符。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

**解。** 若所有嵌入绝对值均为一，则单位的每个正整数次幂也有同一性质，并都为代数整数。其 Minkowski 嵌入像包含在各实坐标绝对值至多一、各复坐标模长至多一的有界区域中；整数格离散，所以其中只能包含有限多个不同格点。由嵌入的单射性，存在正整数 $j<k$ 使 $u^j=u^k$，从而 $u^{k-j}=1$。

若只知道一个复嵌入绝对值为一，其他嵌入可能有绝对值大于一或小于一，单位的正次幂在全部嵌入中不再有统一界。这确实可能发生：$P(T)=T^4-T^3-T^2-T+1$ 模二化为五次圆分多项式，而二模五阶为四，故 $P$ 在有理数域中不可约。令 $y=T+T^{-1}$，则 $P(T)/T^2=y^2-y-3$。该二次方程的一根 $(1+\sqrt{13})/2>2$，对应两个正实互反根，其中一个大于一；另一根 $(1-\sqrt{13})/2\in(-2,2)$，对应一对单位圆上的非实共轭根。取大于一的实根 $u$，因 $P$ 首一且常数项一，$u$ 是代数整数单位；其某个复嵌入绝对值为一，但 $u>1$ 不可能是单位根。这说明必须同时控制全部嵌入。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

**解。** $u=2+\sqrt3$ 是代数整数，其范数为 $(2+\sqrt3)(2-\sqrt3)=1$，故它是单位。因为 $2-\sqrt3=1/(2+\sqrt3)$ 也为正，该单位的两个实嵌入给出
$$
 \ell(u)=\big(\log(2+\sqrt3),-\log(2+\sqrt3)\big).
$$
它非零，故单位对数格的秩至少为一。实二次域有两个实嵌入，单位对数空间维数为一，故秩又最多为一。二者结合，单位秩恰为一。这还没有单独证明 $2+\sqrt3$ 是基本单位，只证明单位自由部分为一阶自由阿贝尔群。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

**解。** $v_1,v_2$ 是 $\mathbb R^2$ 的一组实基。任取 $\lambda\in\Lambda$，写成 $a v_1+b v_2$，将 $a,b$ 的整数部分减去，即可得到同一陪集中且落在
$$
 \{t v_1+s v_2:0\le t,s<1\}
$$
内的一个 $\Lambda$ 元素。该平行体有界，离散加法子群在有界集合中点数有限：若有无穷多个点，可在有界集合中抽出收敛子列，使不同点的差非零且趋于零，与零点处离散性矛盾。因此商群有限。设其阶为 $m$，则 $\Lambda$ 包含 $\mathbb Z v_1+\mathbb Z v_2$，并包含于 $(1/m)(\mathbb Z v_1+\mathbb Z v_2)$，后者为秩二自由阿贝尔群。夹在两者之间的群因此是秩二自由阿贝尔群。

</div>

## 第七十二章题解

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

**解。** 数域次数 $N=r_1+2r_2=2+4=6$，选定的实嵌入与复嵌入代表个数 $s=r_1+r_2=4$。Dirichlet 单位定理给出单位自由秩 $s-1=3$。使用权重 $1,1,2,2$ 后，一个目标向量为 $(t_1,t_2,t_3,t_4)$，满足
$$
 t_1+t_2+t_3+t_4=0 .
$$
这里权重已经包含于对数坐标的定义中，不应在这个线性方程中再次乘二。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

**解。** 该坐标权重为二，而总次数四、$C=3$。代入 (72.4) 得
$$
 t_i-2\log3\le\ell_i(\alpha_t)\le t_i+2\log3,
$$
故上下偏差都至多 $2\log3$。由所有坐标上界求和并利用 $\sum_i t_i=0$，非零代数整数范数绝对值满足
$$
 1\le|\operatorname{Norm}(\alpha_t)|\le C^N=3^4=81.
$$
这个上界不随目标向量改变，是后续有限主理想论证成立的原因。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

**解。** 若整理想 $\mathfrak a$ 的指数为五，则有限加法群 $A/\mathfrak a$ 的阶为五，因此五倍任何元素都为零，即 $5A\subseteq\mathfrak a$。所以每个这类理想是有限环 $A/5A$ 的某个子群的原像。因为 $A$ 是有限秩自由整数模，$A/5A$ 有限，其子群个数有限，从而这样的理想也只有有限个。

若 $(\alpha)=(\beta)$ 且两生成元非零，则存在 $a,b\in A$ 使 $\alpha=a\beta$ 与 $\beta=b\alpha$，合并可得 $\alpha=ab\alpha$。因为在数域这个整环中 $\alpha\ne0$，所以 $ab=1$。故 $a=\alpha/\beta$ 是 $\mathcal O_K$ 的单位。这个论证不要求数域为唯一分解整环。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

**解。** 删除第三行，所得行列式为 $ad-bc$，所以真实调节子为 $|ad-bc|$。总嵌入代表数 $s=3$，故欧氏格协体积为 $\sqrt3\,|ad-bc|$。在原对数基下，新两个单位的坐标分别为 $(2,1)$ 与 $(0,3)$，变换矩阵
$$
 T=\begin{pmatrix}2&0\\1&3\end{pmatrix}.
$$
其行列式为六，故生成的子格指数为六，新组单位的删行子式绝对值为 $6|ad-bc|$。它是六倍真实调节子，而不改变原数域的不变量。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

**解。** 虚二次域的嵌入代表数 $s=1$，故单位自由秩为零，调节子为零阶空行列式的一，即 $R_K=1$。对 $\mathbb Q(\sqrt2)$，上一节已经证明基本单位为 $u=1+\sqrt2$，它的对数矩阵有两行，分别为 $\log u$ 与 $-\log u$，故 $R_K=\log u$。全部单位为 $\pm u^k$，而 $u>0$、$\operatorname{Norm}(u)=-1$，所以在当前实嵌入中取正且范数为一的单位只能是 $u^{2k}$。其对数格为 $\ell(u)$ 的偶数倍，故子格指数为二，对应计算出的行列式是 $2\log(1+\sqrt2)$。

</div>

## 第七十三章题解

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

**解。** 完全实三次域有 $r_1=3,r_2=0$，代入 (73.3) 得
$$
 \operatorname{vol}(B_T)=\frac{2^3T^3}{3!}=\frac43 T^3.
$$
Minkowski 类数界为 $M_K=\frac{3!}{3^3}\sqrt{|D_K|}=\frac29\sqrt{|D_K|}$。对于一个实嵌入、一对复嵌入的情形，$r_1=1,r_2=1$，凸体体积为
$$
 2\left(\frac\pi2\right)\frac{T^3}{3!}
 =\frac\pi6T^3,
$$
类数界为 $\frac4\pi\frac{3!}{3^3}\sqrt{|D_K|}=\frac8{9\pi}\sqrt{|D_K|}$。注意不同签名中的复坐标面积元不同，所以尽管数域次数相同，公式中的常数不同。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

**解。** $K=\mathbb Q(i)$ 的实际整基为 $1,i$，判别式 $D_K=-4$；次数二，$r_2=1$。故
$$
 M_K=\frac4\pi\frac{2!}{2^2}\sqrt4=\frac4\pi<2.
$$
由 Minkowski 类数界，每个理想类都有范数小于二的非零整理想代表。整理想范数为正整数，因此该代表的范数只能是一，故代表理想为整个整数环。所有理想类均平凡，于是类数一。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

**解。** 按 Minkowski 界，每个类都有 $\mathcal N(\mathfrak b)\le M_K<5$ 的整理想代表。当该理想不为单位理想时，其范数只能为二、三或四。将其分解为素理想之积，任何出现的素理想范数均不大于 $\mathcal N(\mathfrak b)$，所以类群由这些范数的素理想类生成。若素理想范数为四，则它的剩余域有四个元素，因四是 $2^2$，该素理想必位于有理素数二上方，剩余次数为二。它可能在二处分歧也可能不分歧，仅凭剩余域大小不能确定分歧指数。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

**解。** 虚二次域 $K$ 的 Minkowski 界为 $2\sqrt{24}/\pi$，介于三和四之间，故只需范数二和三的素理想类生成。因为二、三整除判别式，均在该域全分歧，记对应唯一素理想为 $\mathfrak p_2,\mathfrak p_3$，得到 $(2)=\mathfrak p_2^2$、$(3)=\mathfrak p_3^2$。又
$$
 (\sqrt{-6})^2=(6)=\mathfrak p_2^2\mathfrak p_3^2.
$$
由素理想分解唯一性，$(\sqrt{-6})=\mathfrak p_2\mathfrak p_3$。因此这两个理想的类互逆，且 $[\mathfrak p_2]^2=1$，所以类群的阶至多二。若 $\mathfrak p_2$ 为主理想，则由于 $\mathcal O_K=\mathbb Z[\sqrt{-6}]$，其生成元 $a+b\sqrt{-6}$ 必有范数二，即 $a^2+6b^2=2$。若 $b\ne0$ 左边至少六，若 $b=0$ 则 $a^2=2$ 无整数解。故 $[\mathfrak p_2]$ 非平凡，类数恰为二。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

**解。** 因 $\alpha\in\mathfrak a$，$(\alpha)\subseteq\mathfrak a$，于是与可逆的分式理想 $\mathfrak a^{-1}$ 相乘，得到非零整理想 $\mathfrak b=(\alpha)\mathfrak a^{-1}\subseteq A$。因为 $\alpha$ 的嵌入向量属于加权凸体 $B_T$，所有 $N$ 个嵌入绝对值（每个复代表绝对值列两次）的和不超过 $T$，而乘积为范数绝对值。所以由算术—几何平均不等式，
$$
 |\operatorname{Norm}(\alpha)|\le(T/N)^N.
$$
再用范数乘法性得 $\mathcal N(\mathfrak b)=|\operatorname{Norm}(\alpha)|/\mathcal N(\mathfrak a)$，从而得到题设上界。由于 $(\alpha)$ 的理想类平凡，该代表的理想类为 $[\mathfrak a]^{-1}$。

</div>

## 第七十四章题解

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

**解。** $\mathbb Q$ 的整数环为 $\mathbb Z$，唯一实嵌入，$s_0=N=1$，所以 $\mathcal H=\{0\}$、$P=\{0\}$。对非零实数 $y$，$t=\log|y|$、$q=0$，故
$$
 S_T=[-T,T]\setminus\{0\}.
$$
其整数格点数为 $2\lfloor T\rfloor$，由于单位群为 $\{1,-1\}$，每个轨道含两个代表，因此轨道数为 $\lfloor T\rfloor$。取参考理想 $\mathfrak a=\mathbb Z$，$\mathcal N(\mathfrak a)=1$，得到范数不超过 $X$ 的整理想数 $\lfloor X\rfloor=X+O(1)$，与公式常数 $2/(2\cdot1)=1$ 吻合（$h_K=R_K=|D_K|=1$）。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

**解。** 虚二次域有一个复嵌入代表，所以 $s_0=1,N=2,w_1=2$。对非零复坐标 $z$，有 $x_1=t=2\log|z|$，而 $q=x_1-\frac{t}{2}w_1=0$。故对数基本域只有零向量，区域条件为 $z\ne0$ 且 $2\log|z|\le\log T$，即
$$
 S_T=\{z\in\mathbb C:0<|z|\le\sqrt T\}.
$$
其面积为 $\pi T$，删去原点不影响面积。因为单位对数格的秩为零，所有单位都是单位根（没有额外自由方向），调节子的空行列式为一。所以轨道计数只需除以单位根数 $w_K$，而无须再消除自由单位方向。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

**解。** 实二次域 $\mathbb Q(\sqrt2)$ 有 $r_1=2,r_2=0,D_K=8$，单位根数为二，调节子 $R_K=\log(1+\sqrt2)$。类数一也可由 Minkowski 类数界 $\sqrt8/2=\sqrt2<2$ 得到。代入解析类数公式，
$$
 \lim_{u\downarrow1}(u-1)\zeta_K(u)
 =\frac{4\log(1+\sqrt2)}{2\sqrt8}
 =\frac{\log(1+\sqrt2)}{\sqrt2}.
$$
这里调节子必须使用基本单位而不是基本单位的平方，否则所得常数会被错误放大一倍。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

**解。** 类群的阶 $h_K$ 为有限整数。因为每个类的计数都有相同主项，将这些有限个渐近式相加得
$$
 A_K(X)=\sum_C A_C(X)=h_KcX+o(X).
$$
对于指定类 $C$，有
$$
 \frac{A_C(X)}{A_K(X)}
 =\frac{c+o(1)}{h_Kc+o(1)}
 \longrightarrow\frac1{h_K}.
$$
这里 $c>0$ 保证分母极限非零。这个结论仅说明按范数截断后的渐近比例，不是某个具体范数上的各类理想个数一定相同。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

**解。** 对实数 $u>1$，使用理想计数积分表达式，
$$
 \zeta_K(u)=u\int_1^\infty A_K(x)x^{-u-1}\,dx
           =\frac{\kappa u}{u-1}+
              u\int_1^\infty E(x)x^{-u-1}\,dx .
$$
因为 $|E(x)|\le Cx^\theta$（适当扩大 $C$ 使其对 $x\ge1$ 成立），余项积分绝对值至多
$$
 Cu\int_1^\infty x^{\theta-u-1}\,dx
 =\frac{Cu}{u-\theta}.
$$
固定 $\theta<1$，该界在 $u\downarrow1$ 时有界，所以得到题设的 $O(1)$ 结论。相比之下，仅知道 $E(x)=o(x)$ 只能普遍保证余项是 $o(1/(u-1))$，足以识别 $(u-1)\zeta_K(u)$ 的极限，却不必有界。更强的幂次误差因此提供了更精确的实轴奇点控制，但这里仍未凭此单独声称全复平面的解析延拓。

</div>

## 第七十五章题解

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

**解。** 模七单位群除以正负一后有三个陪集 $\{1,6\},\{2,5\},\{3,4\}$，对应奇数代表分别为一、五、三。因此非恒等陪集单位为
$$
 \epsilon_3=\zeta_7^{-1}(1+\zeta_7+\zeta_7^2),\qquad
 \epsilon_5=\zeta_7^{-2}(1+\zeta_7+\zeta_7^2+\zeta_7^3+\zeta_7^4).
$$
它们均为代数整数单位且由相位修正保证复共轭不变，故属于实子域。对于嵌入 $\sigma_b$，单位根乘因子的绝对值为一，于是
$$
 |\sigma_b(\epsilon_a)|
 =\frac{|1-e^{2\pi iab/7}|}{|1-e^{2\pi ib/7}|}
 =\frac{|\sin(\pi ab/7)|}{|\sin(\pi b/7)|}.
$$
分母非零，因为 $b$ 为模七单位。由此才能直接计算相应实嵌入绝对值的对数。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

**解。** 以 $a=b,b^2$ 为两列、$b,b^2$ 为删除恒等后的两行，则差矩阵为
$$
 \begin{pmatrix}
 C-B&A-B\\
 A-C&B-C
 \end{pmatrix}.
$$
行列式为
$$
 -(B-C)^2-(A-B)(A-C)
 =-(A^2+B^2+C^2-AB-AC-BC).
$$
令 $\omega=e^{2\pi i/3}$，两个非平凡特征标在 $b$ 上的值为 $\omega,\omega^2$，故两个 Fourier 系数的乘积为
$$
 (A+B\omega+C\omega^2)(A+B\omega^2+C\omega)
 =A^2+B^2+C^2-AB-AC-BC
$$
（利用 $\omega+\omega^2=-1,\omega^3=1$）。因此差矩阵行列式恰相差一个负号，绝对值与引理吻合。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

**解。** 展开并交换有限求和，
$$
 \begin{aligned}
 \sum_{k=0}^{p-1}|T_\chi(k)|^2
 &=\sum_{a,b=1}^{p-1}\chi(a)\overline{\chi(b)}
                    \sum_{k=0}^{p-1}\zeta^{(a-b)k}\\
 &=p\sum_{a=1}^{p-1}|\chi(a)|^2=p(p-1).
 \end{aligned}
$$
内部几何和在 $a=b$ 时为 $p$，否则为零。另由 (75.5)，当 $k=0$ 时 $T_\chi(0)=0$；其他 $p-1$ 个 $k$ 的值模长都等于 $|\tau(\chi)|$，因为 $\chi(k)$ 是单位根。于是 $(p-1)|\tau(\chi)|^2=p(p-1)$，故 $|\tau(\chi)|^2=p>0$，Gauss 和必不为零。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

**解。** 因 $\chi(-1)=1$，模 $p$ 换元将 $T_\chi(-k)$ 变为 $\overline{\chi(-1)}T_\chi(k)=T_\chi(k)$。所以余弦的两个指数和取平均后仍等于同一个 Gauss 加权和，使得 (75.7) 可与 $L(1,\bar\chi)$ 匹配。对于奇特征标，由 $g(p-a)=g(a)$、$\chi(p-a)=-\chi(a)$，每对正负指数的贡献相消，故
$$
 \sum_{a=1}^{p-1}\chi(a)g(a)=0 .
$$
这些奇特征标并不是 $U(p)/\{\pm1\}$ 的特征标，因为它们在被取商的二阶子群上非平凡。完全实子域的嵌入由正负配对后的群编号，所以其对数 Fourier 分解只使用偶特征标，不能额外包含这些恒为零的奇 Fourier 系数，否则会错误地得出对数行列式为零。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

**解。** 非平凡特征标在完整模 $p$ 单位群上的和为零，且在模 $p$ 的非单位处取零。因此其作为整数函数每个长度 $p$ 的周期和均为零。任意部分和可以分解成完整周期与一个长度小于 $p$ 的剩余段，故绝对值不超过 $p-1$。对实数 $u\ge1$，从某个索引 $M$ 开始的部分和同样有统一界（至多两个前缀界之和）。用离散部分求和，对单调趋于零的权重 $k^{-u}$，可把该尾和绝对值控制在 $2(p-1)M^{-u}$ 乘一个固定常数以下，因而为 $O(1/M)$，常数与 $u\ge1$ 无关。有限的前 $M-1$ 项在 $u\downarrow1$ 时连续趋于原值，远端尾和则可通过增大 $M$ 一致地缩小。因此 $\lim_{u\downarrow1}L(u,\chi)=\sum_{k\ge1}\chi(k)/k=L(1,\chi)$。

</div>

## 第七十六章题解

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

**解。** $\Phi_5(\zeta)=1+\zeta+\zeta^2+\zeta^3+\zeta^4=0$。除以 $\zeta^2$ 并令 $\eta=\zeta+\zeta^{-1}$，得
$$
 (\zeta^2+\zeta^{-2})+(\zeta+\zeta^{-1})+1
 =(\eta^2-2)+\eta+1=0,
$$
即 $\eta^2+\eta-1=0$。由于 $\eta=2\cos(2\pi/5)>0$，故 $\eta=(-1+\sqrt5)/2$。奇数代表三对应的圆分单位为 $\epsilon_3=\zeta^{-1}(1+\zeta+\zeta^2)=1+\eta=(1+\sqrt5)/2$。该实二次域判别式五，Minkowski 类数界 $\sqrt5/2<2$，故类数一。由素数实圆分单位指数公式，$\langle-1,\epsilon_3\rangle$ 在整个单位群中的指数为一，故 $\epsilon_3$ 生成全部自由单位部分。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

**解。** 由 (76.8)，候选单位对数行列式满足 $R_{\mathrm{cyc}}=h_F R_F$。给定 $R_{\mathrm{cyc}}=A$ 且 $h_F=3$，真实调节子为
$$
 R_F=A/3.
$$
圆分单位子群的指数恰为三，所以它是全单位群的真子群，并没有生成全部自由单位。不过 $A>0$ 确保这些单位的对数向量线性无关，其自由秩已与全单位群相同；缺失只体现在有限指数上。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

**解。** $p=7$ 的最大实子域次数三且判别式 $7^2$。Minkowski 界为 $3!7/3^3=14/9<2$，故类数一。令 $\zeta=\zeta_7$，奇数代表三、五给出
$$
 \epsilon_3=\zeta^{-1}(1+\zeta+\zeta^2),\quad
 \epsilon_5=\zeta^{-2}(1+\zeta+\zeta^2+\zeta^3+\zeta^4).
$$
由指数公式，它们是一组基本单位。偶特征标群为三阶，其两个非平凡特征标 $\chi,\bar\chi$ 互相共轭，故根据 (76.5)
$$
 L(1,\chi)L(1,\bar\chi)=\frac{4R_F}{7},
 \qquad
 R_F=\frac74|L(1,\chi)|^2.
$$
最后一步利用实轴极限仍保持共轭关系。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

**解。** 最大实子域次数五，判别式 $11^4$，故 Minkowski 界 $120\cdot121/3125$ 介于四和五之间。类群由范数二、三、四的素理想类生成。这些范数只有可能位于有理素数二（次数一或二）及三（次数一）上方，故只需查看二、三的分解。对于二，$2^5=32\equiv-1\pmod{11}$，而二本身不等于正负一；因商群 $U(11)/\{\pm1\}$ 的阶为素数五，二的商群阶必为五。对于三，$3^5\equiv1\pmod{11}$，同样三不等于正负一，所以商群阶也为五。于是两素数都保持为剩余次数五的单一素理想，其范数为 $2^5,3^5$，均大于四。故没有范数二、三、四的素理想，所有类都平凡，类数一。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

**解。** 非平凡偶特征标的所有 $L(1,\chi)$ 都是有限值。若其中一个等于零，则有限乘积也为零；根据 (76.3)，这意味着 $\lim_{u\downarrow1}(u-1)\zeta_F(u)=0$。然而解析类数极限 (76.4) 给出同一量
$$
 2^{h-1}h_F R_F/p^{(h-1)/2}>0,
$$
因为类数为正整数，而调节子 $R_F>0$ 已通过一般 Dirichlet 单位定理确定。这形成矛盾。整个反证只使用理想计数、一般单位定理以及全部偶 L 因子的分解，而不使用当前显式圆分单位的任何独立性假设。恰是非消失结论随后使 (75.9) 的候选对数行列式严格为正，从而证明圆分单位满秩。

</div>

## 第七十七章题解

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

**解。** 对 $k=2$，$g=\gcd(2,12)=2$、$m=6$。取模十二单位 $c=7$，有 $7\equiv1\pmod6$，而 $\chi_3(7)=1,\chi_4(7)=-1$，故 $\chi(7)=-1$。因为 $2(7-1)=12$，所以代换 $a\mapsto7a$ 不改变指数 $\zeta^{2a}$，却将特征标值乘负一，于是 $T_\chi(2)=-T_\chi(2)=0$。对 $k=3$，$g=3,m=4$。取 $c=5$，满足 $5\equiv1\pmod4$，且 $\chi_3(5)=-1,\chi_4(5)=1$，故 $\chi(5)=-1$。又 $3(5-1)=12$，同样代换给出 $T_\chi(3)=-T_\chi(3)=0$。这两个具体计算正体现原始性在非单位频率上的作用。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

**解。** $D=-24$ 对应 $d=-6$，分解为 $d=2\cdot3^\ast=2\cdot(-3)$，因此局部特征标是模八的 $\chi_2$ 与模三的 $\chi_3$ 的乘积。模二十四的单位类为 $1,5,7,11,13,17,19,23$。由模八、模三的符号表，正值集合为 $\{1,5,7,11\}$，负值集合为 $\{13,17,19,23\}$，故
$$
 S_D=(1+5+7+11)-(13+17+19+23)=24-72=-48.
$$
这里 $q=24,w_K=2$，所以 $h_K=|S_D|/24=2$。这与由 Minkowski 类数界和非主范数二理想所得的类数二完全一致。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

**解。** $D=-31$ 为实际基本判别式，原始导子为三十一。其原始二次特征标非平凡，而模三十一素数单位群的唯一非平凡二次特征标是 Legendre 符号，故两者相同。计算 $1,\ldots,15$ 的平方模三十一，得到非零平方集合
$$
 \{1,2,4,5,7,8,9,10,14,16,18,19,20,25,28\}.
$$
这些数和为一百八十六；全部非零余类和为 $30\cdot31/2=465$，故非平方集合的和为二百七十九。因此 $S_D=186-279=-93$。$w_K=2$，有限类数公式给出 $h_K=93/31=3$。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

**解。** 设 $S=\sum_{a=1}^{q-1}a\chi(a)$。模 $q$ 换元 $a\mapsto q-a$，由于偶性 $\chi(q-a)=\chi(a)$，有
$$
 S=\sum_{a=1}^{q-1}(q-a)\chi(a)
   =q\sum_{a=1}^{q-1}\chi(a)-S=-S.
$$
最后一步使用非平凡特征标全周期和为零。故 $2S=0$ 即 $S=0$。而虚二次类数有限和公式是在奇二次特征标情形下从正弦 Fourier 和得到的；实二次域的特征标为偶函数，正弦和自动消失，无法通过这个有限整数和计算类数。实二次情形还须将调节子纳入公式。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

**解。** 若 $D<-4$，虚二次域的单位根数 $w_K=2$，故 (77.9) 简化为 $h_K=|S_D|/q$。类数为正整数，因此 $q\mid |S_D|$、$|S_D|\ge q>0$，也即 $q\mid S_D$ 且 $S_D\ne0$。但 $D=-3,-4$ 的单位根数分别为六和四，公式的系数并非 $1/q$。实际上对应的有限和分别为负一和负二，既不被三、四整除，仍给出类数一。因此整除性结论依赖于单位根数恰为二，而不能包括两个例外判别式。

</div>

## 第七十八章题解

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

**解。** $D=13$ 为实际判别式，原始二次特征标为模十三的 Legendre 符号。非零平方集合由 $1^2,\ldots,6^2$ 模十三得到
$$
 \{1,3,4,9,10,12\},
$$
其余单位类 $\{2,5,6,7,8,11\}$ 为非平方。正负一配对后，正值代表可取一、三、四，负值代表可取二、五、六。令 $\zeta=\zeta_{13}$，所以
$$
 \beta_{13}=
 \frac{\prod_{a\in\{1,3,4\}}(2-\zeta^a-\zeta^{-a})}
      {\prod_{a\in\{2,5,6\}}(2-\zeta^a-\zeta^{-a})}.
$$
每个因子为 $|1-\zeta^a|^2>0$；由本章定理，此正元素是 $\mathbb Q(\sqrt{13})$ 的整数单位，且绝对对数由类数与基本单位确定。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

**解。** 原始二次特征标非平凡，故存在模 $q$ 单位 $b$ 使 $\chi(b)=-1$，对应二次域的非平凡共轭自同构。根据 (78.6)，$\sigma_b(\beta_D)=\beta_D^{-1}$，所以 $\operatorname{Norm}_{K/\mathbb Q}(\beta_D)=\beta_D\beta_D^{-1}=1$。又对数 Fourier 公式与类数极限给出
$$
 |\log\beta_D|=\sqrt q L(1,\chi_D)
               =2h_K\log\epsilon>0,
$$
因为 $h_K\ge1$、$\epsilon>1$。于是 $\log\beta_D\ne0$，$\beta_D\ne1$。这里已经证明 $\beta_D$ 为实际整数单位；范数的计算不能反过来单凭范数一就忽略整数性的证明。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

**解。** 模八的实二次特征标 $\chi_2$ 在一、七处为正一，在三、五处为负一。设 $\zeta=\zeta_8$，则
$$
 \begin{aligned}
 \beta_8
 &=\frac{(1-\zeta)(1-\zeta^{-1})}
         {(1-\zeta^3)(1-\zeta^{-3})}\\
 &=\frac{2-\sqrt2}{2+\sqrt2}
 =(1+\sqrt2)^{-2}.
 \end{aligned}
$$
已知 $\mathbb Q(\sqrt2)$ 的基本单位是 $\epsilon=1+\sqrt2$，类数一；自由单位群为 $\mathcal O_K^\times/\{\pm1\}\simeq\mathbb Z$，$\beta_8$ 对应指数负二，所以它生成的子群在自由单位群中的指数为二，即 $2h_K$。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

**解。** 根据实二次圆分单位幂公式，$2h_K=6$，因此 $\beta_D$ 只能为 $\epsilon^6$ 或 $\epsilon^{-6}$。由于 $\operatorname{Norm}(\epsilon)=-1$，
$$
 \operatorname{Norm}(\epsilon^{\pm6})=(-1)^{\pm6}=1.
$$
自由单位群的整数指数坐标中，这个单位对应正六或负六，生成 $6\mathbb Z$，所以指数为六，即 $2h_K$。若把单位根负一也加入生成群，得到的全单位子群仍具有相同指数，因为已包含单位对数映射的整个核。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

**解。** 由给定表达，$|\log\beta_D|=10\log\epsilon$。公式 (78.9) 给出
$$
 h_K=\frac{10\log\epsilon}{2\log\epsilon}=5.
$$
进而由实二次解析类数公式，
$$
 L(1,\chi_D)=\frac{2h_K\log\epsilon}{\sqrt D}
             =\frac{10\log\epsilon}{\sqrt D}.
$$
指数十是在自由单位群中的生成子群指数，恰为 $2h_K$，而不是 $h_K$ 本身。这个因子二来自实二次类数公式中的两处实嵌入和单位根数二，已经在对数 Fourier 和与 L 值的配合中严格算出。

</div>

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

**解。** 若 $\alpha\ne-1$，取 $\gamma=1+\alpha$；因为 $\bar\alpha=\alpha^{-1}$，有 $\gamma/\bar\gamma=\alpha$。若 $\alpha=-1$，取 $\gamma=\sqrt d$。任意两个非零解 $\gamma_1,\gamma_2$ 均满足 $\gamma_1/\bar\gamma_1=\gamma_2/\bar\gamma_2$，交叉相乘并除以 $\gamma_2\bar\gamma_2$ 给出
$$
 \gamma_1/\gamma_2=\overline{\gamma_1/\gamma_2}.
$$
二次域中被共轭固定的元素恰为有理数，故它们之商为非零有理数。反过来用任一非零有理数乘一个解仍满足同一等式，所以这也是全部解。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

**解。** 对分裂素数 $p$，设 $J$ 的两个素理想指数均为 $a_p$，因为 $J=\bar J$。乘以 $(p^{-a_p})$ 可使两指数同时变零。对惰性素数 $q$，唯一素理想是 $(q)$，若其指数为 $b_q$，乘以 $(q^{-b_q})$ 消去该因子。对分歧素数 $r$，唯一素理想平方为 $(r)$。若指数为 $c_r=2h_r+e_r$，其中 $e_r\in\{0,1\}$，乘以 $(r^{-h_r})$ 便把它改为 $e_r$。因为分式理想只有有限个非零指数，这些调整的乘积
$$
 \left(\prod_p p^{-a_p}\prod_q q^{-b_q}\prod_r r^{-h_r}\right)
$$
为一个非零有理数的主分式理想，不改变类且不影响其他有理素数处的指数。负指数可同样做整数除法。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

**解。** 分歧素数为 $2,3,7$，其中 $3,7$ 整除平方自由部分 $d=-21$，二不整除。因此
$$
 G[2]\cong(\mathbb Z/2)^2,\qquad
 [\mathfrak p_3][\mathfrak p_7]=1
$$
为三生成元唯一非零二元关系：它来自 $(\sqrt{-21})=\mathfrak p_3\mathfrak p_7$。二的素理想与三的类独立。枚举 $1\le a\le\sqrt{84/3}<6$，$b$ 为偶数且 $|b|\le a$，$c=(b^2+84)/(4a)$ 为整数且 $c\ge a$。当 $a=1$ 时得到 $(1,0,21)$；$a=2$ 时只取 $b=2$，得 $(2,2,11)$；$a=3$ 时只取 $b=0$，得 $(3,0,7)$；$a=4$ 时均非整数；$a=5$ 时 $b=\pm4$ 给 $c=5$，边界规范只取 $(5,4,5)$。这四个型都本原且约化，故 $h_K=4$。又 $|G[2]|=4$，所以 $G=G[2]$ 即 Klein 四元群。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

**解。** 因 $D=-56$，$a\le\sqrt{56/3}<5$，且 $b$ 必为偶数。$a=1$ 只给 $b=0,c=14$；$a=2$ 时 $b=0,c=7$，而 $b=\pm2$ 不给整数 $c$；$a=3$ 时 $b=\pm2,c=5$，而 $b=0$ 不给整数；$a=4$ 时 $b=0,\pm2,\pm4$ 都不合整性。故四个约化型恰为 $(1,0,14),(2,0,7),(3,\pm2,5)$，类数为四。$t=2$，由 (79.5) 二阶部分阶二，排除 $\mathbb Z/2\times\mathbb Z/2$，只能为 $\mathbb Z/4$。若 $g$ 生成类群，唯一非平凡的二阶类是 $g^2$，已属于平方子群，因此其在 $G/G^2$ 中的像为单位类。这也明确区分固定子群与最大二元商。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

**解。** 因 $t=4$，$G[2]$ 为三维二元空间。类数 $24=2^3\cdot3$ 意味二初级部分有八个元素，而全部八个都被二消去。因此二初级部分只能为 $(\mathbb Z/2)^3$，奇部分阶三只能为 $\mathbb Z/3$，所以
$$
 G\cong(\mathbb Z/2)^3\times\mathbb Z/3.
$$
类数 $48=2^4\cdot3$ 时二初级部分阶十六。有限阿贝尔二群分解成阶 $2^{a_i}$ 的循环群，每个循环群恰贡献一个独立二阶因素，故恰有三个因子。三个正整数 $a_i$ 和为四，只可能为 $2,1,1$，所以群结构仍唯一，即 $\mathbb Z/4\times(\mathbb Z/2)^2\times\mathbb Z/3$。相比第一种情况，现在有非二阶的二初级元素。这里只列出根据给定类数及二秩必然的抽象群结构，并不反向主张任意四分歧判别式都具有这些类数。

</div>

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

**解。** 逐个算平方自由部分 $d=D/4$ 及奇素数的 $p^*$，得
$$
 \begin{array}{c|c|c|c}
 D&d&\text{素判别式乘积}&\text{偶特征}\\\hline
 -20&-5&(-4)\cdot5&\chi_{-4}\\
 -24&-6&8\cdot(-3)&\chi_8\\
 -40&-10&(-8)\cdot5&\chi_{-8}\\
 -56&-14&8\cdot(-7)&\chi_8\\
 -84&-21&(-4)(-3)(-7)&\chi_{-4}
 \end{array}
$$
前四个判别式各有两个不同素因子，由定理 (80.9) 平方商的大小均为二；最后一个有三个，故平方商大小为四。偶因子取正或负并不由 $D$ 自身的正负简单决定，而与平方自由部分 $d$ 的模八或模四余数有关。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

**解。** $\alpha$ 与二的分歧素理想互素当且仅当 $N\alpha=x^2-dy^2$ 为奇数。因 $d$ 为偶数，$x$ 必为奇数，$x^2\equiv1\pmod8$。$y$ 偶数时 $dy^2\equiv0\pmod8$，$y$ 奇数时 $dy^2\equiv d\pmod8$。若 $d\equiv2\pmod8$，范数的余数因此为 $1$ 或 $7$。补充律 $\chi_8(N)=(-1)^{(N^2-1)/8}$ 在这两个奇剩余类上的值都是一。若 $d\equiv6\pmod8$，范数为 $1$ 或 $3$ 模八，此时偶素判别式为 $-8$，而 $\chi_{-8}=\chi_{-4}\chi_8$ 在余数 $1,3$ 上都为一。不能把 $\chi_8$ 直接沿用到后一种情形，例如余数三被 $\chi_8$ 送为负号。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

**解。** 四个约化型为 $(1,0,14),(2,0,7),(3,2,5),(3,-2,5)$。分别选表示值 $1,9,3,3$，第二个型在 $(1,1)$ 取值九，这些整数均与 $56$ 互素。按因子顺序 $8,-7$，$\chi_8$ 在 $1,9$ 上为正，在 $3$ 上为负；$\chi_{-7}(n)=(n/7)$，余数 $1,2$ 为平方，余数三不为平方，故符号表为
$$
 (+,+),\quad(+,+),\quad(-,-),\quad(-,-).
$$
因此主类和第二个型的类是平方类，其余两个不是。上一章证明类群为四阶循环群；平方子群恰为两个类，其中第二类必是唯一非单位二阶类。两个非平方类必均为四阶生成元，互为逆类。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

**解。** 对每个前 $u$ 位已指定符号的模式，后 $t-u$ 位共有 $2^{t-u}$ 种补法，而且各个完整符号模式对应的素数集合两两不交。因此将 (80.8) 对这些补法有限求和，得到
$$
 \sum_{\substack{p\nmid D\\\chi_i(p)=e_i,\ 1\le i\le u}}p^{-s}
 =2^{-u}\log\zeta(s)+O(1)
 \qquad(s\downarrow1).
$$
等价地，也可把 (80.6) 的乘积直接限在这 $u$ 个特征。它证明的是 Dirichlet 加权密度 $2^{-u}$，因为全部素数的相应加权和除以 $\log\zeta(s)$ 趋于一。但这并未控制按 $p\le X$ 计数的局部误差；Abel 型加权平均可以平滑掉不同尺度的偏差，没有独立的 Tauberian 或素数分布估计，不能只据此断言自然密度或素数计数渐近。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

**解。** $t=3$ 时 $|G[2]|=|G/G^2|=4$。由 $|G|=8$ 知平方子群 $G^2$ 的阶为二。属符号映射的核就是 $G^2$，所以每个纤维都是这个核的陪集，恰含两个理想类。类群为八阶阿贝尔二群，二阶部分二秩为二，故两个循环因子指数之和为三，只能为 $\mathbb Z/4\times\mathbb Z/2$。若 $g$ 为四阶生成元，$g^2$ 是非主类但当然是平方类，所以它与主类共同构成全正号属。这里全正号测试的是是否为平方，而非类是否平凡。

</div>

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

**解。** 奇数阶循环因子上的平方同态为自同构，故不贡献 $G[2]$ 或 $G^2/G^4$。对于阶 $2^a$ 的循环因子，$G^2/G^4$ 在 $a=1$ 时平凡，在 $a\ge2$ 时为二阶。该因子的唯一非平凡二阶元素是生成元的 $2^{a-1}$ 次幂，恰当 $a\ge2$ 时属于平方子群。对所有因子求直积，$G[2]\cap G^2$ 和 $G^2/G^4$ 因此有同样的维数，即指数 $a\ge2$ 的因子数。例子是 $\mathbb Z/4$ 与 $\mathbb Z/8$，二秩和四秩均为一，但按 $r_8(G)=\dim_{\mathbb F_2}(G^4/G^8)$，前者八秩为零、后者为一。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

**解。** 非对角符号为 $\chi_8(3)=-1,\chi_8(5)=-1$；$\chi_{-3}(2)=-1,\chi_{-3}(5)=-1$；$\chi_5(2)=-1,\chi_5(3)=-1$。每列已有两个负号，故对角元在二元编码下为零。得到
$$
 R=\begin{pmatrix}0&1&1\\1&0&1\\1&1&0\end{pmatrix}.
$$
三行和为零而第一、第二行独立，故秩为二，四秩为 $3-1-2=0$。这里 $d=-30$，三个分歧素数 $2,3,5$ 都整除 $d$，故唯一关系向量为 $(1,1,1)$。核恰由该向量张成，与 (81.7) 一致。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

**解。** $2,7,23$ 是分歧素数。对 $-4$，七和二十三均模四余三，非对角符号皆负；对 $-7$，二模七为平方，二十三模七为二也是平方，符号皆正；对 $-23$，二为平方（补充律），七为非平方（可列出模二十三非零平方为 $1,2,3,4,6,8,9,12,13,16,18$）。按列和为零补齐后，
$$
 R=\begin{pmatrix}0&1&1\\0&0&0\\0&1&1\end{pmatrix}.
$$
它的秩为一，核为 $\{(x,y,y):x,y\in\mathbb F_2\}$。平方自由部分 $d=-161$ 的素因子为七和二十三，所以关系向量 $s=(0,1,1)$。模掉它，核商由 $(1,0,0)$ 生成且维数一，表示二上分歧素理想的类是非平凡的平方二阶元素。二秩二、四秩一、类数十六说明二初级部分恰有两个循环因子且其中一个阶二，另一个阶至少四；指数之和四，故另一个阶八。类数没有奇因子，因此 $G\cong\mathbb Z/2\times\mathbb Z/8$。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

**解。** 设二初级循环因子阶为 $2^{a_i}$，其中 $a_i\ge1$，恰有 $r_4$ 个指数至少为二，总因子数 $r_2$。因此
$$
 v_2(h_K)=\sum_i a_i\ge(r_2-r_4)+2r_4=r_2+r_4.
$$
若二秩三、四秩二，总共有三个正指数，其中一个为一，另两个至少二。若总和五，另两个的和为四，只能均为二，故二初级部分为 $\mathbb Z/2\times(\mathbb Z/4)^2$。若总和七，另两个和为六，按非降顺序可能为 $(2,4)$ 或 $(3,3)$，因而可能指数列仅 $(1,2,4)$、$(1,3,3)$。这里给出的是群论约束下所有可能结构，不主张已经构造出实现它们的具体判别式。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

**解。** 对 $D=-56=8(-7)$，$\chi_8(7)=1$ 且 $\chi_{-7}(2)=(2/7)=1$。对 $D=-95=5(-19)$，$\chi_5(19)=(19/5)=(4/5)=1$、$\chi_{-19}(5)=(5/19)=1$（$9^2\equiv5\bmod19$）。所以两矩阵均为零。对 $D=-95$，约化界给 $1\le a\le\sqrt{95/3}<6$，$b$ 为奇数且 $|b|\le a$，$c=(b^2+95)/(4a)$ 是整数并满足 $c\ge a$。逐项给出
$$
 (1,1,24),\quad(2,\pm1,12),\quad(3,\pm1,8),
 \quad(4,\pm1,6),\quad(5,5,6).
$$
对 $a=3$ 的 $b=3$、$a=4$ 的 $|b|=3$、$a=5$ 的 $|b|=1,3$，$c$ 均不为整数；$b=-a$ 被边界条件排除。八个型均本原且约化，故类数八。由于只有两个分歧素数，二秩一，类群只能为八阶循环群，八秩为一。$D=-56$ 类群四阶循环，八秩为零。因此相同的矩阵四秩并不能识别八秩。

</div>

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

**解。** $D=-23\equiv1\pmod8$，故二分裂。约化界 $a\le\sqrt{23/3}<3$，$b$ 为奇数。$a=1$ 时得 $(1,1,6)$，$a=2$ 时得 $(2,\pm1,3)$，已穷尽，故类数三。整数环范数为 $x^2+xy+6y^2$。若指数一，则 $4\cdot2<23$ 强迫 $y=0$，无整数 $x$ 使 $x^2=2$。指数三时 $x=y=1$ 给 $1+1+6=8=2^3$，本原（两个坐标均奇）。所以二上素理想的类阶恰三，并生成全类群。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

**解。** $D=-39\equiv1\pmod8$，故二分裂。范数为 $x^2+xy+10y^2$。候选指数为一、二、四；前两个指数 $4\cdot2^n\le16<39$，故 $y=0$，指数一无解，指数二只有 $x=\pm2$ 而不本原。指数四时取 $x=2,y=1$，得 $4+2+10=16=2^4$。坐标 $y$ 为奇数，因此本原。元素 $2+\omega$ 的主理想恰为二上两个素理想之一的四次幂；若指定的是另一素理想则取共轭。因此类阶恰四。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

**解。** $5\nmid84$，$D=-84\equiv1\pmod5$，所以五分裂。整数环为 $\mathbb Z[\sqrt{-21}]$，范数为 $x^2+21y^2$。指数一时 $5<21$，故 $y=0$，$x^2=5$ 无整数解。指数二时 $x=2,y=1$ 给 $4+21=25=5^2$，本原。这说明类阶恰二。类数四只保证阶整除四；事实上此判别式的二秩为二，其类群为 Klein 四元群，内部根本没有四阶元素。范数检验同时确定了此素理想类并非主类。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

**解。** 设阶为 $o$。由 (82.3)，$P(18)$ 真推出 $o\mid18$。若 $v_2(o)=0$，则 $o\mid9$，与 $P(9)$ 假矛盾，故 $v_2(o)=1$。若 $v_3(o)<2$，则 $o\mid6$，与 $P(6)$ 假矛盾，故 $v_3(o)=2$。因此 $o=2\cdot9=18$；二初级阶二，奇初级阶九。以类数七十二为初始指数时，也可把这些测试解释为先从七十二缩至十八，再证明不能继续削去任何一个素因子。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

**解。** 两个分歧素因子意味着二秩一，由有限阿贝尔群基本定理，二初级部分为阶 $2^a$ 的循环群。对任一 $q$ 上的素理想，其属特征等于 $\chi_i(q)$；若有负号，依 (80.9) 它的类不是平方类。奇初级部分平方同态为自同构，所以不为平方完全由二初级分量决定。对循环二群的一个生成元 $g$，不为平方的分量形如 $g^j$ 且 $j$ 为奇数，其阶恰是 $2^a$。于是原类阶为 $2^a v$、$v\mid u$，其中 $v$ 为奇初级阶。对 $w\mid u$，由 (82.3)，$P(2^a w)$ 成立当且仅当 $2^a v\mid 2^a w$，即 $v\mid w$。因此初始 $w=u$，依次尝试删除素因子，只保留使测试仍为真的删法，最终不可再删的 $w$ 就是 $v$。

</div>

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

**练习 83.1 解。** 因 $12=4\cdot3$ 且两因子互素，乘法性给 $c_{12}=c_4c_3$。由 (83.3)，$c_4(n)$ 在 $n\equiv0,1,2,3\pmod4$ 时分别为 $2,0,-2,0$；$c_3(n)$ 在 $3\mid n$ 时为二，否则为负一。按 $n=0,\ldots,11$ 相乘，所得依次为
$$
 4,\ 0,\ 2,\ 0,\ -2,\ 0,\ -4,\ 0,\ -2,\ 0,\ 2,\ 0.
$$
非零值之和为 $4+2-2-4-2+2=0$，平均为零。其平方和为 $2\cdot16+4\cdot4=48$，除以十二得四，恰为 $\varphi(12)$。

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

**练习 83.2 解。** 对素数幂 $q=p^k$，写 $g=p^j$，$0\le j\le k$。当 $j=k$ 时，右端为 $\varphi(p^k)$；当 $j=k-1$ 时，右端为 $-\varphi(p^k)/\varphi(p)=-p^{k-1}$；当 $j\le k-2$ 时，莫比乌斯因子为零。三支正好对应 (83.3)。对一般 $q$，不同素数幂的系数可相乘，因为 $c_q(n)$ 对分母可乘，而 $\mu$、$\varphi$ 也都在互素因子上可乘，后者可直接用中国剩余定理分解既约剩余类。$n=0$ 时 $g=q$，得到 $c_q(0)=\varphi(q)$；$q=1$ 时 $g=1$，两边均为一。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

**练习 83.3 解。** $q=1$ 时数列常为一，最小正周期为一。若 $q>1$，频率 $1/q$ 出现在 $c_q(n)$ 中。设 $T\ge1$ 为周期，则
$$
 0=c_q(n+T)-c_q(n)
 =\sum_{\substack{0\le a<q\\(a,q)=1}}
    \bigl(e(aT/q)-1\bigr)e(an/q) .
$$
两边乘 $e(-n/q)$，在 $0\le n<q$ 平均。由有限几何级数，分子 $a=1$ 的项留下，其余均为零。因此 $e(T/q)-1=0$，即 $q\mid T$。而 $q$ 本身是周期，故它确实最小。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

**练习 83.4 解。** 展开内积后，分母 $q,r$ 的两项频率若不相同，就被模 $L$ 的有限几何和消去。故 $q\ne r$ 时为零。同分母时，只保留相同分子 $a$；其相位的乘积为 $e(-au/q)e(av/q)=e(a(v-u)/q)$。对所有既约分子求和，得到 $c_q(v-u)$。特例为 $c_6(2)=c_2(2)c_3(2)=1\cdot(-1)=-1$，所以这两个平移虽然分属不同的起点，却不正交。正交性首先区分的是不同既约分母。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

**练习 83.5 解。** 对 $c_q(m)c_r(n-m)$ 的频率项，提取不含 $m$ 的 $e(bn/r)$，再对 $m$ 平均，剩下的指数为 $e(m(a/q-b/r))$。由于 $q,r\mid L$，平均在 $a/q=b/r$ 时为一，其余为零。不同分母没有相等的既约频率，同分母的留项为 $\sum_b e(bn/q)=c_q(n)$，此处 $b$ 遍历模 $q$ 的既约分子。

由 (83.2)，$\mathbf 1_{2\mid n}=(c_1(n)+c_2(n))/2$、$\mathbf 1_{3\mid n}=(c_1(n)+c_3(n))/3$，因此卷积只剩 $c_1/6=1/6$。也可以直接数：约束是 $m\equiv0\pmod2$、$m\equiv n\pmod3$，模六的类中恰有一个解。归一化因子为 $1/6$，故任意 $n$ 都得该常数。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

**练习 84.1 解。** 只可能出现分母 $1,2,3,6$。由 (84.1)，系数依次为 $1+2/2-3/6=3/2$、$2/2-3/6=1/2$、$-3/6=-1/2$、$-3/6=-1/2$，故
$$
 f=\tfrac32 c_1+\tfrac12 c_2-\tfrac12 c_3-\tfrac12 c_6.
$$
对 $n=1,2,3,6$，$\bigl(c_2(n),c_3(n),c_6(n)\bigr)$ 分别为 $(-1,-1,1)$、$(1,-1,-1)$、$(-1,2,-2)$ 和 $(1,2,2)$。代入得到 $1,3,1,0$，分别等于因子权重和 $1$、$1+2$、$1$、$1+2-3$。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

**练习 84.2 解。** 在 (84.6) 取 $s=t-1>0$、$n=1$，利用 $\sigma_{-s}(1)=1$ 和 $c_q(1)=\mu(q)$，可得
$$
 \sum_{q\ge1}\frac{\mu(q)}{q^t}=\frac1{\zeta(t)}.
$$
再令左端为 $B$。由 $|\mu(q)|\le1$，$B$ 和 $\zeta(t)$ 都绝对收敛，其乘积可按乘积指标 $m$ 分组：
$$
 \zeta(t)B=\sum_{m\ge1}\frac{\sum_{q\mid m}\mu(q)}{m^t}=1.
$$
末式只保留 $m=1$，因为对 $m>1$，莫比乌斯的除数和是 $\prod_{p\mid m}(1-1)=0$。$\zeta(t)>0$，可以除去它，得到相同结论。

</div>

<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

**练习 84.3 解。** $s>1$ 时 $\sum_d |g(d)|=\zeta(s)<\infty$，定理 84.1 给一致收敛。若 $0<s\le1$，取 $n=M!$，则它的除数包含 $1$ 到 $M$，所以
$$
 \sigma_{-s}(M!)\ge\sum_{d=1}^{M}d^{-s}
 \ge\sum_{d=1}^{M}d^{-1}\longrightarrow\infty.
$$
然而 (84.6) 的任意有限部分和在 $n$ 上有界，因为每个 $c_q$ 的绝对值不超过 $\varphi(q)$。一致收敛时，只需取一个与极限处处相差小于一的部分和，极限也必须有界，矛盾。逐点收敛的上界 (84.2) 可以随 $n$ 增长；平均的尾项上界控制的是倍数所占比例，并不要求每个点的函数值有共同上界，故两者与此反例一致。

</div>

<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

**练习 84.4 解。** 取 $g(m)=\mu(d)$ 当 $m=d^2$，其余为零。若某个素数平方整除 $n$，$\sum_{d^2\mid n}\mu(d)$ 中相应素数带来的局部因子为 $1-1=0$；若无，只有 $d=1$ 一项，所以除数和正是 $\mu(n)^2$。条件 (84.3) 的左端为
$$
 \sum_{d\ge1}\frac{|\mu(d)|\tau(d^2)}{d^2}
 =\prod_p(1+3/p^2)<\infty.
$$
因为只有平方自由的 $d$ 有贡献，$\tau(d^2)=3^{\#\{p:p\mid d\}}$；有限素数乘积展开后单调趋向左侧总和，且所有部分积都被 $\exp(3\sum_p p^{-2})$ 控制。

现有 $a_q=\sum_{q\mid d^2}\mu(d)/d^2$。若存在 $p^3\mid q$，所有可能的 $d$ 均含平方因子，故 $a_q=0$。否则令 $R=\prod_{p\mid q}p$（$q=1$ 时空积为一）；$q\mid d^2$ 等价于 $R\mid d$。写 $d=Rm$，有贡献的 $m$ 与 $R$ 互素，故
$$
 a_q=\frac{\mu(R)}{R^2}\sum_{(m,R)=1}\frac{\mu(m)}{m^2}
 =\frac{\mu(R)}{R^2\zeta(2)}
   \prod_{p\mid R}(1-p^{-2})^{-1}.
$$
第二步用绝对收敛展开出 $p\nmid R$ 的素因子乘积，并用第 84.2 题的倒数恒等式；被移去的有限因子都非零。于是 $a_1=1/\zeta(2)$，$a_2=a_4=-1/(3\zeta(2))$，$a_8=0$。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

**练习 84.5 解。** 先固定一个除数 $d$。当 $d\mid n+h$ 时写 $n=dm-h$，其中 $\lfloor h/d\rfloor<m\le\lfloor(N+h)/d\rfloor$。若 $r\mid d$，则 $c_r(dm-h)=c_r(-h)=c_r(h)$，平均的极限为 $c_r(h)/d$。若 $r\nmid d$，则展开 $c_r$ 后，每个既约频率都以 $e(ad/r)\ne1$ 为公比。它在这个连续的 $m$ 区间上的几何和有固定上界，故除以 $N$ 后趋零。

平移后，长度为 $N$ 的区间端点可以恰好包住额外的一个倍数，例如 $N=1,h=1,d=2$ 时计数为一而 $N/d=1/2$。不过任一这样的倍数都在 $1,\ldots,N+h$ 中，所以计数最多为 $(N+h)/d\le(1+h)N/d$。结合 $|c_r(n)|\le\varphi(r)$，截断在 $d\le D$ 后产生的平均误差至多为
$$
 (1+h)\varphi(r)\sum_{d>D}d^{-(1+s)},
$$
一致趋零。先取有限截断平均，再取 $D\to\infty$，所求极限是
$$
 c_r(h)\sum_{r\mid d}d^{-(1+s)}
 =\frac{c_r(h)\zeta(1+s)}{r^{1+s}}.
$$
当 $h=0$ 时 $c_r(0)=\varphi(r)$，确实回到 (84.6)。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

**练习 85.1 解。** 取 $h=4$。由 $n=6u$，第二条件为 $6u\equiv-4\equiv6\pmod{10}$，等价于 $3u\equiv3\pmod5$，故 $u\equiv1\pmod5$。所以 $n\equiv6\pmod{30}$，在前一百个正整数中为 $6,36,66,96$，共四个。若 $h=3$，则 $\gcd(6,10)=2$ 不整除三，联立不相容。取 $h=4$ 时，共现密度是 $1/30$，而两条密度的乘积为 $(1/6)(1/10)=1/60$，恰少了一半，因为联立的模数取最小公倍数而非原模数的乘积。

</div>

<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

**练习 85.2 解。** 当 $d,e>D$ 时，$d^{-s/2}e^{-s/2}\le D^{-s}$。从 $d^{-s}e^{-s}$ 抽出这部分，余下的无条件双重和是 $B_{s/2}(0)$。由 (85.3)，
$$
 B_s(D)\le D^{-s}B_{s/2}(0)
 \le D^{-s}\zeta(1+s)\zeta(1+s/2)^2 .
$$
所以对每个固定整数 $h\ge0$，(85.4) 开平方即得
$$
 \left(\frac1N\sum_{n\le N}|R_{s,D}(n+h)|^2\right)^{1/2}
 \le \sqrt{(1+h)\zeta(1+s)}\,\zeta(1+s/2)D^{-s/2}.
$$
右边不含 $N$，故对所有 $N\ge1$ 同时成立。

</div>

<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

**练习 85.3 解。** $\sigma_{-3}(2)=1+2^{-3}=9/8$，而正文的积分估计给 $\zeta(4)\le53/48<9/8$。由 (85.5) 因此有 $C_{1,1}(2)=\zeta(2)^2(9/8)/\zeta(4)>\zeta(2)^2$。不平移时，展开中心平方；其第一项平均趋于 $C_{1,1}(0)$，交叉项平均趋于 $-2\zeta(2)^2$，常数项为 $\zeta(2)^2$。故长期方差为
$$
 \zeta(2)^2\left(\frac{\zeta(3)}{\zeta(4)}-1\right)>0 .
$$
严格不等式来自 $n^{-3}>n^{-4}$ 对 $n\ge2$ 成立，故 $\zeta(3)>\zeta(4)$。

</div>

<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

**练习 85.4 解。** 令 $u=1+s+t$。对 $h\ge1$，(85.5) 表明所平均的数列等于 $\sigma_{-u}(h)$ 乘常数 $\zeta(1+s)\zeta(1+t)/\zeta(2+s+t)$。由 (84.6) 的 $r=1$ 情形，$\sigma_{-u}$ 的平均为 $\zeta(1+u)=\zeta(2+s+t)$，恰与分母抵消。或者直接计数：前 $H$ 项平均为 $\sum_{g\le H}g^{-u}\lfloor H/g\rfloor/H$，各项趋向 $g^{-u-1}$，且不超过该项，因而可取极限。

$s,t>0$ 用于第 85 章定理的均方尾项和各 Dirichlet 级数收敛；仅就最后的平均而言，$u>0$ 已使 $\sum_g g^{-u-1}$ 收敛。这里不能因最后一步只需较弱条件，就自动推广原来相关式的成立范围。

</div>

<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

**练习 85.5 解。** 把 (83.2) 展开后，令 $q=dm$，得到各项 $\mu(m)d^{1-z}m^{-z}$，其中 $d\mid h$。若 $h=0$，仍有绝对上界
$$
 \sum_{d,m\ge1}d^{1-z}m^{-z}=\zeta(z-1)\zeta(z)<\infty
$$
（$h\ge1$ 只删去一些 $d$），所以可交换求和。结合第 84.2 题，
$$
 \sum_{q\ge1}\frac{c_q(h)}{q^z}
 =\frac1{\zeta(z)}\sum_{d\mid h}d^{1-z}.
$$
对 $h=0$，右边除数和是对全体正整数求和，等于 $\zeta(z-1)$。取 $z=2+s+t$，与 (85.5) 比较得
$$
 C_{s,t}(h)=\zeta(1+s)\zeta(1+t)\sum_{q\ge1}\frac{c_q(h)}{q^{2+s+t}}
 \qquad(h\ge0).
$$

</div>

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

**练习 86.1 解。** 平移量模四只取零、二，故 $\nu_2=2$。对 $p\ge3$，不同量之间的正差至多六，小于 $p^2\ge9$，不可能相等模 $p^2$，故 $\nu_p=4$。自然密度为
$$
 \tfrac12\prod_{p\ge3}(1-4/p^2)>0,
$$
正性由定理 86.1 得到。取 $n=1$，对应 $1,3,5,7$，都无平方因子。与之相比，四连组的 $\nu_2=4$，已穷尽模四，故没有任何合格起点。

</div>

<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

**练习 86.2 解。** 相对 $h=1$，$h=9$ 只有 $p=3$ 的两个禁位合并，其因子的比为 $(1-1/9)/(1-2/9)=8/7$。当 $h=36$ 时，二和三的素数平方均整除间距，分别贡献比值 $3/2$ 和 $8/7$，乘得 $12/7$。十八虽然还有素因子二，但四不整除十八，故只有九作为素数平方整除间距。这个集合与间距九的相同，由 (86.5) 两者密度相等。

</div>

<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

**练习 86.3 解。** 若存在 $p\mid m$、某个 $i$ 使 $a+h_i\equiv0\pmod{p^2}$，那么整条数列上的 $n+h_i$ 都被 $p^2$ 整除，相对密度为零。否则 $m$ 的素因子全部通过检查。令 $Y$ 至少包含所有这些素因子；模
$$
 L=m^2\prod_{\substack{p\le Y\\p\nmid m}}p^2
$$
时，已固定模 $m^2$ 的类。由中国剩余定理，每个附加模数 $p^2$ 的类可独立选择，所以在该类内通过有限检查的比例为 $\prod_{p\le Y,\ p\nmid m}(1-\nu_p/p^2)$。在 $1\le n\le N$ 中，该固定类的计数为 $N/m^2+O(1)$，因此固定 $Y$ 时相对频率收敛到这段有限积。与 (86.3) 一样，未检查的大素数导致的误计在全体整数中至多 $Nk(1+H)/Y$；当 $N$ 足够大时，除以固定类的计数得到误差至多 $2m^2k(1+H)/Y$。令 $Y\to\infty$，相对密度即为 $\prod_{p\nmid m}(1-\nu_p/p^2)$。

在例子中，$n\equiv1\pmod4$ 时 $n$ 和 $n+2$ 分别模四余一和三，都通过二的检查。对其余素数，间距二非零模 $p^2$，故所求相对密度为 $\prod_{p>2}(1-2/p^2)$。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

**练习 86.4 解。** 序列 $jd\bmod p^2$ 的最小正周期是 $T=p^2/\gcd(d,p^2)$，因为两个指标 $j,j'$ 的余数相同当且仅当 $p^2\mid(j-j')d$，即 $T\mid j-j'$。故前 $k$ 个指标给出 $\min(k,T)$ 个剩余类。若 $p\mid d$，则 $T\le p<p^2$，不能覆盖所有类；若 $p\nmid d$，则 $T=p^2$，恰在 $k\ge p^2$ 时覆盖全部。定理 86.1 因此给出题设充要条件。$k=9$ 时，需整除 $d$ 的素数只有二与三，最小正公差为六。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

**练习 86.5 解。** 模四和模九时，三个平移量都同余零，故在 $p=2,3$ 时 $\nu_p=1$。对 $p=5,7,11,13$，可能的正差只有三十六与七十二，都不被对应的 $25,49,121,169$ 整除，故 $\nu_p=3$。从而
$$
 P_{13}=\frac34\cdot\frac89\cdot\frac{22}{25}\cdot
 \frac{46}{49}\cdot\frac{118}{121}\cdot\frac{166}{169}.
$$
每个剩余因子不超过一；另一方面对每个有限剩余积有
$$
 \prod_{13<p\le Y}(1-\nu_p/p^2)
 \ge 1-\sum_{13<p\le Y}\frac{\nu_p}{p^2}
 \ge 1-3\sum_{m>13}m^{-2}
 \ge \frac{10}{13}.
$$
令 $Y\to\infty$ 再乘 $P_{13}$，即得所求两侧界。它只比较两个极限密度；有限起点区间还要承担未满周期的端点误差和大素数的有限计数误差，如 (86.4)，故不能将该比例直接用在任给的有限区间。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

**练习 87.1 解。** $-3=-7+4$、$-2=-7+5$，故 (87.1) 给
$$
 F(5;7,-3,-2)=-10-5+F(5;7,4,5).
$$
归约和的 $Y=\lfloor(4\cdot4+5)/7\rfloor=3$，由 (87.2) 得 $F(5;7,4,5)=15-F(3;4,7,5)$。后三项分别是 $1,3,4$，所以归约和为七，原和为 $-8$。直接在 $i=0,1,2,3,4$ 代入原式，五项依次为 $-1,-1,-2,-2,-2$，总和同为 $-8$。末项 $(-14)/7=-2$ 是整数，不能再向下减一。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

**练习 87.2 解。** 这里 $g=\gcd(8,12)=4$，斜线的矩形内格点为 $(3,2),(6,4),(9,6)$；端点 $(0,0),(12,8)$ 均不属于矩形点集。整个矩形有 $7\cdot 11=77$ 个点。因斜线内的三点在两边各计一次，(87.3) 的合计为八十；由 (87.4)，两边各四十。如果每边都改为严格不等式，就各去掉三点，分别得三十七，留下的三个斜线点恰补足七十七。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

**练习 87.3 解。** 写 $a=ga'$、$k=gq$，则 $\gcd(a',q)=1$。随 $i=0,\ldots,k-1$，每个模 $q$ 的余数先出现 $g$ 次；乘以 $a'$ 只是将它们排列一次。因此分数部分 $0,1/q,\ldots,(q-1)/q$ 各出现 $g$ 次。其平均和平均平方分别为
$$
 \frac1{q^2}\sum_{j=0}^{q-1}j=\frac{q-1}{2q},
 \qquad
 \frac1{q^3}\sum_{j=0}^{q-1}j^2
 =\frac{(q-1)(2q-1)}{6q^2}.
$$
$q=1$ 等价于 $k\mid a$；此时分数部分全为零，两个公式同样给零。即使 $a=0$，该项也已包含。

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

**练习 87.4 解。** 令 $q=m/g$，$b=gb'+r$，其中 $0\le r<g$。模 $m$ 时，$ai+b$ 的余数是 $r+g j$，$j$ 由 $(a/g)i+b'$ 模 $q$ 得到；范围是 $0\le j<q$。由于 $a/g$ 与 $q$ 互素，每个 $j$ 出现 $g$ 次（$q=1$ 时只有 $j=0$），所以各项分数部分之和为
$$
 \frac{g}{m}\sum_{j=0}^{q-1}(r+gj)=r+\frac{m-g}{2}.
$$
而未取整的各项之和为 $a(m-1)/2+b$。两者相减，
$$
 F(m;m,a,b)=\frac{a(m-1)}2+b-r-\frac{m-g}{2}.
$$
对 $m=10,a=6,b=-1$，$g=2,r=1$，得到 $27-1-1-4=21$。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

**练习 87.5 解。** 对整数 $j\ge0$，把指标写成 $i=jm+t$，其中 $0\le t<m$。对应项为 $aj+\lfloor(at+b)/m\rfloor$。每个完整块贡献 $maj+F(m;m,a,b)$；末块在 $j=\ell$ 处贡献 $a\ell r+F(r;m,a,b)$。因此
$$
 F(n;m,a,b)=\ell F(m;m,a,b)+am\frac{\ell(\ell-1)}2
             +a\ell r+F(r;m,a,b).
$$
例中 $23=4\cdot5+3$，由第 87.4 题，$F(5;5,3,1)=5$，而 $F(3;5,3,1)=0+0+1=1$。代入得到 $20+90+36+1=147$。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

**练习 88.1 解。** 对 $1\le x\le k-1$，锯齿值等于 $x/k-1/2$。直接展开平方并用一、二次幂和，有
$$
 s(1,k)=\frac{(k-1)(2k-1)}{6k}-\frac{k-1}{2}+\frac{k-1}{4}
       =\frac{(k-1)(k-2)}{12k}.
$$
$k=1$ 时该式为零，与空和相符。周期性和奇性给 $s(k-1,k)=s(-1,k)=-s(1,k)$。在互反律 (88.4) 取 $h=1$，因为 $s(k,1)=0$，右边为 $-1/4+(k+2/k)/12=(k-1)(k-2)/(12k)$，与直接计算相同。

</div>

<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

**练习 88.2 解。** $k=1$ 时两和都为空。若 $k>1$，由 $hh'\equiv1\pmod k$，$h$ 乘法将 $1,\ldots,k-1$ 作一个置换；设 $y$ 为 $hx$ 的非零余数，则 $x\equiv h'y\pmod k$。两个周期锯齿的乘积于是成为 $((h'y/k))((y/k))$。对 $y$ 求同样的和，得 $s(h',k)$。若 $h^2\equiv-1$，则 $h(-h)\equiv1$，可以取 $h'=-h$；奇性给 $s(h,k)=s(-h,k)=-s(h,k)$，故为零。因 $5^2=25\equiv-1\pmod{13}$，所以 $s(5,13)=0$。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

**练习 88.3 解。** 周期性给 $s(12,5)=s(2,5)$。因 $2^2\equiv-1\pmod5$，第 88.2 题说明 $s(2,5)=0$。所以 (88.4) 对 $(h,k)=(5,12)$ 直接给
$$
 s(5,12)=-\frac14+\frac1{12}\left(\frac5{12}+\frac{12}5+\frac1{60}\right)
 =-\frac14+\frac{170}{720}=-\frac1{72}.
$$
关键的消去发生在分母五，而不是直接对模十二的余数作平方判定。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

**练习 88.4 解。** 令实向量 $v$ 的第 $x$ 个分量是 $((x/k))$，$1\le x\le k-1$，令 $w_x=((hx/k))$。互素说明 $w$ 是 $v$ 的排列，所以二者的平方范数均为 $s(1,k)$。Cauchy–Schwarz 给 $|\langle v,w\rangle|\le s(1,k)$。当 $k\ge3$，$v_1=1/k-1/2\ne0$，等号要求 $w=v$ 或 $w=-v$，因为两范数相同。非零余数 $j$ 的锯齿值 $j/k-1/2$ 随 $j$ 严格递增；比较第一分量，$w=v$ 强迫 $h\equiv1\pmod k$，$w=-v$ 强迫 $h\equiv k-1\pmod k$。这两种余数分别由周期性与奇性确实取到等号。$k=1$ 的和为空，$k=2$ 的唯一非零余数对应锯齿 $((1/2))=0$，故两种情形的所有允许和均为零。

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

**练习 88.5 解。** 写 $h=ga,k=gb$。模 $b$ 余零的正指标 $x$ 满足 $hx/k=ax/b\in\mathbb Z$，积为零。若余 $1\le r<b$，指标写成 $x=bj+r$，$0\le j<g$；第二个锯齿值恒为 $((ar/b))$。第一个锯齿值没有遇到整数断点，且
$$
 \sum_{j=0}^{g-1}\left(\frac{j+r/b}{g}-\frac12\right)=\frac rb-\frac12.
$$
将各组相加即得 $s(a,b)$，若 $b=1$ 则诸组皆无贡献，也成立。现在 $a,b$ 互素，用 (88.4) 并代回得
$$
 s(h,k)+s(k,h)=-\frac14+\frac1{12}
 \left(\frac hk+\frac kh+\frac{g^2}{hk}\right).
$$
对 $(6,14)$，$g=2$，括号内等于 $3/7+7/3+1/21=59/21$，右边是 $-1/63$。分组后的两个和为 $s(3,7)=-1/14$ 与 $s(7,3)=1/18$，相加确为 $-1/63$。

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

**练习 89.1 解。** 依次有 $f_4(0),f_4(1),f_4(2),f_4(3)=0,-1/4,0,1/4$。零频率两非零项相消。频率一的单位根为 $-i$，故系数为 $(-1/4)(-i)+(1/4)i=i/2$。频率二时两个非零输入都乘 $-1$，系数仍为零；频率三的系数是频率一的复共轭，等于 $-i/2$。它们确实分别对应 $\cot(\pi/4)=1$、$\cot(\pi/2)=0$、$\cot(3\pi/4)=-1$，所以 (89.2) 的虚部号为正系数 $i/2$ 所给的号。

</div>

<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

**练习 89.2 解。** 对 $1\le j<m$，指标 $2m-j$ 与 $j$ 的正弦相同，因为两角互为补角，余割平方相同。整个和还剩下 $j=m$ 的一项，其角为 $\pi/2$，值为一。由 (89.4) 得
$$
 \sum_{j=1}^{m-1}\csc^2(\pi j/(2m))
 =\frac12\left(\frac{4m^2-1}{3}-1\right)
 =\frac{2(m^2-1)}3 .
$$
$m=1$ 时求和为空，公式为零。

</div>

<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

**练习 89.3 解。** 傅里叶定义中使用 $e(-jr/k)=\cos(2\pi jr/k)-i\sin(2\pi jr/k)$，故所求正弦和是 $-\operatorname{Im}\widehat f_k(j)$，由 (89.2) 等于 $-\tfrac12\cot(\pi j/k)$。对应余弦和是实部，等于零。对 $k=4,j=1$，两个非零输入分别在 $r=1,3$，正弦值为 $1,-1$，故和为 $(-1/4)\cdot1+(1/4)(-1)=-1/2$；两个余弦值均为零。

</div>

<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

**练习 89.4 解。** 令 $S_k^0(t)=\sum_r f_k^0(r)f_k^0(r+t)$。周期平移保持平方和，因此
$$
 S_k^0(0)-S_k^0(t)=\tfrac12\sum_r(f_k^0(r+t)-f_k^0(r))^2.
$$
当 $0\le r<k-t$ 时，差为 $t/k$；有 $t$ 个剩余指标发生绕回，差为 $t/k-1$。所以右端是 $[(k-t)(t/k)^2+t(1-t/k)^2]/2=t(k-t)/(2k)$。改回 $f_k=f_k^0+\tfrac12\mathbf 1_{r=0}$。对非零的 $t$，两项交叉修正的和是 $\tfrac12(f_k^0(t)+f_k^0(k-t))=0$，两个零点指示的乘积也为零，故 $S_k(t)=S_k^0(t)$。对 $t=0$，修正为 $f_k^0(0)+1/4=-1/4$，故 $S_k^0(0)=S_k(0)+1/4$。合起来给出公式。模四时 $S_4(0)=1/8$，因此 $t=0,1,2,3$ 分别得 $1/8,0,-1/8,0$。

</div>

<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

**练习 89.5 解。** 由反演及 (89.2)，
$$
 f_k(r)=\frac{i}{2k}\sum_{j=1}^{k-1}\cot(\pi j/k)e(jr/k).
$$
取实部，因 $i(\cos\theta+i\sin\theta)=i\cos\theta-\sin\theta$，所求和就是 $-2k f_k(r)$。当 $1\le r<k$ 时，结果为 $k-2r$。当 $r=0$ 时，锯齿值定义为零且所有正弦项都为零，结果为零而不是 $k$；故半整数修正不能沿用到整数断点。

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

**练习 90.1 解。** $d=1$ 时恰为 $2/t+1$。$d=2$ 时为
$$
 \frac{2+2t+t^2}{2t+t^2}
 =\frac1t\,\frac{1+t+t^2/2}{1+t/2}
 =\frac1t+\frac12+\frac t4+O(t^2).
$$
二者与 (90.3) 一致。对 $(1,1,2)$，三因子乘积是
$$
 (2/t+1)^2(1/t+1/2+t/4+O(t^2))
 =4t^{-3}+6t^{-2}+4t^{-1}+O(1).
$$
还需乘 $1/w=1-t+t^2+O(t^3)$，所以 $[R]_1=4-6+4=2$，与 (90.4) 的 $2(1+1+4)/(3\cdot2)=2$ 相符。

</div>

<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

**练习 90.2 解。** 任意正整数都与一互素，且 $\gcd(1,1)=1$，故 $(1,1,k)$ 满足条件。前两组模一的和都为空，剩下 $D_k(1,1)=s(1,k)$，当 $k=1$ 这项也为空，直接读为零。由 (90.5)，
$$
 s(1,k)=-\frac14+\frac{k^2+2}{12k}
       =\frac{(k-1)(k-2)}{12k}.
$$
这里无需在模一中选择逆元，因为公式中相应有限和本来就没有一项。

</div>

<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

**练习 90.3 解。** 模二时 $5^{-1}\equiv1$，所以 $D_2(3,5)=s(1,2)=0$。模三时 $2^{-1}\equiv2$，$5\cdot2^{-1}\equiv1$，得到 $D_3(5,2)=s(1,3)=1/18$。模五时 $3^{-1}\equiv2$，$2\cdot3^{-1}\equiv4\equiv-1$，得到 $D_5(2,3)=s(-1,5)=-1/5$，其中 $s(1,5)=1/5$ 可用第 88.1 题。合计 $1/18-1/5=-13/90$。右端为 $-1/4+(4+9+25)/(12\cdot2\cdot3\cdot5)=-13/90$。

</div>

<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

**练习 90.4 解。** 令 $\xi$ 为任一非平凡三次单位根。两个 $(w^3-1)$ 都在 $\xi$ 有简单零点，而两个 $(w^3+1)$ 都等于二。$\xi^2\ne1$，否则 $\xi^2=\xi^3=1$ 会推出 $\xi=1$；也有 $\xi^2\ne-1$，否则取三次幂会给 $1=-1$。所以其余因子及 $1/w$ 在 $\xi$ 都有限且非零，恰留下二次极点。三个非平凡单位根组不再互不相交，(90.2) 不能将其系数视作某一个分母因素的简单贡献；对应的某个余切也会落在整数倍 $\pi$ 处。故 (90.5) 的证明不能原样使用。

</div>

<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

**练习 90.5 解。** 在零处为简单极点，单次系数为 $\lim_{w\to0}wR_0(w)=2$。在一点处，先写 $R_0(w)=(w+2/w)/(w-1)^2$，前因子的 Taylor 展开在 $w=1$ 为 $3-(w-1)+O((w-1)^2)$，单次系数为 $-1$。总和 $2-1=1$，等于所求无穷远极限。如果加常数 $C$，有限极部不变，但不再满足 $O(1/w)$ 的假设。在部分分式论证中，无极点部分此时恰为常数 $C$，先减去它再乘 $w$ 取极限，或者只读取无穷远展开中的 $1/w$ 系数，都仍给一。

</div>

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

**练习 91.1 解。** 连续商为 $3,3,2$，递推逐项给
$$
 \begin{array}{c|rrrrr}
 j&-1&0&1&2&3\\ \hline
 r_j&23&7&2&1&0\\
 u_j&0&1&-3&10&-23
 \end{array}
$$
开始 $j=1$ 时，$u_0r_{-1}-u_{-1}r_0=23$；最后 $j=4$ 时，$u_3r_2-u_2r_3=-23$，均与 (91.3) 一致。最后一个非零余数的系数为十，所以倒数项和为 $10/23$，商交错和为二，符号交错和为一。代入 (91.2) 得 $12s(7,23)=2+7/23+10/23-3=-6/23$，即 $s(7,23)=-1/46$。

</div>

<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

**练习 91.2 解。** 除法为 $19=2\cdot8+3$、$8=2\cdot3+2$、$3=1\cdot2+1$、$2=2\cdot1$，商列 $(2,2,1,2)$ 的交错和为 $-1$。自 $u_{-1}=0,u_0=1$ 开始得到 $u_1=-2,u_2=5,u_3=-7,u_4=19$；最后一个非零余数的系数为 $-7$，因为过程有偶数步，$u_{L-1}$ 带负号。最小正逆元为 $-7+19=12$。由 (91.4)，$12s(8,19)=-1+20/19-1=-18/19$，故所得和为 $-3/38$。

</div>

<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

**练习 91.3 解。** $h=1$ 时商列只有 $k$，$h^*=1$，奇数长度给 $12s(1,k)=k+2/k-3=(k-1)(k-2)/k$。$h=k-1$ 且 $k\ge3$ 时，先除得一余一，再除得商 $k-1$，故为偶数长度。又 $h^*=k-1$，因 $(k-1)^2\equiv1\pmod k$。所以
$$
 12s(k-1,k)=1-(k-1)+\frac{2(k-1)}k-1=3-k-\frac2k,
$$
恰为前式相反数。$k=2$ 时两输入均为 $h=1$，首式给零，与互为相反数相容。

</div>

<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

**练习 91.4 解。** 末尾局部的 $a_L$ 与 $a_L-1+1/1$ 相同，因而分数与其最简分子分母均不变，逆元 $h^*$ 也不变。令 $e=(-1)^{L-1}$，旧末项在交错和中的贡献为 $e a_L$；新末两项贡献为 $e(a_L-1)-e=e a_L-2e$，故交错和改变量为 $-2e$。若 $L$ 为奇数，则 $e=1$，常数修正由 $-3$ 变到 $-1$，改变 $+2$；若 $L$ 为偶数，则 $e=-1$，修正由 $-1$ 到 $-3$，改变 $-2$。这两种改变量都等于 $2e$，所以抵消交错和的变化。这里比较的是公式右端的值，不需把非规范末尾商列误认为 Euclid 算法的原始输出。

</div>

<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

**练习 91.5 解。** $k=ah+1$ 使 $k,h$ 互素，且两次除法为 $k=ah+1$ 与 $h=h\cdot1$，商列 $(a,h)$。$h(k-a)\equiv-ha\equiv1\pmod k$，且 $1\le k-a<k$，所以 $h^*=k-a$。偶数长度的公式给
$$
 12s(h,k)=a-h+\frac{h+k-a}{k}-1=(a-h)(1-1/k).
$$
由于 $k>1$，正、负、零分别对应 $a>h$、$a<h$、$a=h$。

</div>

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

**练习 92.1 解。** $7^2+1=50$，与十六的最大公约数为二，故 (92.2) 给 $12s(7,16)$ 的分母八。Euclid 除法是 $16=2\cdot7+2$、$7=3\cdot2+1$、$2=2\cdot1$，商交错和为 $2-3+2=1$；$7^2\equiv1\pmod{16}$，逆元为七。奇数长度公式给
$$
 12s(7,16)=1+14/16-3=-9/8 .
$$
所以 $s(7,16)=-3/32$，最简分母三十二。这里除以十二既增添了分母因子，也约去分子中的三；分母八的公式不能直接给出未经正规化的分母。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

**练习 92.2 解。** 模七的逆元组为 $\{1\},\{6\},\{2,4\},\{3,5\}$，因为 $2\cdot4\equiv3\cdot5\equiv1\pmod7$。由第 88.1 题，$s(1,7)=5/14$；而第八十八章的算例给 $s(3,7)=-1/14$。取负余数，得到 $s(6,7)=-5/14$、$s(4,7)=1/14$（四是三的负余数），再用逆元对称给 $s(2,7)=1/14$、$s(5,7)=-1/14$。四组已穷尽非零余数且四个值互异；也可由定理 92.1 直接排除不同组相等。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

**练习 92.3 解。** $13\equiv1\pmod4$，故不同正值、负值各 $(13-1)/4=3$ 种，另有一个零值。$5^2=25\equiv-1\pmod{13}$，所以五给零，八为其相反数，也给零。若另一个 $h$ 给零，则 $h^2\equiv-1$，和五的平方相减得 $(h-5)(h+5)\equiv0\pmod{13}$，故 $h$ 只能同余五或八。它们互为逆元（$5\cdot8\equiv1\pmod{13}$），同属一个逆元组，当然也只给一个有理数值。

</div>

<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

**练习 92.4 解。** 对 $(4,25)$，$25=6\cdot4+1$，其商列 $(6,4)$ 的交错和为二，逆元为十九。对 $(9,25)$，$25=2\cdot9+7$、$9=1\cdot7+2$、$7=3\cdot2+1$、$2=2\cdot1$，商列 $(2,1,3,2)$ 的交错和也是二，逆元为十四。两组均为偶数长度且 $h+h^*=23$，所以
$$
 12s(4,25)=12s(9,25)=2+23/25-1=48/25.
$$
两和均为 $4/25$。四与九既不相同模二十五，$4\cdot9=36$ 也不同余一。但 $(4-9)(4\cdot9-1)=-175$ 确被二十五整除，必要条件仍成立。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

**练习 92.5 解。** $-s(g,p)=s(-g,p)$。对 $h,-g$ 用 (92.3)，相等恰在 $h\equiv-g$ 或 $h(-g)\equiv1$ 时成立，后式即 $hg\equiv-1$。取 $g=4,p=11$，第一解为 $h\equiv7$；因 $4^{-1}\equiv3$，第二解为 $h\equiv-3\equiv8$。反过来这两个余数均满足对应条件，判据保证没有第三个非零余数给出该相反值。

</div>

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

**练习 93.1 解。** 在 $n=6$ 的递推中，已知 $B_3=B_5=0$，故只保留 $j=0,1,2,4,6$，得到
$$
 1-\frac72+\frac{21}{6}-\frac{35}{30}+7B_6=0.
$$
常数部分为 $-1/6$，所以 $B_6=1/42$。在 $n=8$ 一式中，$j=3,5,7$ 均消失，其他项给
$$
 1-\frac92+\frac{36}{6}-\frac{126}{30}+\frac{84}{42}+9B_8=0 .
$$
常数部分为 $3/10$，故 $B_8=-1/30$。三个已知偶阶系数前的整数都是相应 $\binom{n+1}{j}$，而 $B_1$ 并不属可删掉的奇阶项。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

**练习 93.2 解。** 由 (93.4) 的导数式，$\int_0^1 B_n(x)\,\mathrm dx=(B_{n+1}(1)-B_{n+1}(0))/(n+1)$。对 $n\ge1$，$n+1\ge2$，两端值由差分式恰相等，故积分为零。反过来固定 $P_{n-1}$，$P_n'(x)=nP_{n-1}(x)$ 的所有多项式解相差常数，取积分为零恰唯一确定此常数；从给定的 $P_0$ 递推即得唯一多项式列。先有 $P_1=x-1/2$，然后 $P_2'=2x-1$，故 $P_2=x^2-x+C$。由积分 $1/3-1/2+C=0$ 得 $C=1/6$。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

**练习 93.3 解。** 在 (93.3) 中用 $x+y$ 替代 $x$，右边分解成 $e^{yt}\cdot e^{xt}t/(e^t-1)$。比较 $t^n/n!$ 的系数，得到所求加法公式。对 $n=3,x=1/2,y=3$，注意 $B_0(x)=1$、$B_1(1/2)=0$、$B_2(1/2)=-1/12$。由 (93.5) 和加法公式，
$$
 \sum_{i=0}^{2}(1/2+i)^2
 =\frac{B_3(1/2+3)-B_3(1/2)}{3}
 =\frac{3^3+3 B_2(1/2)\cdot3}{3}
 =\frac{35}{4}.
$$
直接把分子相加为 $1+9+25=35$，相符。

</div>

<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

**练习 93.4 解。** 两边左侧多项式的生成级数之和为
$$
 e^{xt}\frac{t(1+e^{t/2})}{e^t-1}
 =2 e^{2x(t/2)}\frac{t/2}{e^{t/2}-1},
$$
因为 $e^t-1=(e^{t/2}-1)(1+e^{t/2})$，而后一个因子的常数项二可逆。用 (93.3) 展开右端，$t^n/n!$ 的系数为 $2^{1-n}B_n(2x)$。取 $x=0$ 得 $B_n(1/2)=(2^{1-n}-1)B_n$。$n=0$ 时原式是 $1+1=2\cdot1$，代入 $x=0$ 所得关系依然成立。

</div>

<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

**练习 93.5 解。** 令 $D$ 为 (93.6) 中 $j<r$ 的各个有理系数约至最简后的正分母之最小公倍数，零系数取分母一。若 $D\mid M$，每项的正次幂 $M^{r-j}$ 都含一个 $M$ 因子，故消去该系数的分母，整个差为整数。对 $r=4$，$M=30$ 时差为 $30^4/5-30^3/2+30^2/3=162000-13500+300=148800$；$M=10$ 时则为 $2000-500+100/3=4600/3$，不是整数。这个例子说明选择 $M$ 时不能只顾部分系数的分母。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

**练习 94.1 解。** $3-1=2$ 整除四，所以 $V_4(27)\equiv-3^2\equiv18\pmod{27}$。$5-1=4$ 也整除四，所以 $V_4(25)\equiv-5\equiv20\pmod{25}$。$7-1=6$ 不整除四，故 $V_4(49)\equiv0\pmod{49}$。这里采用的是 (94.1) 的素数幂形式，负号项分别是相应模数减去 $p^{a-1}$。

</div>

<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

**练习 94.2 解。** 六十的素因子为二、三、五，其中前两个的 $p-1$ 整除二，后一个不整除。将 (94.2) 乘六十，得 $V_2(60)+60/2+60/3\equiv0\pmod{60}$，故所求为 $-50\equiv10\pmod{60}$。独立地，从平方和公式，
$$
 V_2(60)=59\cdot60\cdot119/6=70210,
$$
余数确为十。

</div>

<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

**练习 94.3 解。** 十的因子为 $1,2,5,10$，加一所得中素数为 $2,3,11$，故分母 $2\cdot3\cdot11=66$。十四的因子为 $1,2,7,14$，加一所得中只有二与三为素数，故分母六。十六的因子为 $1,2,4,8,16$，加一所得中素数为 $2,3,5,17$，故分母 $510$。各素因子恰只计一次，由 (94.3) 的不可约分论证保证。

</div>

<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

**练习 94.4 解。** 若 $p-1\mid r$ 且 $r\mid s$，则 $p-1\mid s$，故 $B_r$ 的分母素因子集合包含于 $B_s$ 的分母素因子集合。因两个分母都为互异素数的乘积，推出整除。四阶分母为 $2\cdot3\cdot5=30$，十二阶分母为 $2730$，比值 $91=7\cdot13$。而 $12<14$ 时，十四阶分母却只有六，远小于十二阶的 $2730$；所以单纯的大小关系无法替换阶数整除。

</div>

<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

**练习 94.5 解。** $V_3(4)=0+1+8+27=36\equiv0\pmod4$。若误用 (94.1)，则因 $2-1=1$ 整除三，会得到 $-2\equiv2\pmod4$，与实际不符。分解 $x=y+2j$ 时，一次项为 $3y^2\cdot2j$；取 $y,j=0,1$ 之和为六，不被四整除。常数项合计为 $2V_3(2)=2$，与一次项一起给 $2+6\equiv0\pmod4$。缺少的是在素数二处由偶指数提供的额外二因子。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

**练习 95.1 解。** 四个取值依次为 $0,6,24,60$。一阶差分行为 $6,18,36$，二阶为 $12,18$，三阶为 $6$。因此起点系数 $c_0,c_1,c_2,c_3$ 分别为 $0,6,12,6$，即 $P=6b_1+12b_2+6b_3$。其最大公约数为六，故 $D(P)=6$。在 $n=-3$ 处，$b_1(-3)=-3,b_2(-3)=6,b_3(-3)=-10$，所以展开给 $-18+72-60=-6$，与 $(-3)(-2)(-1)$ 一致。

</div>

<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

**练习 95.2 解。** 取 $P=b_d/2$。第 $d$ 个二项式多项式在非负整数 $n<d$ 处为零，而 $b_d(d)=1$，所以 $P(d)=1/2$ 不是整数。因为 $b_d$ 确是 $d$ 次，$P$ 也确有该次数。定理 95.1 的判定需要包含点 $d$ 的 $d+1$ 个值；若只检查这段前缀的前 $d$ 个，则对应最高差分系数的非整性没有被检出。

</div>

<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

**练习 95.3 解。** 对任意整数 $n$，$a+mn$ 为整数，因此 $Q(x)=P(a+mx)$ 仍属于 $\operatorname{Int}(\mathbb Z)$，且次数至多为 $d$。对 $Q$ 用 (95.2)，即得所需的有限取值列表。若 $P(x)=x^2-1$，取 $a=1,m=2$，前三个值为 $P(1)=0,P(3)=8,P(5)=24$，故在所有奇整数处的固定除数为八。全体整数处却包括 $P(0)=-1$，其固定除数为一。

</div>

<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

**练习 95.4 解。** 写 $P=cP_0$，则 $P_0\in\mathbb Z[x]$，系数最大公约数为一，仍为 $d$ 次。两者在整数处的取值理想满足 $I(P)=cI(P_0)$，故 $D(P)=cD(P_0)$。由命题 95.3，$D(P_0)\mid d!$，于是有两个所求的整除性。二次例为 $c(x^2+1)$ 与 $cx(x-1)$：前者在零处取 $c$ 且所有值均含这个因子，固定除数为 $c$；后者的两个相邻整数之积均为偶数，在二处恰取 $2c$，故固定除数为 $2c=c\,2!$。

</div>

<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

**练习 95.5 解。** $P(x)=(x+1)x(x-1)/6=b_3(x+1)$。用 Pascal 恒等式的多项式版本，$P=b_3+b_2$，因此整数值的固定除数是 $\gcd(1,1)=1$，也可由 $P(2)=1$ 读出。另一方面，幂基中首项系数为 $1/6$，要求 $mP$ 的首项系数为整数，就有 $6\mid m$；而 $6P=x^3-x$ 已为整系数，所以最小 $m$ 等于六。一个问的是已得到的整数值有何公共因子，另一个问怎样清除多项式系数的分母，二者没有理由相同。

</div>

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

**练习 96.1 解。** 将三进制数位从高到低对齐，有 $100=(10201)_3$、$35=(01022)_3$ 和 $10=(00101)_3$。三十五的个位为二，大于一百的个位一，Lucas 公式中出现 $\binom12=0$，故第一个余数为零（事实上其他位亦可能贡献零因子）。十的各位均不超过一百的对应位；三平方位贡献 $\binom21=2$，其余系数均为一，故第二个余数为二。

</div>

<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

**练习 96.2 解。** 用 (96.3) 取 $p=3,u=2,j=4$，右边为 $b_{-5}(n)=0$，故正文的九项表可按周期延拓到整个整数轴。由于 $-1\equiv8\pmod9$，表给 $b_4(-1)\equiv1\pmod3$；直接用负整数二项式值也有 $b_4(-1)=\binom44=1$。最高有效下标为四，满足 $3\le4<9$，故定理 96.2 判定最小正周期为九。

</div>

<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

**练习 96.3 解。** 模二最高有效下标为五，$4\le5<8$，所以最小正周期为八。由 (96.3) 向前移四格的差为
$$
 P(n+4)-P(n)\equiv b_{2-4}(n)+b_{5-4}(n)=b_1(n)=n\pmod2.
$$
在 $n=1$ 处差值同余一，直接说明四不能作为一个周期。

</div>

<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

**练习 96.4 解。** 模五时 $5b_8$ 消失，但 $6b_3$ 不消失，故 $J=3<5$，最小正周期为五。模二时 $6b_3$ 消失而 $5b_8$ 不消失，$J=8$ 满足 $8\le J<16$，最小正周期为十六。直接计算 $P(0)=7$ 为奇数、$P(8)=6\binom83+5+7=348$ 为偶数，两个值模二不同，所以八绝非周期。

</div>

<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

**练习 96.5 解。** 模二时 $3b_5$ 不消失，最高下标五给最小周期八。模三时该项消失，只剩下 $b_2$，最高下标二给最小周期三。一个整数 $T>0$ 若是模六的周期，所有差 $P(n+T)-P(n)$ 被六整除，当然也被二和三整除；反之，同时被二与三整除即被六整除，因为二与三互素。故模六的周期恰为两个模数的共同周期。整数轴上各自的周期都是其最小正周期的倍数，所以最小共同周期为 $\operatorname{lcm}(8,3)=24$。

</div>

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

**练习 97.1 解。** $w(d)=\sum_{e\mid d}\mu(e)$，所以 $w(1)=1$，其余为零。$G_f$ 的每个条目都为一，非空时秩恰为一：所有列均为同一个非零列向量。对 $v$ 有 $v^{\mathsf T}G_fv=(\sum_i v_i)^2$，且 $G_fv=0$ 恰等价于 $\sum_i v_i=0$。当 $|S|=1$，矩阵是 $(1)$，正定且零空间为零；当 $|S|>1$，该零空间含非零向量，所以只半正定而非正定。

</div>

<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

**练习 97.2 解。** $J_2(1)=1$；$J_2(2)=4(1-1/4)=3$；$J_2(3)=9(1-1/9)=8$；$J_2(4)=16(1-1/4)=12$。集合对除数封闭，所以行列式为 $1\cdot3\cdot8\cdot12=288$。四个权重都为正，(97.1) 的可逆变量变换将任一非零向量的二次型值变成正权重的平方和，故矩阵正定，不需要再对原矩阵逐项消元。

</div>

<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

**练习 97.3 解。** 权重为 $\varphi(1),\varphi(2),\varphi(4)=1,1,2$。按给定索引顺序，莫比乌斯逆元矩阵为
$$
 W=\begin{pmatrix}1&0&0\\-1&1&0\\0&-1&1\end{pmatrix}.
$$
于是 $W^{\mathsf T}\operatorname{diag}(1,1,1/2)W$ 为
$$
 G_f^{-1}=\begin{pmatrix}2&-1&0\\-1&3/2&-1/2\\0&-1/2&1/2\end{pmatrix}.
$$
在索引一与四处，集合中只有公倍数四，所以该条目等于 $\mu(4)\mu(1)/\varphi(4)=0$，不是因不存在共同倍数。

</div>

<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

**练习 97.4 解。** $\tau(n)=\sum_{d\mid n}1$，所以由莫比乌斯反演的唯一性，$w(d)=1$ 对所有 $d$ 成立。由 (97.1)，行列式为全部权重之积，即为一；$G_f^{-1}=W^{\mathsf T}W$，而 $W_{ij}$ 只取莫比乌斯函数的整数值或零，所以逆矩阵每个条目都是整数。

</div>

<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

**练习 97.5 解。** 实际矩阵为 $\begin{pmatrix}2&2\\2&4\end{pmatrix}$，行列式 $8-4=4$。但 $\varphi(2)\varphi(4)=1\cdot2=2$，两者不同。以 $1,2,4$ 为除数列顺序，取
$$
 Z=\begin{pmatrix}1&1&0\\1&1&1\end{pmatrix},\qquad D=\operatorname{diag}(1,1,2).
$$
则 $ZDZ^{\mathsf T}$ 的第一对角项为 $1+1$，第二对角项为 $1+1+2$，两个非对角项都为 $1+1$，恰重建原矩阵。这里 $Z$ 是长方阵，没有 $\det Z$；而若为了得到方阵直接去掉因子一，又会改变矩阵条目，所以不能套用除数封闭时的行列式乘积。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

**练习 98.1 解。** $J_1=\varphi$，对 $d=1,2,3,4$ 依次代入 (98.1) 得 $T_1(4)=16+4+2+2=24$。直接数，最大公约数四只在 $(4,4)$ 出现；最大公约数三只在 $(3,3)$ 出现。两个数均偶时有四对，其中减去 $(4,4)$，得到三对的最大公约数为二。剩下 $16-1-1-3=11$ 对互素。故直接加权和为 $11+3\cdot2+3+4=24$。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

**练习 98.2 解。** 写 $K=\lfloor N/g\rfloor$。最大公约数为 $g$ 的对恰由 $a=gu,b=gv$ 及 $1\le u,v\le K,\gcd(u,v)=1$ 给出。用莫比乌斯指示函数，对数为
$$
 C(K)=\sum_{d\le K}\mu(d)\lfloor K/d\rfloor^2 .
$$
除以 $K^2$ 后，各项固定 $d$ 时趋于 $\mu(d)/d^2$，且绝对值均被 $1/d^2$ 控制。故由尾项控制，$C(K)/K^2\to\sum_{d\ge1}\mu(d)/d^2=1/\zeta(2)$。当 $N\to\infty$，$K/N\to1/g$，从而 $C(K)/N^2\to1/(\zeta(2)g^2)$。固定 $g$ 时早期可能有 $K=0$，该样本中没有这样的对，不影响极限。

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

**练习 98.3 解。** 因最大公约数为 $g$ 就要求两个整数都是 $g$ 的倍数，该事件概率 $P_N(g)$ 不超过 $\lfloor N/g\rfloor^2/N^2\le1/g^2$，适用于任何 $g$（包括 $g>N$ 时概率零）。因此对任意实数 $t<1$，$g^tP_N(g)\le g^{t-2}$，右端可求和，故 $g>D$ 的尾项对所有 $N$ 一致趋零。对前 $D$ 项逐个用第 98.2 题的极限，再令 $D\to\infty$，得到
$$
 \lim_{N\to\infty}\sum_{g\ge1}g^tP_N(g)
 =\frac1{\zeta(2)}\sum_{g\ge1}g^{t-2}
 =\frac{\zeta(2-t)}{\zeta(2)}.
$$
$t=0$ 时等于一，与所有权重恒为一一致。$t=1$ 时控制级数变成发散的调和级数，故不能据此取极限；正文另行求得了对数增长。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

**练习 98.4 解。** 最大坐标为一只有 $(1,1)$；最大坐标为二有 $(2,1),(1,2)$ 两对。由第 98.3 节的积分极限，三对在固定方向上分别给 $1/(t+1)$ 和两次 $1/[(t+1)2^{t+1}]$。共同极限是
$$
 \frac{1+2^{-t}}{t+1}.
$$
它比对角线的 $1/(t+1)$ 多出严格正项。完整极限还包含所有 $j\ge3$ 的非负项，其中 $j=3$ 至少包含 $(1,3)$，故其极限严格更大。

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

**练习 98.5 解。** 去掉 $\gcd(a,b)\le D$ 的项，一共最多去掉 $N^2$ 项，每项权重至多 $D^t$。对 $t=1$ 以 $N^2$ 为分母，截去的量至多 $D$，是关于 $N$ 的常量，所以 (98.4) 的对数系数不变。对固定 $t>1$ 以 $N^{t+1}$ 为分母，截去量至多 $D^tN^{1-t}\to0$。因此把公约数限制在任何固定上界以内，都无法取得原来的一阶对数主项或高阶非零归一化极限。

</div>

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

**练习 99.1 解。** 除一外的每个 $p^j$（$1\le j\le r$）恰有一个不同素因子。因此正方向数为一，负方向数为 $r$。由 (99.2)，
$$
 \det L_t=\prod_{j=1}^r p^{jt}(1-p^t)
 =p^{t r(r+1)/2}(1-p^t)^r .
$$
因 $1-p^t<0$，$r$ 偶时行列式为正，$r$ 奇时为负。两种情形下都已有正、负两个方向，均不定。

</div>

<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

**练习 99.2 解。** 每个素数的指数可选零、一、二，所以共有九个索引。由 (99.3)，$N_++N_-=9$、$N_+-N_-=(1-2)(1-2)=1$，故正方向五个、负方向四个。(99.2) 的负因子恰四个，因此行列式为正。但二次型具有四维负定子空间，仍然不定。

</div>

<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

**练习 99.3 解。** $K_1(1)=1,K_1(2)=-1/2$。对 $(1,1)$，共同倍数一、二均在集合中，给 $1+(-1)^2/(-1/2)=-1$。对 $(1,2)$，只有二，给 $(1/2)(-1)/(-1/2)=1$。对 $(2,2)$，同样只取二，给 $(1/4)/(-1/2)=-1/2$。故
$$
 L_1^{-1}=\begin{pmatrix}-1&1\\1&-1/2\end{pmatrix}.
$$
原矩阵 $\begin{pmatrix}1&2\\2&2\end{pmatrix}$ 与之相乘，两个对角项分别为 $-1+2=1$ 和 $2-1=1$，两个非对角项为零，确为单位矩阵。

</div>

<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

**练习 99.4 解。** 最小公倍数矩阵为 $\begin{pmatrix}2&6\\6&3\end{pmatrix}$，故行列式 $6-36=-30$。向量 $(1,1)$ 给二次型值 $2+12+3=17>0$，向量 $(1,-1)$ 则给 $2-12+3=-7<0$。该集合不含一，而一是所有输入数的公共除数，在 $G_{-t}$ 的反演恒等式中有一项非零贡献。不能删掉它把两个选中的原索引充当完整的除数索引；因此乘积公式 (99.2) 的前提不满足。

</div>

<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

**练习 99.5 解。** 每个条目的底数 $\operatorname{lcm}(x_i,x_j)$ 是正整数，故其 $t$ 次幂当 $t\downarrow0$ 时趋于一。若 $d>1$，至少有一个素因子 $p$，使 (99.2) 中相应因子 $1-p^t$ 趋于零，而 $d^t$ 趋于一；$d=1$ 的整项仍为一。所以当 $|S|>1$ 时，行列式趋于零，正符合极限全一矩阵秩一的事实。对固定 $t>0$，每个 $1-p^t$ 都严格非零，行列式因而非零；非零的数列趋于零并无矛盾。$|S|=1$ 时只有索引一，矩阵始终为 $(1)$。

</div>

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

**练习 100.1 解。** 对 $t=1$，$K_1(1)=1$、$K_1(2)=-1/2$、$K_1(3)=-2/3$。$P_1(3)=6$，而 $P_1(3/2)=P_1(1)=1$。故 (100.2) 的三项为 $36,-2,-6$，相加得到 $R_1(3)=28$。直接列出的三行是 $(1,2,3)$、$(2,2,6)$、$(3,6,3)$，合计 $6+10+12=28$。反演项虽然有负数，它们的和仍是由原始正项组成的二重和。

</div>

<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

**练习 100.2 解。** 对矩形范围重复 (100.2) 的证明，得到
$$
 \sum_{a\le A,\,b\le B}\operatorname{lcm}(a,b)^t
 =\sum_{d\ge1}K_t(d)d^{2t}P_t(A/d)P_t(B/d).
$$
只含 $d\le\min(A,B)$ 的非零项。归一化后，第 $d$ 项固定时，经 (100.1) 趋于 $K_t(d)/[(t+1)^2d^2]$。对任意 $A,B$，由 $P_t(X)\le X^{t+1}$，其绝对值不超过 $|K_t(d)|/d^2\le1/d^2$，故统一尾项由 $\sum_{d>D}d^{-2}$ 控制。先取有限截断的双极限，再去掉截断，得到 $\zeta(t+2)/[(t+1)^2\zeta(2)]$。全程只需 $A,B$ 各自增大，不需限定其比值。

</div>

<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

**练习 100.3 解。** 将互素条件用 $\sum_{d\mid\gcd(a,b)}\mu(d)$ 代替，再设 $a=du,b=dv$，所得有限和为
$$
 \sum_{d\le X}\mu(d)d^{2t}P_t(X/d)^2 .
$$
除以 $X^{2t+2}$ 后，严格使用 $P_t(X/d)\le(X/d)^{t+1}$，权重 $d^{2t}$ 被两个幂和上界的 $d^{2t+2}$ 消去，留下 $d^{-2}$；$|\mu(d)|\le1$，故尾项一致趋零。固定 $d$ 的极限是 $\mu(d)/[(t+1)^2 d^2]$。求和并用 $\sum_d\mu(d)/d^2=1/\zeta(2)$，得到所需常数。

</div>

<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

**练习 100.4 解。** 取 $t=1,2$ 的两个极限，得
$$
 \lim_{N\to\infty}\operatorname{Var}(Y_N)
 =\frac{\zeta(4)}{9\zeta(2)}
  -\frac{\zeta(3)^2}{16\zeta(2)^2}.
$$
由 Cauchy–Schwarz，平方可和数列 $n^{-1}$、$n^{-2}$ 的内积平方不超过平方范数之积，故 $\zeta(3)^2\le\zeta(2)\zeta(4)$。因此右端大于或等于
$$
 \frac{\zeta(4)}{\zeta(2)}\left(\frac19-\frac1{16}\right)>0.
$$
所以归一化的量没有在均值附近退化成零方差。

</div>

<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

**练习 100.5 解。** 限制最大公约数为 $g$，写 $a=gu,b=gv$，则 $u,v$ 互素，且 $\operatorname{lcm}(a,b)=g uv$。因此该部分和是 $g^t\sum_{u,v\le N/g,\ (u,v)=1}(uv)^t$。由第 100.3 题，除以 $N^{2t+2}$ 后趋于
$$
 \frac{1}{(t+1)^2\zeta(2)g^{t+2}}.
$$
再除以完整和的归一化极限 (100.4)，比值即 $g^{-(t+2)}/\zeta(t+2)$。特别是 $g=1$ 的贡献比例为 $1/\zeta(t+2)$，而互素对出现的频率由第 98.2 题等于 $1/\zeta(2)$。因 $t>0$ 时 $\zeta(t+2)<\zeta(2)$（从 $n=2$ 起各正项严格变小），前一比例严格较高。

</div>

## 第一百零一章

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

**练习 101.1 解。** 令 $M=\lfloor N/2\rfloor$。恰有 $C_3(M)$ 个元组的公约数为二，由 (101.2) 得
$$
 \frac{C_3(M)}{N^3}=\frac{(M/N)^3}{\zeta(3)}+O(M^2/N^3).
$$
因 $M/N=1/2+O(1/N)$，利用三次幂在 $[0,1]$ 上的导数上界可知 $(M/N)^3=1/8+O(1/N)$。又 $M^2/N^3\le1/N$，故所求极限为 $1/(8\zeta(3))$，并有 $O(1/N)$ 误差。

</div>

<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

**练习 101.2 解。** 若 $G_N=g$，每个输入都必须是 $g$ 的倍数，故概率不超过 $(\lfloor N/g\rfloor/N)^k\le g^{-k}$。当 $t<k-1$，乘 $g^t$ 后的统一控制级数 $\sum_g g^{t-k}$ 收敛，(101.3) 因此可逐项相加，得到 $\zeta(k-t)/\zeta(k)$。当 $t\ge k-1$，只保留 $1\le g\le D$ 的非负贡献，其极限为 $\zeta(k)^{-1}\sum_{g\le D}g^{t-k}$。后式随 $D$ 无界。给定任意界，先取一个使有限极限超过该界的 $D$，再取足够大的 $N$，使有限贡献本身超过该界；整个期望只会更大。因此期望趋于正无穷。

</div>

<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

**练习 101.3 解。** 事件要求各输入的二指数至少一、至多二，故每个输入模八只能余 $2,4,6$，即三个允许类，极限概率为 $(3/8)^3=27/512$。条件“全为偶数”要求每个输入落在模八的四类 $0,2,4,6$ 中，极限概率为 $(4/8)^3=1/8$。前一事件包含于后一事件，所以条件概率的极限是 $(27/512)/(1/8)=27/64$；也可看成原先各自允许的四类中，每个坐标只保留三类。

</div>

<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

**练习 101.4 解。** 先要求两个数都为偶数且均不被三整除，单个输入在模十二允许 $2,4,8,10$ 四个类。再去掉两个数都能被四整除的情形，单个输入这时只允许 $4,8$ 两类。因此极限为 $(4/12)^2-(2/12)^2=1/12$。也可由 CRT 分开：模四下的公约数二指数恰为一的比例是 $(1/2)^2-(1/4)^2=3/16$；模三下最大指数为零的比例是 $(2/3)^2=4/9$。两个模数互素，故固定条件联合的极限是 $(3/16)(4/9)=1/12$，即同一次差分与乘积的两种次序。

</div>

<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

**练习 101.5 解。** 定义 $Q(a,b)=(p^{-a}-p^{-b-1})^k$ 当 $a\le b$，否则记零。事件 $\{U=a,V=b\}$ 是 $\{U\ge a,V\le b\}$ 中去除 $U\ge a+1$ 与 $V\le b-1$ 的两支。故其极限为
$$
 Q(a,b)-Q(a+1,b)-Q(a,b-1)+Q(a+1,b-1).
$$
若 $a=b$，所有输入的指数都恰为 $a$，由 (101.4) 极限为 $Q(a,a)=[p^{-a}(1-p^{-1})]^k$；也就是其余三项都为空。例中 $p=2,k=2,a=0,b=1$，四项为 $9/16,1/16,1/4,0$，所以极限 $9/16-1/16-1/4=1/4$。直接核对：一个输入的二指数为零，另一个恰为一，单项极限分别为 $1/2,1/4$，有两个顺序，乘积同为 $1/4$。

</div>

## 第一百零二章

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

**练习 102.1 解。** 无边时没有任何限制，因此 $B_\Gamma(N)=N^k$、密度一；(102.1) 也会将所有子集的概率相加得到一。只有一条边时，固定 $p$ 只排除两端同时余零的比例 $p^{-2}$，所以因子 $1-p^{-2}$，Euler 乘积等于 $1/\zeta(2)$。孤立顶点可在所有 $p$ 个类中任取，其类数与全体类数分母同步乘 $p$，比例不变。

</div>

<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

**练习 102.2 解。** 若中心余数非零，任意叶顶点余数都允许，此情形的比例为 $1-p^{-1}$。若中心为零，全部 $k-1$ 个叶均须非零，此情形的比例为 $p^{-1}(1-p^{-1})^{k-1}$。二者不相交，故
$$
 \delta_p=(1-p^{-1})+p^{-1}(1-p^{-1})^{k-1}.
$$
当 $k=3$，展开为 $1-2p^{-2}+p^{-3}$，恰为三顶点路径（中间顶点是星图中心）的因子。

</div>

<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

**练习 102.3 解。** 两个图的顶点集不相交且并图没有跨边时，在任意有限坐标盒中两组条件作用在独立的坐标上，其合格比例恰是各组比例之积。分别取极限，得到密度相乘。若在同一顶点集上增加旧图没有的边 $\{i,j\}$，则恰让 $i,j$ 为零、其他顶点非零的模式在旧图中允许，在新图中被禁。该模式的模 $p$ 比例为 $p^{-2}(1-p^{-1})^{k-2}>0$，所以每个新因子都严格小于旧因子。所有因子均正且密度极限均非零；对任意有限积保留模二因子之比，其余因子之比不超过一。取极限后总体比例至多这个严格小于一的数，故密度严格下降。

</div>

<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

**练习 102.4 解。** 令 $e=|E|$。完整块之外的偏差至多 $kM_Y/N$，通过小素数却被某个大素数阻断的比例至多 $e/Y$。对尾乘积，用有限积不等式 $1-\prod_i(1-x_i)\le\sum_i x_i$（$0\le x_i\le1$）并取极限，可见 $0\le P_Y-\prod_p\delta_p\le\sum_{p>Y}(1-\delta_p)\le e/Y$。所以三项合并的误差不超过 $kM_Y/N+2e/Y$。取 $Y=\lfloor\log N/(2\log\log N)\rfloor$，当 $N$ 足够大时有 $Y\ge2$、$\log Y\le\log\log N$，故 $M_Y\le Y^Y\le N^{1/2}$。同时 $1/Y=O(\log\log N/\log N)$，代入所求。

</div>

<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

**练习 102.5 解。** 两两互素必蕴含总公约数为一，所以条件概率是这两个事件的概率之比。分母趋于 $1/\zeta(3)>0$，故极限为
$$
 \prod_p\frac{1-3p^{-2}+2p^{-3}}{1-p^{-3}}.
$$
素数二处，分子为 $1/2$，分母 $1-2^{-3}=7/8$，比值为 $4/7$，七因而来自模二下允许七种总公约数不被二整除的余数元组。其余因子之比均不超过一，而且素数三处严格小于一（只让两个坐标余零时已造成差别）。故总积严格小于 $4/7$，并由两种密度均正而严格大于零。

</div>

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

**练习 103.1 解。** $72=2^3 3^2$，将二的三个指数分到三个位置有 $\binom52=10$ 种，将三的两个指数分到三个位置有 $\binom42=6$ 种，故 $d_3(72)=60$。由 (103.1)，$d_k(p)=\binom{k}{k-1}=k$，因为只有一个位置获得素因子；$d_k(p^2)=\binom{k+1}{k-1}=k(k+1)/2$，可为同一位置获得两个或两个位置各获得一个。整数一的全部素数指数都是零，只能对应全一元组，故 $d_k(1)=1$。这使允许坐标为一的乘积分解成立，也使 (103.2) 的末端项正确。

</div>

<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

**练习 103.2 解。** 对 $a=1,\ldots,6$，第二、三坐标乘积上界取整数部分后依次是 $6,3,2,1,1,1$。相应 $D_2$ 为 $14,5,3,1,1,1$，相加得 $25$。直接利用 (103.1)，前六个 $d_3(n)$ 是 $1,3,3,6,3,9$，相加仍为二十五。

</div>

<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

**练习 103.3 解。** 对任意有序的 $r+s$ 元乘积分解，取前 $r$ 个坐标的乘积为 $a$，后 $s$ 个坐标的乘积为 $n/a$。对固定的 $a\mid n$，两组分解可独立选取，有 $d_r(a)d_s(n/a)$ 种；不同 $a$ 的元组不重。反过来连接两组分解就得到唯一原元组，故等式成立。对 $n=12$，因子 $1,2,3,4,6,12$ 的 $d_2$ 依次为 $1,2,2,3,4,6$，所以卷积为 $6+8+6+6+8+6=40$。而 $12=2^2 3$ 给 $d_4(12)=\binom53\binom43=40$。

</div>

<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

**练习 103.4 解。** 对任意 $n\le x$，$1/n=1/x+\int_n^x t^{-2}\,\mathrm dt$。代入并交换有限和与积分，得到
$$
 \sum_{n\le x}\frac{d_k(n)}n
 =\frac{D_k(x)}x+\int_1^x\frac{D_k(t)}{t^2}\,\mathrm dt.
$$
用 (103.4)，第一项为 $O_k((\log(2x))^{k-1})$。第二项的主项是 $(k-1)!^{-1}\int_1^x(\log t)^{k-1}\,\mathrm dt/t=(\log x)^k/k!$；误差的绝对值至多常数乘 $\int_1^x(\log(2t))^{k-2}\,\mathrm dt/t=O_k((\log(2x))^{k-1})$，合并即得。

</div>

<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

**练习 103.5 解。** 写 $L=\log x,c=\log2,A=3\gamma-1$。由 (103.5) 分别取两个上限，
$$
 \frac{D_3(2x)-D_3(x)}x
 =(L+c)^2-\tfrac12L^2+2A(L+c)-AL+O(1)
 =\tfrac12L^2+(2c+A)L+O(1).
$$
因此一次对数系数为 $2\log2+3\gamma-1$。若只把区间长度乘二又保留旧对数，将漏掉由新平方项交叉项产生的 $2\log2$。

</div>

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

**练习 104.1 解。** $72=2^3 3^2$，所以 $\tau(72)=(3+1)(2+1)=12$，平方为 $144$。可能的 $u$ 是 $1,2,3,6$，符号依次为 $+,-,-,+$。由素数幂公式，$d_4(72)=20\cdot10=200$，$d_4(18)=4\cdot10=40$，$d_4(8)=20$，$d_4(2)=4$。代入得 $200-40-20+4=144$。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

**练习 104.2 解。** 每个平方自由因子由 $n$ 的不同素因子的一个子集唯一决定，所以共有 $2^{\omega(n)}$ 个；$\mu(d)^2$ 恰是平方自由指示，因而所给恒等式成立。对 $n\le x$ 求和得到第二个式子。令 $B(t)=\sum_{d\le t}\mu(d)^2$，第六章证明 $B(t)=t/\zeta(2)+O(\sqrt t)$。把上界取整换成实值时的误差绝对值不超过 $\sum_{d\le x}\mu(d)^2\le x$，故
$$
 A(x)=x\sum_{d\le x}\frac{\mu(d)^2}{d}+O(x).
$$
由第 103.4 题同样的有限积分恒等式，右侧的内和为 $B(x)/x+\int_1^x B(t)t^{-2}\,\mathrm dt$。代入 $B(t)$，得到 $\log x/\zeta(2)+O(1)$，因为余项积分受 $\int_1^\infty t^{-3/2}\,\mathrm dt$ 控制。故 $A(x)=x\log x/\zeta(2)+O(x)$。这条证明不保留线性项的精确系数，亦不声称得到 (104.3) 的更小误差。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

**练习 104.3 解。** 由 (104.2)，分子是 $(\log N)^3/(6\zeta(2))+O((\log(2N))^2)$。第五章表明平方之前的平均为 $\log N+(2\gamma-1)+O(N^{-1/2})$，故平方与 $(\log N)^2$ 的比趋于一。分子、分母均除去各自的主项，所得比的修正趋于一，故原比渐近于 $\log N/(6\zeta(2))$。这是在不断扩大样本范围时两种平均量的比较，不控制特定 $n$ 的 $\tau(n)$；例如任意素数处 $\tau(p)=2$，与二阶矩的增长并无矛盾。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

**练习 104.4 解。** 在每个素数幂上，$\sum_{u^2\mid n}\mu(u)$ 的局部值为一（指数零或一）或 $1-1=0$（指数至少二），故 $\mu^2=\eta*1$。将其作两次卷积并用 $1*1=d_2$，得到 $w=d_2*\eta*\eta$，其中卷积的结合律来自按 $n$ 的三重有序因子分组。故
$$
 \sum_{n\le x}w(n)=
 \sum_{ab\le\sqrt x}\mu(a)\mu(b)D_2(x/(ab)^2).
$$
除以 $x\log x$（$x\ge2$），每个固定 $a,b$ 的项趋于 $\mu(a)\mu(b)/(a^2b^2)$。由 $D_2(y)=O(y\log(2y))$，归一化的项绝对值统一不超过常数乘 $1/(a^2b^2)$（对 $ab>\sqrt x$ 取零）。这一双重级数绝对收敛，故可先取有限截断再去掉截断。极限为 $(\sum_a\mu(a)/a^2)^2=1/\zeta(2)^2$。

</div>

<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

**练习 104.5 解。** $Q_k=\eta*d_k$ 为乘法函数。在 $p^0,p^1$ 处取值分别为一与 $k$；在 $p^j$（$j\ge2$）处为 $\binom{j+k-1}{k-1}-\binom{j+k-3}{k-1}$，因二项式系数固定下标时随上标非减，故非负。由每个正整数的素因子分解得到全体非负。

对 $n\le x$ 求和，再除以 $x(\log x)^{k-1}$，所得项为 $\mu(u)D_k(x/u^2)/(x(\log x)^{k-1})$（$u>\sqrt x$ 取零）。每个固定 $u$ 的极限由 (103.4) 给出 $\mu(u)/(u^2(k-1)!)$。当 $x\ge2$，同一公式还给 $D_k(y)=O_k(y(\log(2y))^{k-1})$（$y\ge1$），故归一化项绝对值不超过常数乘 $u^{-2}$。取有限截断与统一尾项的极限，得到 $1/((k-1)!\zeta(2))$；当 $k=2$ 正好是 (104.3) 的对数主系数。

</div>

## 第一百零五章

<div data-mb-solution="ch105-ex01-answer" data-mb-for="ch105-ex01">

**练习 105.1 解。** 交错数列的部分和在整数端点只能取零或一，故命题 105.1 可用 $\alpha=0$，得到所需收敛及全纯性。对 $\operatorname{Re}s>1$，原级数绝对收敛，可从 $\zeta(s)$ 中减去两倍的偶数项：
$$
 \eta(s)=\zeta(s)-2\sum_{n\ge1}(2n)^{-s}
 =(1-2^{1-s})\zeta(s).
$$
在 $s=1$ 的邻域，$1-2^{1-s}=(s-1)\log2+O((s-1)^2)$；又由 (105.4)，$\zeta(s)=1/(s-1)+O(1)$。从实轴右侧令 $s\downarrow1$，等式右端趋于 $\log2$；左端由已经证明的全纯性连续趋于 $\eta(1)$，故 $\eta(1)=\log2$。

</div>

<div data-mb-solution="ch105-ex02-answer" data-mb-for="ch105-ex02">

**练习 105.2 解。** 对 $n\ge1$，$n\le x<n+1$ 时 $\{x\}=x-n$，从而
$$
 \int_n^{n+1}\frac{x-n}{x^2}\,\mathrm dx
 =\log((n+1)/n)-\frac1{n+1}.
$$
对 $n=1$ 至 $m$ 求和得到 $\log(m+1)-H_{m+1}+1$，趋于 $1-\gamma$。原积分也由 $0\le\{x\}\le1$ 和 $x^{-2}$ 的可积性保证收敛，所以确为该值。由 (105.4)，$\zeta(s)-1/(s-1)=1-s\int_1^\infty\{x\}x^{-s-1}\,\mathrm dx$；积分在 $\operatorname{Re}s>0$ 全纯，代入一得到 $1-(1-\gamma)=\gamma$。

</div>

<div data-mb-solution="ch105-ex03-answer" data-mb-for="ch105-ex03">

**练习 105.3 解。** 第六章的计数给 $A(x)=x/\zeta(2)+O(\sqrt x)$，所以定理 105.2 适用于 $\theta=1/2,c=1/\zeta(2)$。级数延拓至 $\operatorname{Re}s>1/2$，其在一处是一阶极点，留数为 $1/\zeta(2)$。另一方面，$\mu(n)^2=\sum_{u^2\mid n}\mu(u)$，在 $\operatorname{Re}s>1$ 内将绝对收敛双重级数重排，
$$
 \sum_{n\ge1}\frac{\mu(n)^2}{n^s}
 =\zeta(s)\sum_{u\ge1}\frac{\mu(u)}{u^{2s}}
 =\frac{\zeta(s)}{\zeta(2s)} .
$$
最后等式由将 $\zeta(2s)$ 与倒数 Möbius 级数相乘再按指标分组得到一，在这里两级数均绝对收敛，故可相除。

</div>

<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

**练习 105.4 解。** 从 (105.2) 减去 (105.1)，精确差为
$$
 -A(X)X^{-s}+s\int_X^\infty A(x)x^{-s-1}\,\mathrm dx.
$$
由 $|A(x)|\le Cx^\alpha$，其绝对值至多
$$
 C X^{\alpha-\sigma}\left(1+\frac{|s|}{\sigma-\alpha}\right).
$$
在任何紧子集上可取统一的 $\varepsilon>0$ 使 $\sigma-\alpha\ge\varepsilon$，同时 $|s|$ 有有限上界。因此该式由常数乘 $X^{-\varepsilon}$ 控制，一致趋于零。

</div>

<div data-mb-solution="ch105-ex05-answer" data-mb-for="ch105-ex05">

**练习 105.5 解。** 由 $A(x)=cx^\beta+R(x)$、$R=O(x^\theta)$ 可先在 $\operatorname{Re}s>\beta$ 用 (105.2)。主项积分为 $cs\int_1^\infty x^{\beta-s-1}\,\mathrm dx=cs/(s-\beta)$，所以延拓至 $\operatorname{Re}s>\theta$ 时可能有极点 $s=\beta$，其留数为 $c\beta$（$c=0$ 时极点消失）。对完全平方数的指示，$A(x)=\lfloor\sqrt x\rfloor=x^{1/2}+O(1)$，故 $c=1,\beta=1/2,\theta=0$，留数 $1/2$。原级数在右侧等于 $\sum_{m\ge1}m^{-2s}=\zeta(2s)$；利用 (105.4) 在一处的留数，$\zeta(2s)$ 在 $s=1/2$ 的留数也为 $1/2$，与主项剥离公式完全相符。

</div>

## 第一百零六章

<div data-mb-solution="ch106-ex01-answer" data-mb-for="ch106-ex01">

**练习 106.1 解。** 对实数 $\sigma$，原级数为 $\sum_{m\ge1}m^{-2\sigma}$，根据正项幂倒数级数的积分比较，在 $2\sigma>1$ 时收敛，在 $2\sigma\le1$ 时发散。因此横坐标为 $1/2$。第 105.5 题给出的延拓在该点有非零留数 $1/2$，因而不是全纯点；这也与定理 106.1 对非负系数的结论一致。

</div>

<div data-mb-solution="ch106-ex02-answer" data-mb-for="ch106-ex02">

**练习 106.2 解。** 对正实数 $s$ 用 (106.1)，导数为
$$
 -\log2\sum_{j\ge0}\frac{j}{(j+1)^2}2^{-js}.
$$
这些非负项在 $s\downarrow0$ 时逐项增加到 $j/(j+1)^2$。对 $j\ge1$，$j/(j+1)^2\ge1/(4j)$，故极限项的级数发散。给定任意大界，先取有限个极限项使其和超过该界，再取足够小的正 $s$，使同一有限段也超过该界。因此负导数趋于负无穷。然而若函数在零处有全纯延拓，延拓导数在零附近连续且有限，并与正实轴上原函数的导数一致，矛盾。

</div>

<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

**练习 106.3 解。** 对实数 $s>0$，等比公比 $-2^{-s}$ 的绝对值小于一，级数收敛；对 $s\le0$，在 $n=2^j$ 处的项绝对值 $2^{-js}\ge1$，故项不趋零，不可能普通收敛。因此横坐标为零。在右半平面内其和是 $1/(1+2^{-s})$，这个函数在零处分母为二，因此存在一个以零为心的非零半径圆盘，分母不为零、函数全纯。定理 106.1 假定所有系数非负，而这里 $a_{2^j}$ 交错变号，向左展开的两重级数不能用非负项的重排论证，故没有矛盾。

</div>

<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

**练习 106.4 解。** 由于 $A(x)\to\infty$，充分大时 $\log A(x)\ge0$，故 $\beta\ge0$。对任何 $\sigma>\beta$，取 $\alpha$ 严格在两者之间。上极限的定义给充分大时 $\log A(x)/\log x\le\alpha$，亦即 $A(x)\le x^\alpha$；增加常数后该界在 $x\ge1$ 上统一成立。由命题 105.1，原级数在这样的实数 $\sigma$ 收敛，所以横坐标不大于 $\beta$。

若 $\beta>0$，取 $0\le\sigma<\beta$ 并选择 $0<\varepsilon<\beta-\sigma$。存在趋于无穷的实数列 $X_j$ 使 $A(X_j)\ge X_j^{\sigma+\varepsilon}$。因为系数非负，
$$
 \sum_{n\le X_j}a_n n^{-\sigma}\ge X_j^{-\sigma}A(X_j)
 \ge X_j^\varepsilon\longrightarrow\infty.
$$
若 $\sigma<0$，则 $n^{-\sigma}\ge1$，部分和不小于 $A(x)$，仍发散。这条负指数论证也适用于 $\beta=0$，所以此时任何 $\sigma<\beta$ 都发散。于是横坐标不小于 $\beta$，两向合并得到等式。边界 $\sigma=\beta$ 本身是否收敛未由该判据决定。

</div>

<div data-mb-solution="ch106-ex05-answer" data-mb-for="ch106-ex05">

**练习 106.5 解。** 在任意复平面的紧子集上取 $M\ge0$ 使 $\operatorname{Re}s\ge-M$，则 $|n^{-s}/n!|\le n^M/n!$。后一级数收敛，因为相邻项之比为 $(1+1/n)^M/(n+1)\to0$。因此原级数在任意紧集绝对一致收敛，由全纯函数级数的局部一致收敛定理，其和为整函数。对任意实数指数都是收敛的，所以 $\sigma_c=-\infty$，定理 106.1 的有限横坐标假设不成立。

</div>

## 第一百零七章

<div data-mb-solution="ch107-ex01-answer" data-mb-for="ch107-ex01">

**练习 107.1 解。** 此时 $-1>1-3=-2$，故 (107.3) 的积分表示可用。前两项是 $1/(-1-1)+1/2=0$。二阶项为 $B_2\cdot(-1)/2!=-1/12$；三阶项有 $B_3=0$，并且 $(-1)_2=(-1)\cdot0=0$，故为零。余项因子 $(-1)_3=0$，而 $I_3(-1)$ 绝对收敛，故余项严格为零。最终 $\zeta(-1)=-1/12$。

</div>

<div data-mb-solution="ch107-ex02-answer" data-mb-for="ch107-ex02">

**练习 107.2 解。** $B_4=-1/30,B_5=0,B_6=1/42$，代入 (107.4) 分别给 $\zeta(-3)=1/120$、$\zeta(-4)=0$、$\zeta(-5)=-1/252$。这些代入均在相应阶延拓中进行；原 Dirichlet 级数在这些点都不收敛。

</div>

<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

**练习 107.3 解。** 在每个区间 $(j,j+1)$ 上，$\widetilde B_2'=2\widetilde B_1$。取从一到整数 $K$ 的有限积分，分部积分给
$$
 \int_1^K\widetilde B_1(x)x^{-s-1}\,\mathrm dx
 =\frac{B_2K^{-s-1}-B_2}{2}
 +\frac{s+1}2\int_1^K\widetilde B_2(x)x^{-s-2}\,\mathrm dx.
$$
内部各区间的边界贡献只取决于被微分的原函数 $\widetilde B_2$，而 $B_2(1)=B_2(0)$，所以相消；$\widetilde B_1$ 自己的跳跃不产生附加项。当 $\operatorname{Re}s>0$ 时两个积分都绝对收敛，且上端边界趋零，由此得到所给恒等式。单独的 $I_2$ 还可在 $\operatorname{Re}s>-1$ 定义，但这并不自动增加原 $I_1$ 积分的绝对收敛范围。

</div>

<div data-mb-solution="ch107-ex04-answer" data-mb-for="ch107-ex04">

**练习 107.4 解。** 在 $[0,1]$，$B_2(x)=(x-1/2)^2-1/12$，最小值 $-1/12$，最大值 $1/6$，故绝对值不超过 $1/6$。若 $\sigma=\operatorname{Re}s>-1$，
$$
 |I_2(s)|\le\tfrac16\int_1^\infty x^{-\sigma-2}\,\mathrm dx=\frac1{6(\sigma+1)} .
$$
乘上余项因子 $|s(s+1)|/2$ 即得上界。对 $s=2$，(107.3) 的显式部分为 $1+1/2+2/12=5/3$，余项绝对值不超过 $6/(12\cdot3)=1/6$。所以 $\zeta(2)\in[3/2,11/6]$。这里只追求有限阶积分的严格区间，不需先知道 $\zeta(2)=\pi^2/6$。

</div>

<div data-mb-solution="ch107-ex05-answer" data-mb-for="ch107-ex05">

**练习 107.5 解。** 对 $j\ge1$，$\zeta(-2j)=-B_{2j+1}/(2j+1)=0$，因为所有大于一的奇阶 Bernoulli 数都消失。对负奇整数 $-(2j-1)$，延拓值是 $-B_{2j}/(2j)$。由 (94.3)，偶数阶 Bernoulli 数的最简分母含素数二（三同样出现），因为 $2-1\mid 2j$；故其分母大于一，不可能等于零（零的最简分母为一）。因而负奇整数处的 zeta 值非零。这里既未推出负偶点的零重数，也未判断其他位置的零点。

</div>

## 第一百零八章

<div data-mb-solution="ch108-ex01-answer" data-mb-for="ch108-ex01">

**练习 108.1 解。** 对 $r=3$，(108.3) 给 $\zeta(6)=(2\pi)^6/(2\cdot6!\cdot42)=\pi^6/945$。对 $r=4$，符号 $(-1)^5=-1$ 抵消 $B_8=-1/30$ 的负号，得 $\zeta(8)=(2\pi)^8/(2\cdot8!\cdot30)=\pi^8/9450$。

</div>

<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

**练习 108.2 解。** 对任何 $r\ge1$，$\cos(2\pi k\cdot\tfrac12)=(-1)^k$。偶数项的倒数和为 $2^{-2r}\zeta(2r)$，奇数项的倒数和为 $(1-2^{-2r})\zeta(2r)$，带入符号得
$$
 \sum_{k\ge1}\frac{(-1)^k}{k^{2r}}=(2^{1-2r}-1)\zeta(2r).
$$
偶阶 Fourier 展开在 $x=0$、$1/2$ 的前因子相同，代入两式得 $B_{2r}(1/2)=(2^{1-2r}-1)B_{2r}$。重组合法，因为绝对和被 $\sum_k k^{-2r}<\infty$ 控制。

</div>

<div data-mb-solution="ch108-ex03-answer" data-mb-for="ch108-ex03">

**练习 108.3 解。** 对奇数 $k$，$\cos(\pi k/2)=0$；对 $k=2j$，余弦为 $(-1)^j$。所以所求和是
$$
 2^{-2r}\sum_{j\ge1}\frac{(-1)^j}{j^{2r}}
 =2^{-2r}(2^{1-2r}-1)\zeta(2r).
$$
当 $r=1$，它等于 $-\zeta(2)/8=-\pi^2/48$。另一方面 $B_2(1/4)=1/16-1/4+1/6=-1/48$，而二阶 Fourier 公式前因子为 $1/\pi^2$，故原和也等于 $\pi^2 B_2(1/4)=-\pi^2/48$，与按奇偶分组一致。

</div>

<div data-mb-solution="ch108-ex04-answer" data-mb-for="ch108-ex04">

**练习 108.4 解。** 在 $m=2r+1$ 时，负频率分母比正频率多一个负号，所以成对指数之差为 $2i\sin(2\pi kx)$。由于 $i^{2r+1}=(-1)^r i$，(108.2) 给
$$
 \widetilde B_{2r+1}(x)
 =\frac{(-1)^{r+1}2(2r+1)!}{(2\pi)^{2r+1}}
   \sum_{k\ge1}\frac{\sin(2\pi kx)}{k^{2r+1}}.
$$
令 $r=1,x=1/4$，偶数频率正弦全零，奇数频率 $k=2j+1$ 的正弦为 $(-1)^j$。由 (93.3)，$B_3(x)=x^3-3x^2/2+x/2$，所以 $B_3(1/4)=3/64$。正弦级数前因子此时为 $3/(2\pi^3)$，故所求和等于 $(2\pi^3/3)(3/64)=\pi^3/32$。

</div>

<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

**练习 108.5 解。** 因 $B_m$ 在 $[0,1]$ 为实值，平方积分也是绝对值平方的积分。由 (108.2) 的一致收敛，有限部分和的绝对值平方也一致收敛；对每个有限部分和，以指数的积分正交展开，得到积分等于各频率系数的绝对值平方之和。令截断趋于无穷，得
$$
 \int_0^1 B_m(x)^2\,\mathrm dx
 =\frac{2(m!)^2}{(2\pi)^{2m}}\zeta(2m)
 =(-1)^{m+1}\frac{(m!)^2}{(2m)!}B_{2m},
$$
其中最后一步用 (108.3)。对 $m=2$，右边为 $-(4/24)(-1/30)=1/180$。直接展开有
$$
 (x^2-x+1/6)^2=x^4-2x^3+\tfrac43x^2-\tfrac13x+\tfrac1{36},
$$
积分为 $1/5-1/2+4/9-1/6+1/36=1/180$，核对无误。

</div>

## 第一百零九章

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

**练习 109.1 解。** 由 (109.3) 与 $B_1(a)=a-1/2$、$B_2(a)=a^2-a+1/6$，
$$
 \zeta(0,a)=1/2-a,\qquad
 \zeta(-1,a)=-\tfrac12(a^2-a+1/6).
$$
取 $a=1/2$，分别得到零和 $1/24$。另一方面 (109.5) 给 $\zeta(s,1/2)=(2^s-1)\zeta(s)$，所以在零处得到 $(1-1)\zeta(0)=0$，在负一处得到 $(-1/2)\zeta(-1)=1/24$，完全一致。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

**练习 109.2 解。** 由 (109.4)，所求差是 $-(1/2)^2=-1/4$。直接用 $B_3(x)=x^3-3x^2/2+x/2$，计算 $B_3(1/2)=0$、$B_3(3/2)=3/4$，因此由 (109.3) 的差恰为 $-(3/4-0)/3=-1/4$。

</div>

<div data-mb-solution="ch109-ex03-answer" data-mb-for="ch109-ex03">

**练习 109.3 解。** 在 (109.5) 取 $s=-1,h=3$，并将每个特殊值换为 $-B_2/2$，得
$$
 B_2(a/3)+B_2((a+1)/3)+B_2((a+2)/3)=\tfrac13 B_2(a).
$$
当 $a=1$ 时，左侧三个值分别为 $-1/18,-1/18,1/6$，因此和为 $1/18$；右边为 $\tfrac13\cdot1/6=1/18$，核对成立。

</div>

<div data-mb-solution="ch109-ex04-answer" data-mb-for="ch109-ex04">

**练习 109.4 解。** 两个 Hurwitz zeta 只有同一个可能极点 $s=1$，且均为一阶留数一，因此相减可除去该极点，得到整函数。对直接差值级数，设 $A=\min(a,b)>0$、$B=\max(a,b)$。由沿实参数求导，
$$
 |(n+a)^{-s}-(n+b)^{-s}|
 \le |s|\int_A^B(n+t)^{-\operatorname{Re}s-1}\,\mathrm dt .
$$
在任一 $\operatorname{Re}s>0$ 的紧子集，取统一的 $\varepsilon>0$ 使实部大于等于 $\varepsilon$，同时 $|s|$ 有统一界。对 $n\ge1$，右边被常数乘 $n^{-1-\varepsilon}$ 控制；$n=0$ 的单个项已定义良好。故直接差值级数绝对且局部一致收敛为全纯函数。它在 $\operatorname{Re}s>1$ 与原差一致，由连通半平面内的恒等定理，在 $\operatorname{Re}s>0$ 也与该整函数的限制相符。

</div>

<div data-mb-solution="ch109-ex05-answer" data-mb-for="ch109-ex05">

**练习 109.5 解。** 有
$$
 |I_m(s,a)|\le M_m\int_0^\infty(x+a)^{-\sigma-m}\,\mathrm dx
 =\frac{M_m a^{1-\sigma-m}}{\sigma+m-1},
$$
此处 $\sigma+m>1$ 保证积分在无穷远收敛，$a>0$ 保证下端没有奇性。因此 (109.2) 最后余项绝对值不超过 $|(s)_m|M_m a^{1-\sigma-m}/[m!(\sigma+m-1)]$。当 $a=1$ 时，底数的幂次因子化为一，而剩余各因子与第 107 章完全一致；例如 $m=2,M_2=1/6$ 时给 $|s(s+1)|/[12(\sigma+1)]$。

</div>

## 第一百一十章

<div data-mb-solution="ch110-ex01-answer" data-mb-for="ch110-ex01">

**练习 110.1 解。** $-1\equiv2\pmod3$，故 $\chi(-1)=-1$，$n=2$ 偶数与之不匹配，得到 $L(-1,\chi)=0$。对 $n=1$，$B_1(1/3)=-1/6,B_1(2/3)=1/6$，所以 $B_{1,\chi}=-1/3$，$L(0,\chi)=1/3$。对 $n=3$，$B_3(1/3)=1/27,B_3(2/3)=-1/27$，故 $B_{3,\chi}=9(2/27)=2/3$，$L(-2,\chi)=-2/9$。

</div>

<div data-mb-solution="ch110-ex02-answer" data-mb-for="ch110-ex02">

**练习 110.2 解。** 对模 $p$ 的主特征，原级数在右侧绝对收敛，删除 $p$ 的倍数恰为 $\zeta(s)-p^{-s}\zeta(s)$，得到 $(1-p^{-s})\zeta(s)$。两边通过延拓一致。因 $1-p^{-1}>0$ 而 $\zeta(s)$ 在一的留数为一，所以留数为 $1-p^{-1}$。在零处 $1-p^0=0$ 且 zeta 无极点，故 $L(0,\chi_0)=0$。在负一处，
$$
 L(-1,\chi_0)=(1-p)(-1/12)=(p-1)/12.
$$
当 $p=2$，依次为留数 $1/2$、$L(0)=0$、$L(-1)=1/12$。

</div>

<div data-mb-solution="ch110-ex03-answer" data-mb-for="ch110-ex03">

**练习 110.3 解。** $-1\equiv4\pmod5$，故其为偶特征，$n=1$ 与奇偶不合，$L(0,\chi)=0$。用 $B_2(x)=x^2-x+1/6$，在 $a=1,2,3,4$ 处的 $B_2(a/5)$ 依次为 $1/150,-11/150,-11/150,1/150$。依特征值加权，和为 $24/150=4/25$，再乘五得 $B_{2,\chi}=4/5$。由 (110.4) 得 $L(-1,\chi)=-2/5$。

</div>

<div data-mb-solution="ch110-ex04-answer" data-mb-for="ch110-ex04">

**练习 110.4 解。** 形式级数 $t/(e^{qt}-1)$ 的常数项是 $1/q$，所以 $B_{0,\chi}=q^{-1}\sum_{a=1}^q\chi(a)$，对非主特征为零，对主特征为 $\varphi(q)/q$。将 $t$ 换成 $-t$，单项
$$
 \frac{-t e^{-at}}{e^{-qt}-1}
 =\frac{t e^{(q-a)t}}{e^{qt}-1}.
$$
当 $q>1$ 时 $a=q$ 项的权重为零，在剩下的 $1\le a\le q-1$ 令 $b=q-a$，则 $\chi(a)=\chi(-1)\chi(b)$，所以 $G_\chi(-t)=\chi(-1)G_\chi(t)$。比较 $t^n/n!$ 的系数，有 $(-1)^n B_{n,\chi}=\chi(-1)B_{n,\chi}$，故奇偶不匹配时该系数为零；对 $n\ge1$ 结合 (110.4) 得同一特殊值判据。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

**练习 110.5 解。** $\psi$ 在模六的非单位余数上为零，在单位余数上为模三特征的限制，故是所述模六特征。对 $\operatorname{Re}s>1$，它的级数从 $\chi$ 的级数中删去偶数项：
$$
 \sum_{m\ge1}\chi(2m)(2m)^{-s}=\chi(2)2^{-s}L(s,\chi)=-2^{-s}L(s,\chi).
$$
故 $L(s,\psi)=(1+2^{-s})L(s,\chi)$，并由延拓在其他点相同。第 110.1 题给 $L(0,\chi)=1/3,L(-2,\chi)=-2/9$，因而 $L(0,\psi)=2/3$、$L(-2,\psi)=-10/9$。删去的偶数项在原级数中有特征符号负一，这就是因子为加号的原因。

</div>

## 第一百一十一章

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

**练习 111.1 解。** 取 $t=1/9$ 代入 (111.3)，参数 $1/t=9$，前因子 $t^{-1/2}=3$，故 $\Theta(1/9)=3\Theta(9)$。由本章的大参数几何级数界，
$$
 0\le\Theta(1/9)-3\le\frac{6e^{-9\pi}}{1-e^{-9\pi}}.
$$
参数九来自变换的倒数，而三来自平方根前因子，两者是不同的部分。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

**练习 111.2 解。** 在 $x=1/2$ 有 $e^{2\pi ikx}=(-1)^k$，故右侧中 $k=0,\pm1$ 的三项为 $t^{-1/2}(1-2e^{-\pi/t})$。对整数 $k\ge2$，因 $k^2\ge4+(k-2)$，其余项去掉符号后的和不超过
$$
 2\sum_{k\ge2}e^{-\pi k^2/t}
 \le\frac{2e^{-4\pi/t}}{1-e^{-\pi/t}}.
$$
当 $0<t\le1$ 时分母至少 $1-e^{-\pi}>0$，所以括号中的误差为 $O(e^{-4\pi/t})$，得到所求。

</div>

<div data-mb-solution="ch111-ex03-answer" data-mb-for="ch111-ex03">

**练习 111.3 解。** 由 (111.2) 将正负频率配对，得
$$
 G_t(x)=t^{-1/2}\left(1+2\sum_{k\ge1}e^{-\pi k^2/t}\cos(2\pi kx)\right).
$$
每个权重为正，余弦至多为一，所以 $G_t(x)\le G_t(0)=\Theta(t)$。整数点每项余弦都为一，确实取到等号；若 $x$ 非整数，$k=1$ 的余弦严格小于一，其余项皆不超过一，因此总和严格较小。级数绝对收敛使上述逐项比较合法。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

**练习 111.4 解。** 每个多维项恰为各坐标高斯项的乘积且非负。对有限坐标立方盒先分离求和，令盒边长趋于无穷，非负项单调求和得到 $\Theta_d(t)=\Theta(t)^d<\infty$。因此 (111.3) 对每个坐标取一次，得 $\Theta_d(t)=t^{-d/2}\Theta(1/t)^d=t^{-d/2}\Theta_d(1/t)$。

</div>

<div data-mb-solution="ch111-ex05-answer" data-mb-for="ch111-ex05">

**练习 111.5 解。** 在任意闭区间 $[a,b]\subset(0,\infty)$，各项导数的绝对值不超过 $\pi n^2e^{-\pi a n^2}$，该序列可求和，故导数级数一致收敛。原级数同样一致收敛，逐项求导得到 $\Theta'(t)=-\pi\sum_n n^2 e^{-\pi t n^2}$。对 (111.3) 求导，
$$
 \Theta'(t)=-\tfrac12t^{-3/2}\Theta(1/t)
            -t^{-5/2}\Theta'(1/t).
$$
取 $t=1$，得 $2\Theta'(1)=-\Theta(1)/2$，即 $\Theta'(1)=-\Theta(1)/4$。代回导数级数恰得所求。

</div>

## 第一百一十二章

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

**练习 112.1 解。** 由定义 $\Gamma(1)=\int_0^\infty e^{-u}\,\mathrm du=1$。对 $z=1/2$，令 $u=\pi v^2$，其中 $v>0$；于是
$$
 \Gamma(1/2)=2\sqrt\pi\int_0^\infty e^{-\pi v^2}\,\mathrm dv=\sqrt\pi,
$$
最后由高斯积分为一及其偶性。乘子 $\pi^{-s/2}\Gamma(s/2)$ 在一处全纯，且取值 $\pi^{-1/2}\sqrt\pi=1$。因此它乘 zeta 后保留了 zeta 在一的留数，仍为一。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

**练习 112.2 解。** 递推式给 $\Gamma(s/2)=\Gamma(1+s/2)/(s/2)$。分子的全纯值在 $s=0$ 为 $\Gamma(1)=1$，故 $\Gamma(s/2)=2/s+O(1)$。由第 107 章，$\zeta(s)$ 在零处全纯且值为 $-1/2$，乘子 $\pi^{-s/2}$ 亦全纯且值为一。所以 $\Lambda(s)=-1/s+O(1)$，留数恰 $-1$，与 (112.2) 相符。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

**练习 112.3 解。** $\Gamma(2)=\Gamma(1)=1$，$\zeta(4)=\pi^4/90$，故 $\Lambda(4)=\pi^{-2}\cdot1\cdot\pi^4/90=\pi^2/90$。递推两次，
$$
 \Gamma(-3/2)=\frac{\Gamma(1/2)}{(-1/2)(-3/2)}=\frac{4\sqrt\pi}{3}.
$$
再用 $\zeta(-3)=1/120$，得 $\Lambda(-3)=\pi^{3/2}\cdot(4\sqrt\pi/3)\cdot(1/120)=\pi^2/90$。两个参数正好是 $s=4$ 与 $1-s=-3$，数值核对一致。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

**练习 112.4 解。** 式 (112.2) 的积分部分是整函数，记为 $J(s)$。直接相乘，
$$
 \xi(s)=\tfrac12s(s-1)\left(\frac1{s-1}-\frac1s\right)
         +\tfrac12s(s-1)J(s)
        =\tfrac12+\tfrac12s(s-1)J(s).
$$
所以零、一处的值都为 $1/2$。因为 $\xi$ 全纯，函数等式 $\xi(s)=\xi(1-s)$ 可求导，链式法则给 $\xi'(s)=-\xi'(1-s)$；取 $s=0$，得 $\xi'(0)=-\xi'(1)$。

</div>

<div data-mb-solution="ch112-ex05-answer" data-mb-for="ch112-ex05">

**练习 112.5 解。** $\Lambda$ 的极点只有零与一，所以在 $s=1/2$ 的一个邻域内全纯。令 $g(z)=\Lambda(1/2+z)$，由 (112.3) 得 $g(z)=g(-z)$。比较两边在零处的 Taylor 系数，奇数次项满足 $c_j=-c_j$，必为零。因此每个奇数阶导数为零。但零次系数在该关系下满足 $c_0=c_0$，没有额外约束；例如恒等于一的全纯函数也具有同样中心对称性，却不在中心为零。故只凭这条对称方程不能断定中心处是否为零。

</div>

## 第一百一十三章

<div data-mb-solution="ch113-ex01-answer" data-mb-for="ch113-ex01">

**练习 113.1 解。** 模三的唯一真因子为一；若下降到模一，则单位余数上的值都为一，与 $\chi(2)=-1$ 矛盾，故原始。由于 $-1\equiv2\pmod3$，其 $\epsilon=1$。Gauss 和为 $e(1/3)-e(2/3)=2i\sin(2\pi/3)=i\sqrt3$，所以 $W_\chi=i\sqrt3/(i\sqrt3)=1$。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

**练习 113.2 解。** 模八的单位群由 $-1,5$ 生成且二者各自二阶；所述赋值 $\chi(-1)=1,\chi(5)=-1$ 确给出群特征。它不是模四单位群特征的提升，因为五约化成模四的一，而特征值为负一。模二与模一的下降都将通过模四，故也不可能下降，原始成立。$\chi(-1)=1$ 给 $\epsilon=0$。Gauss 和为
$$
 e(1/8)+e(7/8)-e(3/8)-e(5/8)
 =2\cos(\pi/4)-2\cos(3\pi/4)=\sqrt8.
$$
所以 $W_\chi=\sqrt8/\sqrt8=1$。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

**练习 113.3 解。** 模四主特征在余数一及三上取一，故 $T_\chi(1)=e(1/4)+e(3/4)=i-i=0$，而 $T_\chi(2)=e(2/4)+e(6/4)=-2$，不为零。频率二不是单位，因而 $\bar\chi(2)=0$；若误用 (113.1)，会得到错误的零值。该特征从模一提升而来，原始性不成立，恰缺少证明非单位频率消失所需的非平凡核特征。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

**练习 113.4 解。** 写 $\alpha=1/2+\epsilon$，由于 $\bar\chi=\chi$、$W_\chi=1$，交换式为 $\Theta_\chi(t)=t^{-\alpha}\Theta_\chi(1/t)$。导数级数在任何紧区间 $0<a\le t\le b$ 被常数乘 $|n|^{\epsilon+2}e^{-\pi a n^2/q}$ 绝对一致控制，故可逐项求导。在 $t=1$ 对交换式求导得
$$
 2\Theta_\chi'(1)=-\alpha\Theta_\chi(1).
$$
而 $\Theta_\chi'(1)=-(\pi/q)\sum_{n\in\mathbb Z}n^{\epsilon+2}\chi(n)e^{-\pi n^2/q}$，整理即
$$
 \sum_{n\in\mathbb Z}n^{\epsilon+2}\chi(n)e^{-\pi n^2/q}
 =\frac{q}{2\pi}(\tfrac12+\epsilon)\Theta_\chi(1).
$$

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

**练习 113.5 解。** 模五的单位群由二生成，依次是 $1,2,4,3$，其特征值依次为 $1,i,-1,-i$。该特征非平凡，模五唯一真因子为一，故原始。由于 $\chi(4)=-1$，为奇特征。把相反余数配对，
$$
 \tau_\chi=e(1/5)-e(4/5)+i[e(2/5)-e(3/5)]
 =2i\sin(2\pi/5)-2\sin(4\pi/5).
$$
于是
$$
 W_\chi=\frac{2\sin(2\pi/5)+2i\sin(4\pi/5)}{\sqrt5}.
$$
其虚部严格为正，所以不为实数；模长一已由 (113.1) 保证。

</div>

## 第一百一十四章

<div data-mb-solution="ch114-ex01-answer" data-mb-for="ch114-ex01">

**练习 114.1 解。** 由第 113.1 题，$\epsilon=1$、$W_\chi=1$、$\bar\chi=\chi$。第 110.1 题给 $L(0,\chi)=1/3$。所以 $\Lambda(0,\chi)=\sqrt{3/\pi}\Gamma(1/2)/3=1/\sqrt3$，而 $\Lambda(1,\chi)=(3/\pi)L(1,\chi)$。两者相等推出 $L(1,\chi)=\pi/(3\sqrt3)$。直接从有限几何和，
$$
 \frac1{1+x+x^2}
 =\sum_{j=0}^{M-1}(x^{3j}-x^{3j+1})+
 \frac{x^{3M}}{1+x+x^2}.
$$
在 $[0,1]$ 上最后一项的积分绝对值不超过 $1/(3M+1)$。令 $M\to\infty$，积分即为 $L(1,\chi)$。将分母配方为 $(x+1/2)^2+3/4$，直接求积分得
$$
 \frac2{\sqrt3}\bigl[\arctan((2x+1)/\sqrt3)\bigr]_0^1
 =\frac2{\sqrt3}(\pi/3-\pi/6)=\frac{\pi}{3\sqrt3}.
$$

</div>

<div data-mb-solution="ch114-ex02-answer" data-mb-for="ch114-ex02">

**练习 114.2 解。** 模五偶实非主特征原始，因模五为素数。其 Gauss 和成对相加为 $2(\cos(2\pi/5)-\cos(4\pi/5))$，严格为正实数；由 (113.1) 的模长公式必等于 $\sqrt5$。故 $\epsilon=0$ 与 $W_\chi=1$。第 110.3 题给 $L(0,\chi)=0$，且 $L$ 是整函数，因此 $L(s,\chi)=sL'(0,\chi)+O(s^2)$。而 $\Gamma(s/2)=2/s+O(1)$，所以完成函数在零处为 $2L'(0,\chi)$。在一处完成函数值是 $(5/\pi)^{1/2}\Gamma(1/2)L(1,\chi)=\sqrt5 L(1,\chi)$。由 (114.2) 相等，推出 $L'(0,\chi)=\sqrt5 L(1,\chi)/2$。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

**练习 114.3 解。** 对任意整数 $j\ge0$，Gamma 递推给
$$
 \Gamma(z)=\frac{\Gamma(z+j+1)}{z(z+1)\cdots(z+j)}.
$$
当 $z=-j$ 时，分子趋于 $\Gamma(1)=1$；分母仅一个因子消失，其他因子的积为 $(-1)^j j!$。所以 $\Gamma(z)$ 在 $-j$ 有一阶极点。令 $z=(s+\epsilon)/2$，在 $s=-\epsilon-2j$ 便有一阶极点。完成函数其余的指数乘子 $(q/\pi)^{(s+\epsilon)/2}$ 在此处全纯且不为零，$L(s,\chi)$ 则全纯；由定理 114.1，三者乘积全纯，所以 $L$ 必在该点具有至少一阶零点以消除极点。这只说明存在零点，不判断精确重数。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

**练习 114.4 解。** 对实 $t>0$，各高斯因子与 $n^\epsilon$ 都为实数，故 $\Theta_{\bar\chi}(t)=\overline{\Theta_\chi(t)}$。在 (114.1) 的绝对收敛全平面积分中取共轭，又有 $\overline{t^{(\bar s+\epsilon)/2-1}}=t^{(s+\epsilon)/2-1}$，得到所述关系。令 $Z=\Lambda(1/2,\chi)$，由 (114.2) 得 $Z=e^{i\theta}\overline Z$。故 $e^{-i\theta/2}Z=e^{i\theta/2}\overline Z$，与其自身共轭相等，所以为实数。取 $\theta$ 的另一个代表只会使该实数整体变号。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

**练习 114.5 解。** 对实特征有 $\bar\chi=\chi$。令 $G(z)=\Lambda(1/2+z,\chi)$，它为整函数，满足 $G(z)=W_\chi G(-z)$。若 $W_\chi=1$，Taylor 展开的奇数阶系数只能为零。若 $W_\chi=-1$，则偶数阶系数为零，包括常数项，于是 $\Lambda(1/2,\chi)=0$。所以负号不仅约束奇偶导数，还条件性地迫使中心函数值消失；单知常数模长一并不能由这一证明推出中心零值。此处仅讨论给定符号时的推论，并未声称出现负号的实原始特征一定存在。

</div>

## 第一百一十五章

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

**练习 115.1 解。** 模五单位群的阶为四；一的阶为一，四的平方为一而四自身不为一，故阶为二。二的平方为四、四次方为一，所以阶为四；三也因平方为四而阶为四。将 $h=4$ 及对应阶代入 (115.2)：
$$
\begin{array}{c|c|ccc}
 p\bmod5&f_p&b_5(p)&b_5(p^2)&b_5(p^4)\\\hline
 1&1&4&10&35\\
 2,3&4&0&0&1\\
 4&2&0&2&3
\end{array}
$$
例如余数四的局部因子为 $(1-X^2)^{-2}$，其 $X^{2k}$ 系数是 $k+1$，而所有奇数次幂的系数为零。

</div>

<div data-mb-solution="ch115-ex02-answer" data-mb-for="ch115-ex02">

**练习 115.2 解。** 任一奇数写成 $2j+1$，平方为 $1+4j(j+1)$，而相邻整数的乘积为偶数，所以平方模八等于一。单位群阶为四，余数一自身阶为一，其他三个单位的阶均为二。素数三、七对应的局部因子为 $(1-X^2)^{-2}$，故 $b_8(3^2)=2$、$b_8(7^4)=3$，相乘得六。十七的余数为一，对应因子为 $(1-X)^{-4}$，所以 $b_8(17^3)=\binom{6}{3}=20$。二整除模数，Euler 乘积没有该局部素因子；故 $b_8(2^r)=0$ 对所有 $r\ge1$ 成立，由乘性知含二的任何正整数系数为零。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

**练习 115.3 解。** Lagrange 群论定理表明每个元素的阶整除 $h$，故有限多个这样的因子的最小公倍数 $e$ 仍整除 $h$。对于任意与 $q$ 互素的正整数 $m$，每个素数 $p\mid m$ 均满足 $f_p\mid e$，于是在 $m^e$ 中的素因子指数 $ev_p(m)$ 是 $f_p$ 的倍数，(115.2) 给 $b_q(m^e)\ge1$。由与 (115.3) 相同的互素调和子列下界，在 $s=1/e$ 处级数发散，所以 $\sigma_c\ge1/e\ge1/h$。模八时非恒等单位的阶都为二，故 $e=2,h=4$，下界由 $1/4$ 改善为 $1/2$。

</div>

<div data-mb-solution="ch115-ex04-answer" data-mb-for="ch115-ex04">

**练习 115.4 解。** 在 $s=1$，唯一的主因子是一阶极点，其余因子均全纯且非零，由 (115.4) 不可能消掉极点，故
$$
 \operatorname*{Res}_{s=1} Z_q(s)=
 \frac{h}{q}\prod_{\chi\ne\chi_0}L(1,\chi).
$$
在原绝对收敛半平面有 $L(\bar s,\bar\chi)=\overline{L(s,\chi)}$，由亚纯恒等定理延伸，因此在实点一（非主因子全纯）有 $L(1,\bar\chi)=\overline{L(1,\chi)}$。设 $\mathcal R$ 为实非主特征集合，$\mathcal C$ 为非实特征中每一共轭对任选其一的集合。乘积可写成
$$
 \frac{h}{q}\prod_{\chi\in\mathcal R}L(1,\chi)
                  \prod_{\chi\in\mathcal C}|L(1,\chi)|^2.
$$
每个实因子严格正，由定理 115.2；各复模长平方也严格正，$h/q>0$，所以整个留数严格正。空乘积依通常约定等于一。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

**练习 115.5 解。** 在 $\operatorname{Re}s>1$，两种模数的特征在 $p\nmid q$ 处相等；$p\mid d$ 处二者均为零；只有 $p\mid q$ 且 $p\nmid d$ 时模 $q$ 特征值为零，而原始特征值非零。从原始 Euler 乘积中删去最后一类局部逆因子，得到
$$
 L(s,\chi)=L(s,\chi^\ast)
             \prod_{p\mid q,\ p\nmid d}(1-\chi^\ast(p)p^{-s}).
$$
由于 $\chi^\ast$ 非主，提升后也非主（约化满射），两个 L 函数都整，右侧其余因子也整。由恒等定理，此等式在 $s=1$ 成立。且 $|\chi^\ast(p)/p|=1/p<1$，有限因子均不为零。对模十二提升模四的奇特征，仅删去素数三；其模四值为负一，故 $L(1,\chi)=(1+1/3)\pi/4=\pi/3$。

</div>

## 第一百一十六章

<div data-mb-solution="ch116-ex01-answer" data-mb-for="ch116-ex01">

**练习 116.1 解。** 对实 $s>1$，模四非主实特征使 $\ell_\chi(s)$ 为实，且 $e^{\ell_\chi(s)}=L(s,\chi)>0$，所以它是实对数。由第 114.3 节的 $L(1,\chi)=\pi/4$，其极限为 $\log(\pi/4)$。另一方面，(116.2) 中的首项正是题设两条素数和的差，余项在 $s\downarrow1$ 由
$$
 \sum_{p\ne2}\sum_{k\ge2}\left|\frac{\chi(p)^k}{kp^{ks}}\right|
 \le\sum_{n\ge2}\frac1{n(n-1)}=1
$$
所控制，故可逐项取极限，得到有限的双和。将该余项移至等式右侧就是所求公式。这里证明的是带权和在实指数趋于一时的极限，不自动给出按素数大小逐个截断的未加权指数一的和的极限。

</div>

<div data-mb-solution="ch116-ex02-answer" data-mb-for="ch116-ex02">

**练习 116.2 解。** 模三非主实特征 $\chi(1)=1,\chi(2)=-1$ 在实 $s>1$ 有实 Euler 对数，故
$$
 \lim_{s\downarrow1}\ell_\chi(s)=\log\bigl(\pi/(3\sqrt3)\bigr)
$$
由第 114.1 题的确切值推出。按 (116.2)，$D(s)=P_{3,1}(s)-P_{3,2}(s)$ 有有限极限，因而有界。另一方面 $T(s)=P_{3,1}(s)+P_{3,2}(s)=\sum_{p\ne3}p^{-s}$ 由主特征对数展开渐近于 $\log(1/(s-1))$，趋于无穷。解得 $P_{3,1}/T=(1+D/T)/2\to1/2$，$P_{3,2}/T=(1-D/T)/2\to1/2$。若分母加入有限项 $3^{-s}$，比例极限仍相同。

</div>

<div data-mb-solution="ch116-ex03-answer" data-mb-for="ch116-ex03">

**练习 116.3 解。** 与十二互素的标准余数是 $1,5,7,11$，由定理 116.1 各含无穷多个素数。其余八类的每个整数分别具有素因子二或三，但如果它本身是素数，则只能是二或三。因此余数二的类恰含素数二，余数三的类恰含素数三；余数 $0,4,6,8,9,10$ 的类不含任何素数（因为二与三均不在这些类中）。这同时处理了模数本身的素因子，不能直接对非单位类运用特征正交式 (116.4)。

</div>

<div data-mb-solution="ch116-ex04-answer" data-mb-for="ch116-ex04">

**练习 116.4 解。** 若 $x^2\equiv1\pmod{16}$，则 $x$ 必为奇数，且 $16\mid(x-1)(x+1)$。连续两个偶数中恰有一个能被四整除（另一因子二的指数恰为一），所以这整除等价于 $8\mid x-1$ 或 $8\mid x+1$。因此模十六的标准余数恰为 $1,7,9,15$，它们都满足平方同余且互不相同。模十六的单位群阶为八；依 (116.5) 每类的 Dirichlet 密度为 $1/8$，有限并的不相交性使四类密度相加为 $1/2$。任一类的素数倒数和已经发散，故此集合的倒数和也发散。

</div>

<div data-mb-solution="ch116-ex05-answer" data-mb-for="ch116-ex05">

**练习 116.5 解。** 对 $p\nmid q$，$p^k$ 仍为单位，按 (116.4)，筛选 $p^k\equiv a$ 的指示恰为 $h^{-1}\sum_\chi\overline{\chi(a)}\chi(p^k)$，而 $\chi(p^k)=\chi(p)^k$。乘以 $1/(kp^{ks})$ 再对素数与正整数 $k$ 求和，绝对收敛已在第 116.1 节给出，故交换有限特征和，可得题述恒等式。左侧 $k=1$ 项是 $P_{q,a}(s)$，其余项都是非负实数，和被 $\sum_{n\ge2}1/[n(n-1)]=1$ 控制。同一界对双重级数的逐项绝对主控成立（先由对应的 $p,k$ 绝对可求和级数，再据此用一作总上界），因此余项在 $s\downarrow1$ 有有限极限。它只可能修改有界常数部分，不能改变对数发散项的系数。

</div>

## 第一百一十七章

<div data-mb-solution="ch117-ex01-answer" data-mb-for="ch117-ex01">

**练习 117.1 解。** 在 $\alpha=\pi$ 处，$\cos\alpha=-1$、$\cos(2\alpha)=1$，所以 $A-B+C=0$，即 $A=B-C$。令 $x=\cos\alpha$（其取值覆盖 $[-1,1]$），三角多项式变为
$$
 A+Bx+C(2x^2-1)=(x+1)(2Cx+B-2C).
$$
在 $-1<x\le1$ 时第一因子正，故第二因子非负。令 $x\downarrow-1$，得 $B-4C\ge0$。反之若此不等式成立，由 $C>0$ 第二因子在整个区间上非负，与第一因子一起给出原非负性。取 $A=3,C=1$，从 $A=B-C$ 得 $B=4$，于是整个式子为 $2(x+1)^2$。

</div>

<div data-mb-solution="ch117-ex02-answer" data-mb-for="ch117-ex02">

**练习 117.2 解。** 模四非主实特征在两个单位类上分别取一和负一，平方后均取一，且原非单位类仍取零，所以 $\chi^2=\chi_0$。当 $t=0$，(117.3) 合并成 $L(\sigma,\chi_0)^4|L(\sigma,\chi)|^4\ge1$。若假设一处 $L(s,\chi)$ 有一阶零点，则 $|L(\sigma,\chi)|=O(\sigma-1)$，而主因子是 $O((\sigma-1)^{-1})$，故左侧仅得到 $O((\sigma-1)^{-4}(\sigma-1)^4)=O(1)$。这个上界没有保证趋于零，和至少为一相容，不能由此否定零点假设。第 115 章通过非负 Dirichlet 乘积和收敛横坐标处理这个问题，不依赖该三角不等式给出矛盾。

</div>

<div data-mb-solution="ch117-ex03-answer" data-mb-for="ch117-ex03">

**练习 117.3 解。** 若是 $m$ 阶零点，局部可写 $L(s)=(s-s_0)^m u(s)$，其中 $u$ 全纯且 $u(s_0)\ne0$；若是 $m$ 阶极点则写成相同形式但幂次为 $-m$。对整数幂指数 $r$（零点时 $r=m$，极点时 $r=-m$），在去心邻域求导得
$$
 -L'(s)/L(s)=-r/(s-s_0)-u'(s)/u(s).
$$
末项在该点全纯，所以留数恰为 $-m$（零点）或 $m$（极点）。式 (117.4) 的普通绝对收敛级数只在 $\operatorname{Re}s>1$ 表示对数导数。它在开半平面内全纯且没有这些奇点；对边界及左侧的奇点，必须先识别解析延拓以及相应 L 函数的零点或极点阶数，不能仅凭将原级数形式代入任意 $s_0$ 获得留数。

</div>

<div data-mb-solution="ch117-ex04-answer" data-mb-for="ch117-ex04">

**练习 117.4 解。** 模四单位群阶为二，$\chi_0(1)=\chi_0(3)=1$，$\chi(1)=1,\chi(3)=-1$，所以 (117.5) 给
$$
 \begin{aligned}
 D_{4,1}&=-\tfrac12 L'(s,\chi_0)/L(s,\chi_0)
           -\tfrac12 L'(s,\chi)/L(s,\chi),\\
 D_{4,3}&=-\tfrac12 L'(s,\chi_0)/L(s,\chi_0)
           +\tfrac12 L'(s,\chi)/L(s,\chi).
 \end{aligned}
$$
两式主因子的对数导数均贡献 $1/[2(s-1)]$，故留数都是 $1/2$。差为 $-L'(s,\chi)/L(s,\chi)$，$L(s,\chi)$ 是整函数，并由定理 117.1 在整个边界线上取非零值，故每个边界点附近存在全纯的差函数延拓，包括在一处。

</div>

<div data-mb-solution="ch117-ex05-answer" data-mb-for="ch117-ex05">

**练习 117.5 解。** 全部单位类的不交并恰筛选 $\gcd(n,q)=1$ 的整数。在 $\operatorname{Re}s>1$，将普通素数幂对数导数展开（由普通 zeta 的 Euler 乘积逐项求导，与 (117.4) 相同）得到
$$
 \begin{aligned}
 \sum_{a\in U(q)} D_{q,a}(s)
 &=-\frac{\zeta'(s)}{\zeta(s)}
          -\sum_{p\mid q}\sum_{k\ge1}\frac{\log p}{p^{ks}}\\
 &=-\frac{\zeta'(s)}{\zeta(s)}
          -\sum_{p\mid q}\frac{\log p}{p^s-1}.
 \end{aligned}
$$
被删去的项中 $n$ 必为素数幂 $p^k$，与 $q$ 非互素正好等价于 $p\mid q$；其他整数的 Mangoldt 权为零。有限局部函数在 $\operatorname{Re}s>0$ 内全纯，因为 $|p^s|>1$ 不会使分母消失。因此删除它们并不改变普通对数导数在一处的留数，亦与所有 $h$ 个剩余类的留数 $1/h$ 相加等于一吻合。

</div>

## 第一百一十八章

<div data-mb-solution="ch118-ex01-answer" data-mb-for="ch118-ex01">

**练习 118.1 解。** $|\sin t|\le1$ 且函数连续。在 $\operatorname{Re}z>0$，用 $\sin t=(e^{it}-e^{-it})/(2i)$ 分两项积分，绝对收敛并给出
$$
 F(z)=\frac1{2i}\left(\frac1{z-i}-\frac1{z+i}\right)=\frac1{z^2+1}.
$$
延拓表达在虚轴的 $z=i$ 和 $z=-i$ 均出现一阶极点，所以不存在包含整个闭右半平面的全纯延拓开集。原积分为 $\int_0^T\sin t\,\mathrm dt=1-\cos T$，在 $T=2k\pi$ 处取零，在 $T=(2k+1)\pi$ 处取二，故没有极限。只在原点的一个小邻域能延拓，并不足以保证定理的结论。

</div>

<div data-mb-solution="ch118-ex02-answer" data-mb-for="ch118-ex02">

**练习 118.2 解。** 移除该因子后，$|e^{Tz}/z|=e^{Tx}/R$（$x=\operatorname{Re}z>0$），而 $|F_T-F|\le Me^{-Tx}/x$，相乘只得 $M/(Rx)$。令 $z=Re^{i\alpha}$、$-\pi/2<\alpha<\pi/2$，则 $x=R\cos\alpha$、弧长微元为 $R\,\mathrm d\alpha$；当 $M>0$ 时该界的弧长积分包含
$$
 \frac M R\int_{-\pi/2}^{\pi/2}\frac{\mathrm d\alpha}{\cos\alpha}.
$$
在上端点令 $v=\pi/2-\alpha$，$\cos\alpha=\sin v\le v$，故由 $\int_0^\eta\mathrm dv/v$ 发散知此界不可积。原证明保留 $|1+z^2/R^2|=2|x|/R$，刚好取消 $1/|x|$，使被积函数模长有统一界 $2M/R^2$。该结论只是说明去掉因子后原估计不够，并非声称实际积分必发散。

</div>

<div data-mb-solution="ch118-ex03-answer" data-mb-for="ch118-ex03">

**练习 118.3 解。** 设 $g(t)=e^{-t}A(e^t)\ge0$。若 $g(t)$ 不趋于零，则有 $\epsilon>0$ 与 $T_j\to\infty$ 使 $g(T_j)\ge\epsilon$。固定 $\eta>0$ 使 $e^{-\eta}>1/2$，利用 $A$ 单调，对于 $0\le u\le\eta$，
$$
 g(T_j+u)\ge e^{-u}g(T_j)\ge e^{-\eta}\epsilon>\epsilon/2.
$$
于是每段 $\int_{T_j}^{T_j+\eta}g(t)\,\mathrm dt\ge\eta\epsilon/2$，与反常积分收敛的 Cauchy 条件矛盾。所以 $g(t)\to0$，令 $t=\log x$ 得 $A(x)/x\to0$。

</div>

<div data-mb-solution="ch118-ex04-answer" data-mb-for="ch118-ex04">

**练习 118.4 解。** 对固定正整数 $j$，$A(n)-A(n-1)$ 等于 $j\mid n$ 的指示，故 $D(s)=j^{-s}\zeta(s)$（$\operatorname{Re}s>1$）。由第 107 章的 zeta 延拓及一处留数一，$H(z)=D(z+1)-1/(jz)$ 具有整函数延拓；因为 $j^{-s}$ 为整函数、$\zeta(s)$ 唯一极点在一处且乘积留数为 $1/j$。在右半平面逐项积分（绝对收敛）得到
$$
 \int_0^\infty(e^{-t}A(e^t)-1/j)e^{-zt}\,\mathrm dt
 =\frac{D(z+1)}{z+1}-\frac1{jz}=\frac{H(z)-1/j}{z+1}.
$$
此式在 $\mathbb C\setminus\{-1\}$ 全纯，已是所需的延拓开集。另一方面用分数部分 $\{y\}=y-\lfloor y\rfloor$，被取 Laplace 变换的原函数就是 $-e^{-t}\{e^t/j\}$，模长不超过 $e^{-t}$。因 $\int_0^\infty e^{-t}\,\mathrm dt=1$，其原反常积分甚至绝对收敛且绝对值不超过一。

</div>

<div data-mb-solution="ch118-ex05-answer" data-mb-for="ch118-ex05">

**练习 118.5 解。** 对每个固定单位类，(118.5) 等价于 $\pi_{q,a}(x)=x/[\varphi(q)\log x]+o(x/\log x)$。两式相减时主项完全消掉，而两个 $o(x/\log x)$ 之差仍是同阶小量，故差为题述量级。在不相交的 $r$ 个类中，计数可直接相加，有限个小量相加仍是 $o(x/\log x)$，得到合计 $rx/[\varphi(q)\log x]+o(x/\log x)$。除以普通素数计数 $\pi(x)\sim x/\log x$（模二结论补回二），极限正是 $r/\varphi(q)$。关于差的符号，$o(x/\log x)$ 只约束相对大小，既允许正数也允许负数或零，并不提供恒定的符号信息。

</div>

## 第一百一十九章

<div data-mb-solution="ch119-ex01-answer" data-mb-for="ch119-ex01">

**练习 119.1 解。** 此时 $h=\varphi(2)=1$，$D_{2,1}=-L'/L$ 对主特征而言。用给定的 zeta Laurent 展开写为 $\zeta(s)=(s-1)^{-1}[1+\gamma(s-1)+O((s-1)^2)]$，括号内在一处全纯且取值一。因此
$$
 -\zeta'(s)/\zeta(s)=\frac1{s-1}-\gamma+O(s-1).
$$
另一方面 $L(s,\chi_0)=(1-2^{-s})\zeta(s)$，故
$$
 -L'(s,\chi_0)/L(s,\chi_0)
 =-\zeta'(s)/\zeta(s)-\frac{(\log2)2^{-s}}{1-2^{-s}}.
$$
末项在 $s=1$ 为 $-\log2$，所以去掉主部 $1/(s-1)$ 后的常数项为 $d_{2,1}=-\gamma-\log2$。

</div>

<div data-mb-solution="ch119-ex02-answer" data-mb-for="ch119-ex02">

**练习 119.2 解。** 当 $p\equiv1\pmod3$ 时，所有正整数次幂均在余数一；当 $p\equiv2\pmod3$ 时，偶次幂在余数一，奇次幂在余数二。只取 $k\ge2$ 的几何级数，$\sum_{k\ge2}p^{-k}=1/[p(p-1)]$，$\sum_{j\ge1}p^{-2j}=1/(p^2-1)$，$\sum_{j\ge1}p^{-(2j+1)}=1/[p(p^2-1)]$。从而
$$
 \begin{aligned}
 J_{3,1}
 &=\sum_{p\equiv1\ (3)}\frac{\log p}{p(p-1)}
    +\sum_{p\equiv2\ (3)}\frac{\log p}{p^2-1},\\
 J_{3,2}&=\sum_{p\equiv2\ (3)}\frac{\log p}{p(p^2-1)}.
 \end{aligned}
$$
所有和绝对收敛已由第 119.2 节给出，因此按素数分类并将每项的几何级数求和合法。素数三的任何幂都不是单位余数，不参与任一表达式。

</div>

<div data-mb-solution="ch119-ex03-answer" data-mb-for="ch119-ex03">

**练习 119.3 解。** 区间内的加权和是 $B_{q,a}(\lambda x)-B_{q,a}(x)$。由 (119.3)，两次计算的常数项相消，并有 $\log(\lambda x)-\log x=\log\lambda$，余下的小量差仍趋于零，所以极限为 $c\log\lambda$。记此区间的对数权和为 $U(x)$，倒数和为 $V(x)$。因为 $\log x<\log p\le\log x+\log\lambda$ 且每项非负，
$$
 \frac{\log x}{\log x+\log\lambda}U(x)
 \le(\log x)V(x)\le U(x).
$$
左边的比率趋于一，故由夹逼得到 $(\log x)V(x)\to c\log\lambda$。

</div>

<div data-mb-solution="ch119-ex04-answer" data-mb-for="ch119-ex04">

**练习 119.4 解。** 取 $P_{q,a}^{\le}(x^r)-P_{q,a}^{\le}(x)$，由 (119.4)，两项的常数抵消，而 $\log\log(x^r)-\log\log x=\log r$。因 $r>1$ 固定，第一项的误差为 $o(1/\log(x^r))=o(1/\log x)$，第二项同阶，故其差仍为 $o(1/\log x)$。相比之下，题 119.3 的区间是 $[x,\lambda x]$，固定的倍数只给倒数和 $\asymp1/\log x$ 的尺度；本题的上端为 $x^r$，是以对数为变量时的固定倍数，倒数和因此具有严格正的常数极限 $c\log r$。

</div>

<div data-mb-solution="ch119-ex05-answer" data-mb-for="ch119-ex05">

**练习 119.5 解。** 取 $c>0$，在 $x\ge e$ 定义 $A(x)=x(c+1/\log x)$，而在 $1\le x<e$ 定义 $A(x)=e(c+1)$。该函数非负且在 $e$ 处连续。对 $x>e$，
$$
 A'(x)=c+\frac{\log x-1}{(\log x)^2}\ge c>0,
$$
所以全区间单调不减。又 $A(x)/x=c+1/\log x\to c$。然而在 $x\ge e$ 时，
$$
 \int_1^x\frac{A(u)-cu}{u^2}\,\mathrm du
 =\int_1^e\frac{A(u)-cu}{u^2}\,\mathrm du
   +\int_e^x\frac{\mathrm du}{u\log u}
 =\text{常数}+\log\log x,
$$
趋于正无穷。故点态比率趋于 $c$ 即使配合单调性，也不能保证该反常积分存在有限极限。

</div>

## 第一百二十章

<div data-mb-solution="ch120-ex01-answer" data-mb-for="ch120-ex01">

**练习 120.1 解。** 利用 $\log(v/b)=\log v-\log b$（均为正实变量的实对数），且 $\int_0^\infty e^{-v}\,\mathrm dv=1$，由 (120.3) 立即得到
$$
 \int_0^\infty e^{-v}\log(v/b)\,\mathrm dv=-\gamma-\log b .
$$
两个被积函数的绝对积分都有限，故上述分拆合法。再在 $\int_0^\infty e^{-bu}\log u\,\mathrm du$ 中置 $v=bu$，即得 $(-\gamma-\log b)/b$。这里 $b>0$ 保证换元把整个正半轴映为正半轴且指数衰减。

</div>

<div data-mb-solution="ch120-ex02-answer" data-mb-for="ch120-ex02">

**练习 120.2 解。** 由 (120.4)，$M_{4,1}-M_{4,3}=C_{4,1}-C_{4,3}$，因为同一模数的 $\gamma/\varphi(4)$ 完全相等。两个 Abel 素数和主项也完全相同，故其常数差是 $s\downarrow1$ 时 $\sum_{p\ne2}\chi(p)p^{-s}$ 的极限，其中 $\chi$ 是模四非主实特征。由题 116.1 及 $L(1,\chi)=\pi/4$，
$$
 M_{4,1}-M_{4,3}
 =\log(\pi/4)-\sum_{p\ne2}\sum_{k\ge2}\frac{\chi(p)^k}{kp^k}.
$$
该双和的绝对值之和至多为 $\sum_{n\ge2}1/[n(n-1)]=1$，因此此式的右端只需一个确定的初等对数与绝对收敛的高次项，不再需要比较两个发散的普通素数倒数级数。

</div>

<div data-mb-solution="ch120-ex03-answer" data-mb-for="ch120-ex03">

**练习 120.3 解。** 对任意固定 $\lambda>0$，当 $x\to\infty$ 时 $x^\lambda\to\infty$，所以 (120.5) 可同时用于 $x^\lambda$ 与 $x$。两个乘积的正主项常数 $G_{q,a}$ 相消，而 $\log(x^\lambda)=\lambda\log x$，于是比值趋于 $\lambda^{-c}$。若 $\lambda>1$，原比值恰为
$$
 \prod_{\substack{x<p\le x^\lambda\\p\equiv a\ (q)}}(1-1/p).
$$
每个因子介于零与一；其极限 $\lambda^{-c}$ 因 $c=1/\varphi(q)>0$ 而严格小于一。这不仅给了乘积的上界，也计算了一个与区间宽度（对数尺度）相关的确切极限。

</div>

<div data-mb-solution="ch120-ex04-answer" data-mb-for="ch120-ex04">

**练习 120.4 解。** $\varphi(6)=2$，单位类为一与五。由 (120.6)，$G_{6,1}G_{6,5}=3e^{-\gamma}$。它们的指数 $-1/2$ 相加为 $-1$，所以两个类的乘积相乘后主项为 $3e^{-\gamma}/\log x$。对 $x\ge3$ 补回两个不在单位类的素数二、三，其因子之积 $(1-1/2)(1-1/3)=1/3$，于是普通素数乘积主项为 $e^{-\gamma}/\log x$。模数删除的有限素数因子只改变前置常数，不改变对数幂次。

</div>

<div data-mb-solution="ch120-ex05-answer" data-mb-for="ch120-ex05">

**练习 120.5 解。** 左侧差恰为 $p>x$、$p\equiv a\pmod q$、$k\ge2$ 的非负双和。去掉同余限制并以 $1/k\le1$ 放大每项，得
$$
 0\le\text{差}\le\sum_{p>x}\frac1{p(p-1)}
 \le\sum_{n=\lfloor x\rfloor+1}^\infty
          \left(\frac1{n-1}-\frac1n\right)=\frac1{\lfloor x\rfloor}.
$$
由 (119.4)，若 Euler 对数中仅留下素数一次项，则对数主项仍为 $c\log\log x$，负指数化后得到正确的 $(\log x)^{-c}$ 量级。然而删掉的高次项其实趋于 $T_{q,a}>0$（该类存在素数，且每个素数的二次项正），故前置常数由正确的 $e^{-M_{q,a}-T_{q,a}}$ 误变为 $e^{-M_{q,a}}$，二者有固定的不等于一的比例 $e^{T_{q,a}}$，并非趋于一的相对误差。

</div>

## 第一百二十一章

<div data-mb-solution="ch121-ex01-answer" data-mb-for="ch121-ex01">

**练习 121.1 解。** 奇直角边已经是 $45$，偶直角边为 $28$，斜边为 $53$。半和 $(53+45)/2=49=7^2$，半差 $(53-45)/2=4=2^2$，故 $m=7,n=2$，二者互素且奇偶相反；核对 $2mn=28$。第二组为第一组三边的三倍，第一组本原，因为 $\gcd(45,28)=1$，故第二组公因子恰为三。将其三边除以三后，仍得到参数 $(7,2)$。

</div>

<div data-mb-solution="ch121-ex02-answer" data-mb-for="ch121-ex02">

**练习 121.2 解。** $25=5^2$ 只有一个不同的一模四素因子，故本原组个数为一。$45=3^2\cdot5$ 含有三模四素因子，故为零。$85=5\cdot17$ 有两个不同的一模四素因子，故为二；$125=5^3$ 仍只有一个，故为一。对 $85$，两个参数 $(9,2)$ 与 $(7,6)$ 都满足 $m^2+n^2=85$，互素而奇偶相反，给出
$$
 (a,b,c)=(77,36,85),\qquad(13,84,85).
$$
由 (121.3) 已知恰有两组，且这两个参数不同、所得三元组不同，所以列举完整。

</div>

<div data-mb-solution="ch121-ex03-answer" data-mb-for="ch121-ex03">

**练习 121.3 解。** 由 $b=2mn$ 且 $m,n$ 奇偶相反，知 $4\mid b$，所以面积 $ab/2$ 被二整除。又若两个直角边都不被三整除，则 $a^2\equiv b^2\equiv1\pmod3$，因而 $c^2\equiv2\pmod3$，而平方模三只能为零或一，矛盾。因此三整除 $a$ 或 $b$。面积的因子二可约去但不影响三整除性，所以面积也被三整除，与前面的二整除性相合即有六整除面积。$3,4,5$ 是本原勾股组，其面积恰为 $3\cdot4/2=6$，不被十二整除。

</div>

<div data-mb-solution="ch121-ex04-answer" data-mb-for="ch121-ex04">

**练习 121.4 解。** 由 (121.1)，周长 $a+b+c=2m^2+2mn=2m(m+n)$，所以 $m\mid P/2$。由于 $0<n<m$，有 $m^2<m(m+n)<2m^2$，即 $P/4<m^2<P/2$，得到题述严格不等式。对 $P=84$，$21<m^2<42$，可能的整数为五或六；五不整除 $P/2=42$，而六整除，给 $m+n=42/6=7$，故 $n=1$。该参数互素且奇偶相反，给三边 $(35,12,37)$，其周长为八十四。所有可能的 $m$ 都已筛过，故只有这一组。

</div>

<div data-mb-solution="ch121-ex05-answer" data-mb-for="ch121-ex05">

**练习 121.5 解。** 先用第 121.3 节逆参数公式 $t=Y/(1+X)$，得到
$$
 t=\frac{21/29}{1+20/29}=\frac{21}{49}=\frac37.
$$
既约正分数给 $m=7,n=3$，但两者均为奇数，不满足 (121.1) 的本原条件。未经约化的公式给 $(40,42,58)$，三边公因子为二，故约化后是 $(20,21,29)$。在标准顺序中奇直角边须在前，交换得 $(21,20,29)$；其半和 $(29+21)/2=25=5^2$，半差 $(29-21)/2=4=2^2$，故标准本原参数为 $(5,2)$。

</div>

## 第一百二十二章

<div data-mb-solution="ch122-ex01-answer" data-mb-for="ch122-ex01">

**练习 122.1 解。** 无奇偶限制时，给定整数第一坐标 $m$，允许的第二坐标数为 $\ell(m)+O(1)$（相邻整数间隔一），而引理中已证明长度和与面积相差 $O(R)$。所以全部格点数 $N_R^{\mathrm{all}}=R^2(\beta-\alpha)/2+O(R+1)$。再要求互素，对全部公共因子使用第 122.2 节的 Möbius 反演，这次因子 $d$ 可以为偶数，故
$$
 M_R^{\mathrm{all}}=\sum_{d\le R}\mu(d)N_{R/d}^{\mathrm{all}}
 =\frac{R^2(\beta-\alpha)}2\sum_{d\ge1}\frac{\mu(d)}{d^2}
    +O(R\log(2R)).
$$
乘性与绝对收敛给 $\sum_d\mu(d)/d^2=1/\zeta(2)=6/\pi^2$，因此本原格点密度为 $6/\pi^2$。第 (122.2) 式所计格点的密度为 $4/\pi^2$，而本题扇形角宽固定正值，所以两种计数的主项相除得 $2/3$，即本原格点中奇偶相反的比例趋于三分之二。

</div>

<div data-mb-solution="ch122-ex02-answer" data-mb-for="ch122-ex02">

**练习 122.2 解。** 因 $m>n\ge1$、$m^2+1\le50$，只需检查 $2\le m\le7$。在每个 $m$ 下，检查四项条件：$1\le n<m$、$(m,n)$ 互素、奇偶相反、平方和不超过五十，得
$$
\begin{array}{c|c|c}
(m,n)&c=m^2+n^2&\lfloor50/c\rfloor\\\hline
(2,1)&5&10\\
(3,2)&13&3\\
(4,1)&17&2\\
(4,3)&25&2\\
(5,2)&29&1\\
(5,4)&41&1\\
(6,1)&37&1
\end{array}
$$
例如 $m=7$ 时 $n$ 只可能为一，却与七同奇；$m=6$ 时 $n=1,2,3$ 都满足平方上界，但后两者不互素。其他参数也按相同筛法逐一得到，故共七组，即 $P(50)=7$。按唯一的本原化表示，每组所有不超过斜边上界的整数倍，个数为表最后一列。相加得 $T(50)=10+3+2+2+1+1+1=20$。

</div>

<div data-mb-solution="ch122-ex03-answer" data-mb-for="ch122-ex03">

**练习 122.3 解。** 若 $0\le u<v\le\pi/4$，条件 $u<\vartheta\le v$ 等价于 $\theta$ 落入 $u<\theta\le v$ 或 $\pi/2-v\le\theta<\pi/2-u$ 的两个区间；如果 $v=\pi/4$ 两区间在一个端点相接，最多重复一个角值。定理 122.1 后的证明给出任意固定区间的均匀比例；开闭端点差不影响极限，因为可用含该端点的任意小正长度区间的极限比例控制单点比例，并令长度趋零。两区间长度和为 $2(v-u)$，故比例趋于 $4(v-u)/\pi$，即较小锐角在 $(0,\pi/4)$ 内均匀分布。$\vartheta>\pi/6$ 对应 $\theta$ 在 $(\pi/6,\pi/3)$，长度 $\pi/6$，比例极限是 $(2/\pi)(\pi/6)=1/3$。

</div>

<div data-mb-solution="ch122-ex04-answer" data-mb-for="ch122-ex04">

**练习 122.4 解。** 设 $P_{(u,v]}(y)$ 为本原组对应的角限制计数，则第 122.3 节已证明
$$
 P_{(u,v]}(y)=\frac{v-u}{\pi^2}y+O(\sqrt y\log(2y)).
$$
将任意已约化组乘公共正整数并不改变角度，所以全部组的计数恰为 $\sum_{d\le x}P_{(u,v]}(x/d)$。把渐近式代入，主项成为 $(v-u)x\log x/\pi^2+O(x)$，误差和由第 122.4 节的积分比较也为 $O(x)$，所以题述主项成立。一般组乘的公共因子可能为偶数，这时两直角边同时成为偶数，无法只凭奇偶辨认原偶直角边；先约化为本原组才总是唯一选定对应的角。

</div>

<div data-mb-solution="ch122-ex05-answer" data-mb-for="ch122-ex05">

**练习 122.5 解。** 由 (122.3)，固定 $\lambda>1$ 时，
$$
 P(\lambda x)-P(x)=\frac{(\lambda-1)x}{2\pi}
           +O(\sqrt x\log(2x)).
$$
余项为 $o(x)$，系数 $(\lambda-1)/(2\pi)$ 严格为正，故渐近等价成立。由 (122.4) 和 (122.3)，$T(x)\sim x\log x/(2\pi)$、$P(x)\sim x/(2\pi)$，所以
$$
 \frac{P(x)}{T(x)}\sim\frac1{\log x}.
$$
因此比例本身趋零，而乘上 $\log x$ 后趋一。

</div>

## 第一百二十三章

<div data-mb-solution="ch123-ex01-answer" data-mb-for="ch123-ex01">

**练习 123.1 解。** 若非零整数 $A,B$ 满足 $A^2=B^4$，则两边正平方根相等，得到 $|A|=B^2=|B|^2$。进一步若正整数 $N=(p/q)^2$，其中 $p,q$ 是互素正整数，则 $Nq^2=p^2$。若 $q>1$，取 $q$ 的任一素因子，它必整除 $p^2$，因而整除 $p$，与互素性矛盾。所以 $q=1$，即 $N=p^2$。这个证明也解释了将三边整数化（或本原化）时有理平方与整数平方的区别为何可处理。

</div>

<div data-mb-solution="ch123-ex02-answer" data-mb-for="ch123-ex02">

**练习 123.2 解。** 已有 $r^2=m+n$、$s^2=m-n$，两整数 $m+n,m-n$ 互素，故 $r,s$ 互素。现在 $w+z=r,w-z=s$，若 $w,z$ 有共同素因子，则它整除 $r,s$，矛盾，所以 $\gcd(w,z)=1$。又 $w+z=r$ 为奇数，故二者奇偶相反。最小斜边的矛盾并不需要直接证明新三角形本原：原反例是在所有具有整数三边及平方面积的三角形中取最小斜边，而构造已经保证 $(w,z,u)$ 是同种三角形、面积仍是正整数平方、新斜边更小。这些条件本身便足以构成矛盾。

</div>

<div data-mb-solution="ch123-ex03-answer" data-mb-for="ch123-ex03">

**练习 123.3 解。** 若非零有理数 $x,y,z$ 满足 $x^4+y^4=z^2$，将其取绝对值仍满足等式。令 $D$ 为三者最简分母的正公倍数，则 $X=D|x|,Y=D|y|,Z=D^2|z|$ 都是正整数（$D^2$ 仍被 $z$ 的分母整除）。由于两边乘以 $D^4$，
$$
 X^4+Y^4=D^4(x^4+y^4)=D^4z^2=Z^2,
$$
违背定理 123.3。关键在于平方变量需乘 $D^2$ 而不是 $D$，因为原方程按 $x,y$ 的尺度为四次齐次，直接给三个变量乘同一数不保持它。

</div>

<div data-mb-solution="ch123-ex04-answer" data-mb-for="ch123-ex04">

**练习 123.4 解。** 取平方根非负：$0\le r<s<t$。若共同差为 $d^2>0$，有 $s^2-r^2=t^2-s^2=d^2$，所以 $r^2+t^2=2s^2$、$t^2-r^2=2d^2$。令正整数边 $a=t+r$、$b=t-r$、$c=2s$，则
$$
 a^2+b^2=2(t^2+r^2)=4s^2=c^2,\qquad
 ab/2=(t^2-r^2)/2=d^2.
$$
从而得到整数三边、正整数平方面积的直角三角形，与定理 123.1 矛盾。即便 $r=0$，上述三边仍为正，所以不需要额外排除零作为第一个平方。

</div>

<div data-mb-solution="ch123-ex05-answer" data-mb-for="ch123-ex05">

**练习 123.5 解。** 由 $m$ 奇、$n$ 偶且 $\gcd(m,n)=1$，得到 $\gcd(m,2n)=1$。如果 $m(2n)=y^2$，每个素数指数只来自互素的两个因子之一，故两个因子都为平方，即 $m=r^2,2n=w^2$。因 $w^2$ 偶，$w$ 偶，可设 $w=2s$，得到 $n=2s^2$。若去掉互素性，取 $m=27,n=6$（仍然 $m>n>0$、一奇一偶），则 $2mn=324=18^2$，但 $m=27$ 不是平方，$n/2=3$ 也不是平方，说明公因子妨碍分别检查每个因子的素数指数。

</div>

## 第一百二十四章

<div data-mb-solution="ch124-ex01-answer" data-mb-for="ch124-ex01">

**练习 124.1 解。** $18=3^2\cdot2$，其无平方因子代表为二；仅用本题列出的面积六为同余数与一不是同余数等结论，尚不能判定二，故在这些信息下对十八不下判断。$24=2^2\cdot6$，所以它为同余数，对应于将 $(3,4,5)$ 乘二，得面积二十四的三边 $(6,8,10)$。$25=5^2$，不是同余数。$54=3^2\cdot6$，为同余数，可将上述原三边乘三，得到 $(9,12,15)$，其面积五十四。

</div>

<div data-mb-solution="ch124-ex02-answer" data-mb-for="ch124-ex02">

**练习 124.2 解。** 由定理 124.2，$r=|3/2-20/3|/2=31/12$、$s=41/12$、$t=(3/2+20/3)/2=49/12$。三个平方为 $961/144,1681/144,2401/144$，其相邻平方差均为 $720/144=5$。反变换给 $a=t+r=80/12=20/3$、$b=t-r=18/12=3/2$、$c=2s=41/6$，正与原三边一致，只有直角边顺序交换。

</div>

<div data-mb-solution="ch124-ex03-answer" data-mb-for="ch124-ex03">

**练习 124.3 解。** 给出的三边均为正有理数，并且
$$
 \left(\frac{35}{12}\right)^2+
 \left(\frac{24}{5}\right)^2
 =\frac{30625+82944}{3600}
 =\frac{113569}{3600}=\left(\frac{337}{60}\right)^2.
$$
面积 $((35/12)(24/5))/2=7$，故为所求。由 (124.2) 得
$$
 X=7\frac{337/60+35/12}{24/5}=\frac{112}9,\qquad
 Y=\frac{35}{12}X=\frac{980}{27}.
$$
代入 $E_7$，有
$$
 X^3-49X=\frac{112^3-49\cdot112\cdot81}{729}
        =\frac{960400}{729}=\left(\frac{980}{27}\right)^2 .
$$
得到 $Y\ne0$ 的有理点。

</div>

<div data-mb-solution="ch124-ex04-answer" data-mb-for="ch124-ex04">

**练习 124.4 解。** $Y\ne0$ 使 $X\ne0$，且 $N>0$，所以变换良好、$Y'\ne0$。利用原方程，
$$
 (X')^3-N^2X'=-\frac{N^6}{X^3}+\frac{N^4}X
       =\frac{N^4}{X^4}X(X^2-N^2)
       =\frac{N^4Y^2}{X^4}=(Y')^2.
$$
将新点代入 (124.3)，第一个取绝对值前的表达式为 $(N^2-X^2)/Y$，与原第一表达式只差符号；第二表达式为 $-2NX/Y$，也只差符号；第三表达式为 $(N^2+X^2)/Y$，保持不变。因此取绝对值后得到完全相同的三边。

</div>

<div data-mb-solution="ch124-ex05-answer" data-mb-for="ch124-ex05">

**练习 124.5 解。** 对 $M=d^2N$，把 $Y^2=X^3-N^2 X$ 乘 $d^6$ 即得 $(d^3Y)^2=(d^2X)^3-M^2(d^2X)$，所以正变换 $(X,Y)\mapsto(d^2X,d^3Y)$ 把 $E_N$ 的有理点变成 $E_M$ 的有理点。因为有理数 $d$ 非零，用 $(d^{-2}X',d^{-3}Y')$ 即逆变换，而且非零 $Y$ 的条件保持。代入三边公式，$X'^2-M^2=d^4(X^2-N^2)$、$2MX'=d^4(2NX)$、$X'^2+M^2=d^4(X^2+N^2)$，分母为 $d^3Y$，三个比值取绝对值均乘以 $|d|$。若 $E_9$ 存在 $Y\ne0$ 的有理点，令 $N=1,d=3$ 并逆变换将得到 $E_1$ 的非零 $Y$ 有理点；按定理 124.3 将使一成为同余数，违背命题 124.1。因此 $E_9$ 不存在满足 $Y\ne0$ 的有理点。这不排除 $E_9$ 的三个 $Y=0$ 点，它们与条件无关。

</div>

## 第一百二十五章

<div data-mb-solution="ch125-ex01-answer" data-mb-for="ch125-ex01">

**练习 125.1 解。** 模六余数依次为 $0,1,2,3,4,5$，对应最小代表
$$
 (w_0,w_1,w_2,w_3,w_4,w_5)=(0,13,8,9,4,17).
$$
这些数分别可写为零、$9+4$、$4+4$、九、四、$9+4+4$。要验证最小性，只需逐类检查更小的候选：余数一是一、七；余数二是二；余数三是三；余数四已经取得最小的非负整数四；余数五是五、十一。这些未表示候选除十一之外均为小于四的正偶数或小于九的正奇数，十一若使用九则还差二，不使用九则无法为奇数。故所得 Apéry 代表确实最小。用 (125.2)，$F=17-6=11$，$\sum_r w_r=51$，$\sum_r w_r^2=619$，所以
$$
 g=51/6-5/2=6,\qquad
 J=619/12-51/2+35/12=29.
$$
(125.2) 的三个式子计算的都是同一个半群的实际缺口属性，而非模数相关的新定义；因此允许用不同的 $m\in S$ 分列，结果必须一致。

</div>

<div data-mb-solution="ch125-ex02-answer" data-mb-for="ch125-ex02">

**练习 125.2 解。** 可表示的余数代表依次为 $(0,16,7,18,9)$，其中 $16=7+9,18=9+9$。检查更小的候选：余数一为 $1,6,11$；余数二为二；余数三为 $3,8,13$；余数四为四。小于五的候选均不可能，六、八既不是任何生成元也小于最小两生成元和十；十一、十三小于三个生成元的和十五，若可表示只可能是两个生成元的和，但 $5+5,5+7,5+9,7+7,7+9,9+9$ 均为偶数。因此这些候选都不是 $S$ 的元素，代表确最小。按余数逐列得到全部缺口
$$
 1,2,3,4,6,8,11,13.
$$
它们的最大值为十三，总数为八，总和为四十八；也可由 $\max w_r=18$、$\sum w_r=50$、$\sum w_r^2=710$ 代入 (125.2) 核对 $F=13,g=8,J=710/10-50/2+24/12=48$。

</div>

<div data-mb-solution="ch125-ex03-answer" data-mb-for="ch125-ex03">

**练习 125.3 解。** 连续 $m$ 个整数恰覆盖模 $m$ 的所有剩余类。对任意整数 $n\ge B$，用 Euclid 除法写 $n-B=jm+r$（$j\ge0,0\le r<m$），即 $n=(B+r)+jm$。按假设 $B+r\in S$，又 $m\in S$，由加法封闭性得到 $n\in S$。所以不存在不小于 $B$ 的缺口，最大缺口至多 $B-1$，若没有缺口则按规定 $F=-1$ 仍满足。这个论证解释了逐个测试可表示性时遇到一段连续 $m$ 个可表示数即可停止的条件。

</div>

<div data-mb-solution="ch125-ex04-answer" data-mb-for="ch125-ex04">

**练习 125.4 解。** 由加法封闭，$w_r+w_s\in S$，并且它模 $m$ 的余数是 $t$。因为 $w_t$ 是该类内的最小非负元素，所以 $w_t\le w_r+w_s$。令 $\kappa=\lfloor(r+s)/m\rfloor\in\{0,1\}$，则 $r+s=t+m\kappa$。将 $w_t=t+mh_t,w_r=r+mh_r,w_s=s+mh_s$ 代入并消去余数 $t$，得到
$$
 h_t\le h_r+h_s+\kappa=h_r+h_s+\lfloor(r+s)/m\rfloor.
$$
进位项正是从两个标准余数的和中减去的一个（或零个）模数，因此不能随意去掉。

</div>

<div data-mb-solution="ch125-ex05-answer" data-mb-for="ch125-ex05">

**练习 125.5 解。** 若最小生成元 $m=1$，任何非负整数都可由一累加得到，故没有缺口，$F=-1$。上界 $(m-1)A-m=0\cdot A-1=-1$，恰相等。对 $6,9,20$，最大公因子为一，所以数值半群条件成立；取 $m=6,A=20$， (125.3) 给 $F\le5\cdot20-6=94$。这来自对最小代表中所用生成元数目的统一估计，每个代表的实际组合可以使用更少的生成元或更小的生成元。因此上界不能自动成为精确的最大缺口；需要真正求各个 $w_r$ 或作其他精确分析。

</div>

## 第一百二十六章

<div data-mb-solution="ch126-ex01-answer" data-mb-for="ch126-ex01">

**练习 126.1 解。** 模四中 $b=7\equiv3$，所以对每个 $n$，在 $0\le y_0<4$ 中求 $3y_0\equiv n\pmod4$。对十七有 $y_0=3$，$x_0=(17-21)/4=-1$，故其标准式为 $4(-1)+7\cdot3$，不在 $S$。对十八，$y_0=2$、$x_0=(18-14)/4=1$，标准式 $4+14$ 本身是非负表达式。对四十三，$y_0=1$、$x_0=(43-7)/4=9$，标准式 $36+7$ 亦为非负表达式。这样可直接按标准式第一系数符号判定，而无需逐个尝试所有系数组合。

</div>

<div data-mb-solution="ch126-ex02-answer" data-mb-for="ch126-ex02">

**练习 126.2 解。** (126.2) 给 $F=40-5-8=27$，$g=4\cdot7/2=14$，$J=4\cdot7(80-5-8-1)/12=154$。Apéry 集合相对模五的代表依次为 $(0,16,32,8,24)$，因为 $8\equiv3\pmod5$，其倍数 $0,8,16,24,32$ 恰覆盖各类，并由引理 126.1 在各类最小。逐类列出低于相应代表的非负整数，再按大小排序，得到
$$
 1,2,3,4,6,7,9,11,12,14,17,19,22,27 .
$$
最大值二十七、个数十四、总和一百五十四，与公式吻合。

</div>

<div data-mb-solution="ch126-ex03-answer" data-mb-for="ch126-ex03">

**练习 126.3 解。** $S=\langle3,4,5\rangle$ 含连续三个整数三、四、五且三为生成元，由题 125.3 知所有 $n\ge3$ 都在 $S$，一、二显然不能表示。因此缺口为 $1,2$，$F=2$。在 $n=1$ 时，$F-n=1$ 同样不属于 $S$，互补对称性要求恰一个属于 $S$，这里却均不属于。另一个具有不同互补数的例子是 $\langle5,6,7\rangle$：五、六、七可表示，八、九不能表示，十至十四连续可表示（分别为 $5+5,5+6,5+7,6+7,7+7$），其后均可表示。所以 $F=9$，且 $n=1,F-n=8$ 是两个互异缺口，同样违背互补对称性。

</div>

<div data-mb-solution="ch126-ex04-answer" data-mb-for="ch126-ex04">

**练习 126.4 解。** 当 $a=2,b$ 为奇正整数时，$1-z^{2b}=(1-z^b)(1+z^b)$，且 $1-z^2=(1-z)(1+z)$，所以 (126.3) 化为
$$
 G_S(z)=\frac{1+z}{1-z^2}-\frac{1+z^b}{1-z^2}
       =\frac{z-z^b}{1-z^2}
       =z+z^3+\cdots+z^{b-2}.
$$
全部缺口恰为低于 $b$ 的正奇数，最大值 $b-2$、个数 $(b-1)/2$。前 $k=(b-1)/2$ 个正奇数的和 $\sum_{j=1}^k(2j-1)=k^2=(b-1)^2/4$。代入 (126.2) 的 $a=2$，依次得到 $2b-2-b=b-2$、$(b-1)/2$、$(b-1)(3b-3)/12=(b-1)^2/4$，三式完全相同。

</div>

<div data-mb-solution="ch126-ex05-answer" data-mb-for="ch126-ex05">

**练习 126.5 解。** 任一整数解由标准式写为 $(x,y)=(x_0-kb,y_0+ka)$，$k\in\mathbb Z$。由 $0\le y_0<a$，非负的 $y$ 等价于 $k\ge0$；非负的 $x$ 等价于 $k\le\lfloor x_0/b\rfloor$，于是当 $x_0\ge0$ 时解数为 $1+\lfloor x_0/b\rfloor$。若 $x_0<0$ 且 $n\ge0$，由 $ax_0=n-by_0\ge-b(a-1)>-ab$，有 $-b<x_0<0$，故 $\lfloor x_0/b\rfloor=-1$，公式恰为零。在 $n$ 增加 $ab$ 后，标准式的 $y_0$ 不变而 $x_0$ 增加 $b$，整部加一，所以 $R(n+ab)=R(n)+1$。当 $a=3,b=5$，$7=3(-1)+5\cdot2$，解数零；$22=7+15,37=22+15$，因此两个解数依次为一和二（分别可检查 $22=3\cdot4+5\cdot2$，$37=3\cdot9+5\cdot2=3\cdot4+5\cdot5$）。

</div>

## 第一百二十七章

<div data-mb-solution="ch127-ex01-answer" data-mb-for="ch127-ex01">

**练习 127.1 解。** 通过筛选意味着不被二、三整除，所以模六恰为余数一或五。完整容斥的主项比例为 $(1-1/2)(1-1/3)=1/3$（两类占六类中的两类）。当整数范围为一至二十五时，共有十二个二的倍数、八个三的倍数、四个六的倍数，因此精确计数为 $25-12-8+4=9$。直接列出的通过数为 $1,5,7,11,13,17,19,23,25$，恰九个。主项 $25/3$ 不一定为整数，有限容斥式中的取整误差补足了这个区别。

</div>

<div data-mb-solution="ch127-ex02-answer" data-mb-for="ch127-ex02">

**练习 127.2 解。** 此时 $g(2)=1/2,g(3)=1/3$，故 $h(2)=1,h(3)=2$。下闭集合 $\mathcal D=\{1,2,3\}$，所以 $G=1+1+1/2=5/2$。由 (127.5)，
$$
 \lambda_2=\frac{-1}{Gg(2)h(2)}=-4/5,\qquad
 \lambda_3=\frac{-1}{Gg(3)h(3)}=-3/5.
$$
注意 $g([2,3])=g(6)=1/6$，即便六不是支持内的权索引，它仍可能出现在二次型中。将 $\lambda_1=1$ 和两个权代入，
$$
 Q=1+\tfrac12(4/5)^2+\tfrac13(3/5)^2
        -2\cdot\tfrac12\cdot\tfrac45
        -2\cdot\tfrac13\cdot\tfrac35
        +\tfrac{2}{6}\cdot\tfrac45\cdot\tfrac35
 =\frac25=1/G.
$$

</div>

<div data-mb-solution="ch127-ex03-answer" data-mb-for="ch127-ex03">

**练习 127.3 解。** $P$ 无平方因子，且支持包含全部因子，故
$$
 G=\sum_{r\mid P}\frac1{h(r)}
  =\prod_{p\mid P}(1+1/h(p))
  =\prod_{p\mid P}\frac1{1-g(p)} .
$$
另一方面 (127.5) 中的和可按 $r=dk$ 分解为 $h(d)^{-1}\prod_{p\mid P,\ p\nmid d}(1+1/h(p))$。除以 $G$ 后有
$$
 \lambda_d g(d)
 =\mu(d)\prod_{p\mid d}\frac1{1+h(p)}
 =\mu(d)g(d).
$$
因每个 $g(d)>0$，权恰为 $\mu(d)$。对每个整数，平方内的和就是有限容斥乘积 $\prod_{p\mid P}(1-I_p(n))$。它值域为 $\{0,1\}$，平方与自身相同，故不等式 (127.2) 之前的点态上界在此情形实际上是精确指示。

</div>

<div data-mb-solution="ch127-ex04-answer" data-mb-for="ch127-ex04">

**练习 127.4 解。** 对任意实向量 $\lambda$（此题不附加 $\lambda_1=1$），(127.3) 给 $Q=\sum_r h(r)y_r^2\ge0$，因为每个 $h(r)>0$。若 $Q=0$，则每个 $y_r=0$；由 (127.4) 得 $\lambda_dg(d)=0$ 对所有 $d\in\mathcal D$ 成立。因所有 $g(d)>0$，只可能 $\lambda_d=0$ 对所有 $d$ 成立。因此任何非零实向量的二次型严格正，而矩阵本身由 $[d,e]=[e,d]$ 对称，故为正定矩阵。

</div>

<div data-mb-solution="ch127-ex05-answer" data-mb-for="ch127-ex05">

**练习 127.5 解。** 若 $D_1\le D_2$，则第一组支持包含于第二组；$G$ 的每个求和项 $\mu(r)^2/h(r)>0$，故 $G(D_1)\le G(D_2)$，当 $X\ge0$ 时 $X/G(D_2)\le X/G(D_1)$。然而 (127.2) 的误差界是关于支持及权的双和，扩大支持后多出更多项，也改变所有旧权（由 (127.5) 可见）；由于绝对值及不同的权组，没有从主项单调不增推出整个误差界单调不增的逻辑。因此选 $D$ 必须兼顾主项和余项，而不能只为使 $G$ 最大而盲目扩大支持。

</div>

## 第一百二十八章

<div data-mb-solution="ch128-ex01-answer" data-mb-for="ch128-ex01">

**练习 128.1 解。** 此时 $g(2)=1/2,g(3)=2/3$，所以 $h(2)=1$、$h(3)=1/2$。支持仍是 $1,2,3$，故 $G=1+1+2=4$。式 (127.5) 给 $\lambda_2=-1/(Gg(2)h(2))=-1/2$、$\lambda_3=-1/(Gg(3)h(3))=-3/4$。二者的最小公倍数六有 $g(6)=g(2)g(3)=1/3$，直接核对
$$
 Q=1+\tfrac12(1/2)^2+\tfrac23(3/4)^2
   -2\cdot\tfrac12\cdot\tfrac12-2\cdot\tfrac23\cdot\tfrac34
   +\tfrac23\cdot\tfrac12\cdot\tfrac34
 =1/4=1/G.
$$
这里即使二、三两素数的权为负，整个平方权仍是非负的。

</div>

<div data-mb-solution="ch128-ex02-answer" data-mb-for="ch128-ex02">

**练习 128.2 解。** 模 $p$ 排除余数零与负 $k$；两者相同恰在 $p\mid k$ 时成立。所以对 $p\mid k$ 有 $\rho(p)=1$，否则 $\rho(p)=2$。由于 $k$ 为偶数，素数二属于第一类，故所有筛素数满足 $g(p)<1$ 且 $g(p)\le2/3$。对 $D=x^{1/4}$，(128.2) 的误差估计因此完全相同。限制 $G$ 中的项到与 $k$ 互素的无平方因子整数，可得
$$
 G\ge\sum_{n\le D}\frac{\mu(n)^2 2^{\omega(n)}\mathbf 1_{(n,k)=1}}n.
$$
由于二整除 $k$，所剩整数自动为奇数。令 $a_k(n)$ 为上式分子，构造乘性函数 $f_k$：对 $p\mid k$ 局部生成式取 $(1-u)^2$，对 $p\nmid k$ 取 $(1+2u)(1-u)^2$，则比较素数幂得 $a_k=f_k*\tau_2$。只有有限多个 $p\mid k$ 的因子不同于引理 128.1 中的奇素数局部生成式，因此 $\sum_n|f_k(n)|/n<\infty$。按引理中的同一卷积和控制收敛步骤，右边下界渐近于
$$
 C_k\log^2D,\qquad C_k=\tfrac12\prod_{p\mid k}(1-1/p)^2
                  \prod_{p\nmid k}(1+2/p)(1-1/p)^2>0.
$$
前一乘积有限且正，后一乘积由局部因子为 $1+O(p^{-2})$ 且严格正而收敛到正数。对于 $n>D$ 的素数对 $n,n+k$，两项均大于筛素数，必通过筛选；较小的 $n$ 至多贡献 $D$。于是 $\pi_k(x)\le D+x/G+O(D^2(1+\log D)^{10})=O_k(x/\log^2 x)$。

</div>

<div data-mb-solution="ch128-ex03-answer" data-mb-for="ch128-ex03">

**练习 128.3 解。** 因 $k$ 为奇数，$n,n+k$ 必奇偶相反，若二者都为素数，其中偶数必须等于二。又 $n\ge2,k>0$，有 $n+k>2$，所以只能 $n=2$，另一项为 $2+k$。它若为素数则恰一组，否则无组。模二排除余数零与 $-k\equiv1$ 时，全部剩余类都被排除，故通过筛选的集合为空（若加入素数二）。这正是第 127.1 节预先单独处理 $\rho(p)=p$ 的情形。

</div>

<div data-mb-solution="ch128-ex04-answer" data-mb-for="ch128-ex04">

**练习 128.4 解。** 先对 $y>x$ 的有限区间应用部分求和式：
$$
 \sum_{\substack{x<p\le y\\p,p+2\text{ 素数}}}\frac1p
 =\frac{\pi_2(y)}y-\frac{\pi_2(x)}x
       +\int_x^y\frac{\pi_2(t)}{t^2}\,\mathrm dt.
$$
由定理 128.2，$\pi_2(y)/y\to0$，积分的绝对值至多为非负函数 $C/[t(\log t)^2]$ 从 $x$ 到 $y$ 的积分。令 $y\to\infty$，由非负项及可积主控，得到有限的无穷尾和
$$
 0\le\sum_{\substack{p>x\\p,p+2\text{ 素数}}}\frac1p
 \le\int_x^\infty\frac{C}{t(\log t)^2}\,\mathrm dt=\frac C{\log x}
$$
（这里忽略非正项 $-\pi_2(x)/x$ 只会放大上界）。这就是所求尾部估计。

</div>

<div data-mb-solution="ch128-ex05-answer" data-mb-for="ch128-ex05">

**练习 128.5 解。** 对每个 $p\in\mathcal P$，排除的类数小于 $p$，可任选一个余数 $a_p$ 不在 $\{0,-2\}\pmod p$ 中。由于素数无限（第一章），可选两个不同的素数 $r,s$ 均不在有限集合中。给出同余条件
$$
 n\equiv a_p\pmod p\ (p\in\mathcal P),\qquad
 n\equiv0\pmod r,\qquad n\equiv-2\pmod s.
$$
所有模数都是不同素数，两两互素，中国剩余定理给出唯一的合成模数 $rs\prod_{p\in\mathcal P}p$ 下的余数类。该类中有无限多个正整数，并可选任意大的 $n>\max(r,s)$。它们通过全部原筛选，但 $r\mid n$、$s\mid(n+2)$，且两项都严格大于对应的素因子，所以都是合数。这一构造表明固定有限筛选不等价于素性，不能从筛选条件本身得到孪生素数无限性。

</div>
