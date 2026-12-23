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

由 \(R_n=n!(e-S_n)\) 及 \(1/(n+1)<R_n<1/n\)，有
\[
 \frac{1}{(n+1)!}<e-S_n<\frac{1}{n\,n!}
       =\frac{1+1/n}{(n+1)!}.
\]
故 \((n+1)!(e-S_n)\) 在 \(1\) 与 \(1+1/n\) 之间，趋于 \(1\)。首个缺失项不仅给下界，也给了等价量。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

用 \(n=q\)，则 \(q!p/q\) 为整数，\(q!e=B_q+R_q\)，其中 \(0<R_q<1/q\le1/2\)。在此范围，\(q!e\) 到整数的最近距离就是 \(R_q\)：左侧最近整数 \(B_q\) 距离 \(R_q\)，右侧最近整数 \(B_q+1\) 距离 \(1-R_q>R_q\)。因此
\[
 q!|e-p/q|\ge R_q>1/(q+1).
\]
若只知道 \(R_q<1\)，最近整数可能反在右边，就不能直接用 \(R_q\) 作下界。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

\(n=1\) 时 \(f_1=b\pi x-bx^2\)，所以 \(F_1(0)=0-(-2b)=2b\)。\(n=2\) 时 \(f_2=b^2(\pi^2x^2-2\pi x^3+x^4)/2\)，故 \(f_2''(0)=b^2\pi^2=ab\)、\(f_2^{(4)}(0)=12b^2\)，得 \(F_2(0)=12b^2-ab\)。端点对称性给出 \(I_1=4b,\ I_2=24b^2-2ab\)，这些等式是在反设下的端点计算，不是把任意 \(a,b\) 代入的积分公式。奇阶导数在 \(F_n\) 的定义中没有出现；它们若出现在 \(F_n'\)，也被端点上的 \(\sin x=0\) 消去。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

若 \(P\ne0\)，取 \(J=\lfloor\deg P/2\rfloor\)，令 \(F=\sum_{j=0}^J(-1)^jP^{(2j)}\)，则 \(F''+F=P\) 由相邻项抵消；若 \(P=0\) 可取 \(F=0\)。若两个多项式都满足方程，其差 \(H\) 满足 \(H''+H=0\)。对于非零 \(H\)，最高次项不可能被低两次的 \(H''\) 消掉，矛盾，因此多项式解唯一。取 \(P=x^2\)，得 \(F=x^2-2\)。边界公式给积分 \(F(\pi)+F(0)=\pi^2-4\)。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

若 \(e^{1/m}\) 是有理数，它非零，任何整数次幂（负次幂也一样）仍是有理数。取 \(m\) 次幂就使 \(e\) 有理，矛盾。对 \(e^s\) 则不同：从一个整数次幂有理，不能推出底数有理，例如 \((\sqrt2)^2=2\)。本题只说明这一步推理不能用，不是说较一般的指数无理性命题不成立。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

\(D_2=2,\ D_3=6,\ D_5=60\)。对 \(n=5\)，\(\lceil n/2\rceil=3\)，所以 \(D_3\binom52=6\cdot10=60\)，确是 \(D_5\) 的倍数。若改用 \(D_2\) 则只有 \(20\)，漏掉素因子 \(3\)。在原证明中，素幂 \(3\) 并不大于较长一半的长度 \(3\)，因而不能指望二项式系数提供它所需的指数；它正是由 \(D_3\) 而非 \(D_2\) 提供。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

\(n=1\) 的被积函数为 \(-1+3/x-2/x^2\)，积分为 \(I_1=3\log2-2\)。当 \(n=2\)，被积函数展开为 \(x-6+13/x-12/x^2+4/x^3\)，积分为
\[
 (4-1)/2-6+13\log2-12(1-1/2)+2(1-1/4)
 =13\log2-9.
\]
两个积分严格为正，所以 \(\log2>2/3\)、\(\log2>9/13\)，且 \(9/13>2/3\)（交叉相乘得 \(27>26\)）。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

此时 \(4M=4(12-2\sqrt{35})<1\) 等价于 \(47<8\sqrt{35}\)。两边为正，平方后得 \(2209<2240\)，所以定理适用。把端点同时乘 \(c\) 后，\(M\) 变为 \(cM\)，而 \(L\) 不变。由于 \(M>0\)，足够大的 \(c\) 会使 \(4cM\ge1\)。这只是给定积分在新端点上的余量界不再够强；原来用 \(a=5,b=7\) 得到的无理性结论当然不变。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

由 \(I_n\le LM^n\) 得上极限不超过 \(M\)。反向取 \(0<\eta<M\)。被取幂的函数在内点 \(\sqrt{ab}\) 达到 \(M\)，且连续，故存在一个正长度的子区间 \(J_\eta\subset(a,b)\) 上函数皆不少于 \(M-\eta\)。于是
\[
 I_n\ge (M-\eta)^n\int_{J_\eta}\frac{dx}{x}.
\]
后一积分是固定正数，取 \(n\) 次方根再令 \(n\to\infty\)，得下极限至少为 \(M-\eta\)；令 \(\eta\downarrow0\) 得结论。乘公共分母后的 \(4M\) 只是上界，不能由这里推出那个乘积的精确极限。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

设 \(z_h=\binom nh a^{(n-h)/2}b^{h/2}\ge0\)，则 \(C_n=\sum_hz_h^2\)，且 \(\sum_hz_h=(\sqrt a+\sqrt b)^n\)。由 Cauchy–Schwarz 及非负性，
\[
 \frac{(\sqrt a+\sqrt b)^{2n}}{n+1}
 \le C_n\le(\sqrt a+\sqrt b)^{2n}.
\]
取 \(n\) 次方根得极限 \((\sqrt a+\sqrt b)^2\)。有理逼近的误差为 \(L-B_n/A_n=I_n/C_n>0\)，故由第 4 题其 \(n\) 次方根趋于
\[
 \frac{M}{(\sqrt a+\sqrt b)^2}
 =\left(\frac{\sqrt b-\sqrt a}{\sqrt b+\sqrt a}\right)^2 .
\]
这个极限依赖两端之比；同时按同一个因子缩放端点时，分子与分母上的缩放正好相消。

</div>
