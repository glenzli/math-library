# 习题解答

## 第一章

[返回第一章习题](01_divisibility_and_valuation_rings.md#习题)

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 分母 $10,5,14$ 都不被 $3$ 整除，三者的值依次为 $3,1,2$。它们的非零单位因子不影响所生成的理想。因此 $I=27\mathbb Z_{(3)}$、$J=3\mathbb Z_{(3)}$、$L=9\mathbb Z_{(3)}$。负号即单位 $-1$，故 $-6/5$ 与 $6/5$ 的值和理想相同。由 $I\subseteq L\subseteq J$ 得 $I+J+L=J$，$I\cap J\cap L=I$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 对非零 $a(t),b(t)$，各提出 $t$ 的最高可整除幂，余下因子的常数项非零。两式交叉相乘可验证次数之差与 $a/b$ 的写法无关。乘法使两个最低次数相加，通分后看分子加法则给出赋值不等式。若 $v(a/b)\ge0$，约去分母中的全部 $t$ 次幂，便可用常数项非零的分母表示它；反过来，用这种分母表示的分式必取非负值。这正是 $k[t]_{(t)}$。

$f$ 的分子值 $0$、分母值 $1$，故 $v(f)=-1$。$g$ 的值为 $2$，所以 $v(fg)=1$。而 $v(f^{-1})=1<2=v(g)$，由严格最低项规则得 $v(f^{-1}+g)=1$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** $R$ 中每个元素可写成 $a/6^n$。若 $7/5=a/6^n$，就有 $7\cdot6^n=5a$，模 $5$ 得矛盾；同样，若 $5/7=a/6^n$，模 $7$ 也矛盾。因此在 $R$ 中两者不可比。模 $5$ 后 $6$ 可逆，约化映射 $R\to\mathbb F_5$ 满射且核为 $5R$，故它是极大理想。

一个 $(a/6^n)/(b/6^m)$ 属于 $R_{5R}$ 时，分母的分子 $b$ 不被 $5$ 整除，因此这个有理数可用与 $5$ 互素的分母表示。反过来，若 $a/b$ 中整数 $b$ 与 $5$ 互素，则 $b\in R\setminus 5R$，故 $a/b\in R_{5R}$。所以 $R_{5R}=\mathbb Z_{(5)}$。在这里 $7$ 是单位，$5$ 有值 $1$，所以 $7$ 整除 $5$，生成的主理想包含 $(5)$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 两者都有 $v(f)=v(g)=3$，并且两项在次数 $3$ 与 $4$ 的系数抵消，故 $f+g=t^6$，值为 $6$。仅凭两者的最小值 $3$ 只能得到下界。$h$ 以 $t^5$ 为最低项，所以 $v(h)=5$，由严格最低项规则得 $v(f+h)=3$。乘积则用乘法公式，$v(fg)=3+3=6$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 若只有一项，结论直接成立。否则记唯一最小值项为 $x_j$。对其余各项反复用赋值不等式，得 $\sum_{i\ne j}x_i$ 的值至少等于其余各项的最小值，因而严格大于 $v(x_j)$。一次严格最低项规则即给出整个和的值等于 $v(x_j)$，所以和非零。在 $k((t))$ 中，$1+(-1)=0$，而 $1+(-1+t)=t\ne0$。两例的两个加数都具有最小值 $0$。

</div>

## 第二章

[返回第二章习题](02_discrete_valuations_and_ideal_chains.md#习题)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 丢弃次数 $\ge n$ 的项，可把每个商类写成 $a_0+a_1t+\cdots+a_{n-1}t^{n-1}$。若这个多项式落在 $(t^n)$，各系数全为零，所以 $1,t,\ldots,t^{n-1}$ 的商类构成基。乘以 $t^r$ 定义
$$
k[[t]]/(t^n)\longrightarrow (t^r)/(t^{r+n}),\qquad [a]\longmapsto[t^r a].
$$
加上 $t^n$ 的倍数并不改变像，故良定义。它满射，因为 $(t^r)$ 中每项都是 $t^r$ 的倍数；若 $t^r a\in (t^{r+n})$，在整环中约去 $t^r$ 得 $a\in(t^n)$，所以也单射。故右边维数为 $n$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** $1+t$ 与 $1+t^3$ 的常数项都非零，故是单位。所以 $(f)=(t^4)\subseteq(t^2)=(g)$，两理想的和为 $(t^2)$，交为 $(t^4)$。若非零元在所有 $(t^n)$ 中，则它的整数值至少是任意的 $n$，不可能。故这个交为零理想。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 取非零素理想 $Q$。任何属于 $Q$ 的非零元素均为非单位。若某个 $a\in Q$ 的第一坐标为零，则 $v(a)=(0,r)$ 且 $r\ge1$，所以 $a/u^r$ 为单位。于是 $u^r\in Q$，素性给出 $u\in Q$。这时 $\mathfrak m=(u)\subseteq Q$，故 $Q=\mathfrak m$。

否则 $Q\subseteq P$。取 $0\ne a\in Q$ 并记其第一坐标为 $m>0$。对任意 $0\ne b\in P$，设其第一坐标为 $n>0$。选整数 $r$ 使 $rn>m$，则 $v(b^r)>v(a)$，所以 $b^r\in aV\subseteq Q$。再用素性得到 $b\in Q$，因而 $Q=P$。零理想为素理想，因为 $V$ 是整环；命题 2.5 已验证另外两者的素性。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 三个值依次为 $(-1,1),(1,-3),(0,-2)$，第三个由两项第一坐标不等直接取最低项。只有 $t/u^3$ 属于 $V$，并且它的第一坐标为正，所以也属于 $P$。

取任意有限非零候选生成元 $a_1,\ldots,a_r\in P$。按字典序选其中值最小的 $a$，则候选生成的理想就是 $aV$。但 $a/u$ 仍具有正的第一坐标，故在 $P$；它的值比 $v(a)$ 小，故不在 $aV$。全零或空候选只生成零理想，也达不到 $P$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 因 $t=t^3/t^2$，分式域包含 $k(t)$，另一包含来自 $A\subseteq k(t)$。$A$ 中的分式可取分子、分母在 $k[t^2,t^3]$，分母的常数项非零。若 $t=f/g$，则 $f=tg$ 具有非零一次项，无法属于 $k[t^2,t^3]$。若 $t^{-1}=f/g$，则 $g=tf$ 的常数项为零，也矛盾。

这座局部环的极大理想由 $t^2,t^3$ 生成。若它是 $(a)$，则 $a$ 是非零非单位，且 $v_t(a)\ge2$，因为它的分子没有常数项或一次项。由 $t^2/a\in A$ 得 $v_t(a)\le2$，故等于 $2$。但是 $t^3/a$ 的值为 $1$，而 $A$ 中任何非零分式的值只能是 $0$ 或至少 $2$，又一次矛盾。因此极大理想非主。

</div>

## 第三章

[返回第三章习题](03_locally_principal_ideals_and_pruefer_domains.md#习题)

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** $6,10$ 都被 $2$ 整除，而且 $2=2\cdot6-10$，所以 $I=2\mathbb Z$。$xI\subseteq\mathbb Z$ 恰等价于 $2x\in\mathbb Z$，故 $I^{-1}=\tfrac12\mathbb Z$。因此 $I_{(2)}=2\mathbb Z_{(2)}$，而 $2$ 在 $\mathbb Z_{(3)}$ 中可逆，$I_{(3)}=\mathbb Z_{(3)}$。$3$ 在 $\mathbb Z_{(2)}$ 中值为零，不能属于 $2\mathbb Z_{(2)}$，所以 $(2)$ 处的局部环已经排除 $3\in I$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** $A\subseteq I^{-1}$。取 $r\in I^{-1}$，设 $rx=a/s$、$ry=b/t$，其中 $a,b,s,t\in k[x,y]$ 且 $s,t$ 的常数项均非零。比较 $y(rx)=x(ry)$ 得 $y a t=x b s$。模 $x$ 后，$\bar t$ 常数项非零，$\bar y$ 也不为零，而 $k[y]$ 是整环，故 $\bar a=0$。写 $a=xa'$，在分式域约去 $x$ 得 $r=a'/s\in A$。于是 $I^{-1}=A$。因为 $II^{-1}=I=(x,y)A\subsetneq A$，由命题 3.2 知 $I$ 不可逆。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 记 $W=k((u))[[t]]$，它由 $0$ 与第一坐标非负的元素组成。若 $r\in W$ 且 $0\ne a\in P$，则 $ra$ 的第一坐标为正，所以 $ra\in V$，得到 $W\subseteq P^{-1}$。若 $r$ 的第一坐标小于 $-1$，则 $rt$ 的第一坐标为负，故 $r\notin P^{-1}$。若 $v(r)=(-1,m)$，取 $a=t u^{-m-1}\in P$，则 $v(ra)=(0,-1)$，仍有 $ra\notin V$。因此 $P^{-1}=W$。

由于 $V\setminus P$ 中所有元素的第一坐标都是零，$V_P\subseteq W$。对于 $r\in W^\times$，取足够大的 $n\ge0$ 使 $u^n r$ 的第二坐标非负，则 $u^n r\in V$ 且 $u^n\notin P$，所以 $r\in V_P$。$W$ 中第一坐标为正的元素本来就在 $V$，零元也在，故 $V_P=W$。而 $P_P=tW$，因为 $P=tW$ 并且除以 $V\setminus P$ 的元素保持正的第一坐标。于是作为 $V_P$ 的分式理想有 $(P_P)^{-1}=t^{-1}W$。局部化 $P^{-1}=W$ 时这些分母早已在 $W$ 中可逆，所以 $(P^{-1})_P=W$。因为 $t^{-1}\in(P_P)^{-1}$ 而 $t^{-1}\notin W$，包含严格。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 置 $B=k[t]_{(t)}$。由于 $A\subseteq B$ 且 $t\in B$，有 $A[t]\subseteq B$。反过来，写 $g(t)=g_{\rm e}(t^2)+t g_{\rm o}(t^2)$，则
$$
g(t)g(-t)=g_{\rm e}(t^2)^2-t^2g_{\rm o}(t^2)^2\in k[t^2].
$$
这个乘积的常数项是 $g(0)^2$，当 $g(0)\ne0$ 时它在 $A$ 是单位。等式的交叉项在任意特征抵消，特征二时原式变成 $g(t)^2$ 仍成立。因此 $1/g(t)=g(-t)/(g(t)g(-t))\in A[t]$，从而 $B=A[t]$。

由 $t^2\in A$ 可把 $B$ 的任意元写成 $a+bt$（$a,b\in A$）。它满足 $X^2-2aX+a^2-b^2t^2=0$，所以在 $A$ 上整。反过来，$k(t)$ 中任何在 $A$ 上整的元也在 $B$ 上整，而 $B$ 是赋值环，按推论 1.7 已整闭，故它在 $B$ 中。这证明 $B$ 是所求整闭包。练习 2.5 中已有 $t\notin A$，故 $A$ 非整闭，由推论 3.6 得它非 Prüfer。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 在赋值环 $V$ 中，每个非零有限生成理想都是主理想 $aV$，它的逆是 $a^{-1}V$，故 $V$ 是 Prüfer 整环。练习 2.4 已证明 $P$ 并非有限生成。若 $P$ 可逆，则由命题 3.2 它必须有限生成，矛盾。所以 $P$ 不可逆。定义 3.4 所要求可逆的只是非零有限生成理想，这个 $P$ 不属于该类。

</div>
