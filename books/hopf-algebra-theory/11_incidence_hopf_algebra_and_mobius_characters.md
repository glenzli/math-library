# 第十一章　偏序区间的 Hopf 代数与 Möbius 反演

从偏序下端读到上端，中途每多选一个切点，就把原区间分成更多小段。把所有切法排成一张余乘表后，第四章的卷积逆便自动带来交替符号。Möbius 数不是另造一套符号规则：它是用一个最简单的特征去读取反极的结果。这个做法还能把普通的弱链计数延伸到负整数参数。

本章在 $\mathbb Q$ 上工作。一个有限偏序 $P$ 若有最小元 $\hat0$、最大元 $\hat1$，称为有界偏序。这里还要求有秩函数：$\hat0$ 的秩为零，每跨一条覆盖关系秩增一。记 $r(P)=\operatorname{rk}(\hat1)$；只有一个点时秩为零。区间 $[u,v]_P$ 继承顺序，把秩减去 $\operatorname{rk}(u)$ 即得自己的秩函数。

## 11.1　笛卡尔积保留并列，余乘保留切点

令 $\mathcal I$ 的一组基由有限有界有秩偏序的同构类 $\langle P\rangle$ 组成。定义
$$
\begin{aligned}
\langle P\rangle\langle Q\rangle&=\langle P\times Q\rangle,\\
\Delta\langle P\rangle&=\sum_{u\in P}\langle[\hat0,u]_P\rangle\otimes\langle[u,\hat1]_P\rangle,\\
\epsilon\langle P\rangle&=\begin{cases}1,&r(P)=0,\\0,&r(P)>0.\end{cases}
\end{aligned}
\tag{11.1}
$$
这里 $P\times Q$ 是逐坐标偏序；单位 $1$ 是一点偏序。即使两个切点对应同一对区间类，它们也在和式中各算一次。

**命题 11.1（关联 Hopf 代数）。** 式 (11.1) 给出连通分次交换 Hopf 代数，次数为 $r(P)$。它不一定余交换。

**证明。** 笛卡尔积的结合、交换及单位同构给出代数律。积偏序的一条覆盖关系恰在一个坐标上跨一条覆盖关系，另一坐标不动：若两坐标都严格增加，只替换其中一个便给出中间点；若一个坐标不是覆盖，同样可以插入中间点。因此积秩相加。在切点 $u$ 附近，两段的秩之和为 $r(P)$，所以余乘也尊重次数；次数零恰由一点偏序张成。

两种连续余乘的结果都对全部 $\hat0\le u\le v\le\hat1$ 求和，张量三个区间 $[\hat0,u]$、$[u,v]$、$[v,\hat1]$，所以余结合。余单位分别选出 $u=\hat0$ 或 $u=\hat1$。积偏序在 $(u,v)$ 的下区间是两个下区间的积，上区间同理；逐点展开便有 $\Delta(\langle P\rangle\langle Q\rangle)=\Delta\langle P\rangle\,\Delta\langle Q\rangle$。余单位也保乘法，因为积秩为零当且仅当两边秩均为零。由第四章的连通分次卷积逆存在定理，这个双代数有反极。

例如取 $\hat0<a,b<c<\hat1$（$a,b$ 互不可比）。记长度为 $j$ 的链类为 $C_j$、两原子的布尔格为 $B_2$，删去两个端点项后，余乘等于 $2C_1\otimes C_2+B_2\otimes C_1$。$B_2$ 与 $C_2$ 不同，因此交换两个输出并不给同一张余乘表。$\square$

## 11.2　反极按严格链交替求和

**定理 11.2（严格切分的反极公式）。** 对任意这样的 $P$，
$$
S(\langle P\rangle)=
\sum_{j=0}^{r(P)}(-1)^j
\sum_{\hat0=u_0<u_1<\cdots<u_j=\hat1}
\prod_{i=1}^j\langle[u_{i-1},u_i]_P\rangle .
\tag{11.2}
$$
$j=0$ 的内和仅在一点偏序时取空积 $1$，其余情形取零。

**证明。** 在 $\operatorname{End}(\mathcal I)$ 中，记 $U=\eta\epsilon$ 为卷积单位，$\eta$ 为单位映射，记 $J=\operatorname{id}-U$。第四章给出 $S=\sum_{j\ge0}(-1)^j J^{\star j}$，在每个次数有限。展开 $j$ 重余乘，是对弱链 $\hat0=u_0\le\cdots\le u_j=\hat1$ 得到 $j$ 个区间因子。任一相邻点相等，$J$ 就把这一点区间送成零；若相邻点不同，秩为正，$J$ 保留这段。最后的乘法给区间类的乘积，严格链至多有 $r(P)$ 段。卷积零次幂是 $U$，给出规定的 $j=0$ 项。$\square$

**例 11.3（同为秩二，切法的重数不同）。** 若 $P$ 的中间层有 $d$ 个互不可比元素，则 $S(\langle P\rangle)=-\langle P\rangle+d\,C_1^2$。第一项保留原区间，第二项为每个中间点分别切开。$d=1$ 是三点链 $C_2$，$d=2$ 是布尔格 $B_2=C_1^2$；它们虽然次数相同，反极却不同。

## 11.3　把每个区间计为一：Möbius 数与链计数多项式

令 $\zeta:\mathcal I\to\mathbb Q$ 在每个偏序类上取 $1$，线性延拓。它是代数同态，因为积类的读数仍为 $1$。令
$$
\mu_P(u,v)=(\zeta\circ S)(\langle[u,v]_P\rangle)\qquad(u\le v).
$$

**定理 11.4（特征卷积与 Möbius 反演）。** $\mu_P$ 满足
$$
\sum_{u\le w\le v}\mu_P(u,w)=\mathbf 1_{u=v}
=\sum_{u\le w\le v}\mu_P(w,v).
\tag{11.3}
$$
这两式都能单独唯一确定 $\mu_P$。若 $g(v)=\sum_{u\le v} f(u)$，则
$$
f(v)=\sum_{u\le v}\mu_P(u,v)g(u).
$$

**证明。** 因 $\zeta$ 为乘法同态，把它作用在反极的两个卷积逆等式上，得到 $\zeta\circ S$ 是 $\zeta$ 的双侧卷积逆（卷积单位现在是标量值映射 $\epsilon$）。在区间 $[u,v]_P$ 评价，并用 (11.1)，就得到 (11.3)。左式在 $u=v$ 给 $1$，在 $u<v$ 时将 $\mu_P(u,v)$ 表成较短区间的值；右式同理，故唯一。把 $g$ 的展开代入反演公式后，$f(w)$ 的系数为 $\sum_{w\le u\le v}\mu_P(u,v)=\mathbf 1_{w=v}$。$\square$

对整数 $m\ge0$，记 $F_P(m)=\zeta^{\star m}(\langle P\rangle)$，卷积零次幂为 $\epsilon$。它数的是 $\hat0=u_0\le \cdots\le u_m=\hat1$ 的 $m$ 段弱链。若 $c_j(P)$ 为 $j$ 段严格链的数目，则
$$
F_P(t)=\sum_{j=0}^{r(P)}c_j(P)\binom{t}{j}\in\mathbb Q[t].
\tag{11.4}
$$
因为从弱链删去原地重复的步得到严格链，再选择 $m$ 个步位中的 $j$ 个位置还原即可。式 (11.4) 在负整数上仍有卷积意义。

**命题 11.5（负参数也是卷积幂）。** 对整数 $m\ge0$，$F_P(-m)=(\zeta\circ S)^{\star m}(\langle P\rangle)$。特别地，$F_P(-1)=\mu_P(\hat0,\hat1)$。

**证明。** 在弱链的第 $m$ 步切开，得到对非负整数 $m,n$ 的恒等式
$$
F_P(m+n)=\sum_{u\in P} F_{[\hat0,u]_P}(m)\,F_{[u,\hat1]_P}(n).
$$
两边都是参数多项式，逐变量在所有非负整数相等，故为多项式恒等式。令一参数为 $m$、另一参数为 $-m$，右边是两个参数读数的卷积，左边是 $F_P(0)=\epsilon(\langle P\rangle)$。换个次序也成立，所以负参数给 $\zeta^{\star m}$ 的卷积逆，即 $(\zeta\circ S)^{\star m}$。$\square$

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 对秩为 $r$ 的链 $C_r$，求余乘和 $F_{C_r}(m)$。由负参数求 $\mu_{C_r}(\hat0,\hat1)$，并直接算 $S(C_2)$。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 对 $d$ 元集的布尔格 $B_d$，求余乘、反极及 $F_{B_d}(m)$。可以用「每个底层元素何时首次加入」解释弱链的计数。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 对命题 11.1 末尾的偏序 $P$，写出余乘并证明不余交换。用两种办法算其端点 Möbius 数：一次直接递推，一次用反极。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 令 $M_d$ 为中间层有 $d\ge1$ 个元素的秩二有界偏序。求 $F_{M_d}(t)$、$F_{M_d}(-1)$，并检查与反极公式一致。对一点偏序与这个秩二偏序，说明 $c_0$ 为什么不同。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 对 $C_r\times B_d$（$r,d\ge1$），求 $F(m)$ 与 $F(-m)$，$m\ge1$。说明负参数的绝对值什么时候为零，并解释这与弱链数本身有何区别。

</div>
