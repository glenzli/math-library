# 第七十四章　迭代 Laurent 域的 Milnor K 环：平方自由基与剩余坐标

单次 Laurent 扩张在模整数的 Milnor 环里只增加一个均匀化方向，而迭代扩张会形成多方向的符号。它们的顺序、平方及乘积由分次交换性控制，不等同于普通多项式环，也不总是外代数。本章建立精确的平方自由基，从中计算有限域、代数闭域和实数域上迭代 Laurent 域的各阶 Milnor K 群。

## 74.1 逐层构造与平方自由基

设 $k_0=k$，递归定义 $k_i=k_{i-1}((t_i))$，$i=1,\ldots,r$。固定整数 $m\ge2$ 且 $m\cdot1_k\ne0$，令
$$
 A=K_*^M(k)/m,\quad B_i=K_*^M(k_i)/m,\quad
 \epsilon_i=\{t_i\}\in(B_i)_1.
$$
每层的系数域通过上一章的分裂注入下一层，故可把 $A,\epsilon_1,\ldots,\epsilon_r$ 都视为 $B_r$ 中的元素。记 $\lambda=\{-1\}\in A_1$，它在每层的像一致。应用 (73.6) 得
$$
 B_i=B_{i-1}[\epsilon_i;\sigma]/
 (\epsilon_i^2-\lambda\epsilon_i).
 \tag{74.1}
$$
对每个子集 $S=\{i_1<\cdots<i_s\}\subseteq[r]$，令
$$
 \epsilon_S=\epsilon_{i_1}\cdots\epsilon_{i_s},
 \qquad\epsilon_\varnothing=1.
$$
逐层展开 $B_i=B_{i-1}\oplus B_{i-1}\epsilon_i$。归纳中两个直和分别对应不含 $i$ 与含 $i$ 的子集，所以给出直和而非仅仅生成关系：
$$
 \boxed{(B_r)_n=\bigoplus_{S\subseteq[r]} A_{n-|S|}\epsilon_S.}
 \tag{74.2}
$$
这里 $A_j=0$ 对 $j<0$。特别地 $B_r$ 为以 $2^r$ 个平方自由单项式为基的分次左 $A$ 模，各基向量的次数为子集基数。

各均匀化方向之间有
$$
 \epsilon_i\epsilon_j=-\epsilon_j\epsilon_i\quad(i\ne j),
 \qquad\epsilon_i^2=\lambda\epsilon_i.
 \tag{74.3}
$$
同时 $\epsilon_i a=(-1)^d a\epsilon_i$ 对 $a\in A_d$。这些关系连同 $A$ 的乘法足以计算整个环，并且不会隐含额外加法关系：任何单项式可按 (74.3) 改写成 (74.2) 的形状，而这些标准表达已通过迭代直和证明唯一。例如
$$
 \epsilon_2\epsilon_1\epsilon_2
 =-\lambda\epsilon_1\epsilon_2,\qquad
 \epsilon_1^2\epsilon_2^2=\lambda^2\epsilon_1\epsilon_2 .
$$
移动 $\lambda$ 所出现的负号对含 $\lambda$ 的项无影响，因为 $2\lambda=0$。

## 74.2 连续温和剩余如何读取系数

第 $i$ 层专门化记为 $s_i:B_i\to B_{i-1}$，取二项表达的常数坐标；温和剩余记为 $\partial_i$，取右侧 $\epsilon_i$ 的系数，对次数降低一。给定子集 $S\subseteq[r]$，从 $i=r$ 向 $1$ 依次操作，若 $i\in S$ 就用 $\partial_i$，否则用 $s_i$。得到的复合群同态记为 $P_S$。对标准基，有
$$
 P_S(a\epsilon_T)=
 \begin{cases}a,&T=S,\\0,&T\ne S.\end{cases}
 \tag{74.4}
$$
原因是层 $i$ 上，含 $i$ 的标准单项式恰在右端带 $\epsilon_i$；其余单项式没有此因子。只要 $S,T$ 在一个位置不同，该位置的操作就消去此项。全部位置相同才逐个剥去对应均匀化方向且不引入额外符号。

若给定高阶符号至少一个 $P_S$ 非零则原类非零；若所有坐标为零，按 (74.2) 原类为零。这一判别要求对每层同时考虑专门化和温和剩余，只取某一条连续温和剩余路径并不能测试所有项。

## 74.3 有限基域：各阶的大小和消失

令 $k=\mathbb F_q$，且 $\gcd(q,m)=1$。第七十二章已证明 $K_n^M(\mathbb F_q)=0$ 对 $n\ge2$。剩余次数中，$K_0^M(\mathbb F_q)=\mathbb Z$，而 $K_1^M(\mathbb F_q)=\mathbb F_q^\times$ 是 $q-1$ 阶循环群。设 $d=\gcd(q-1,m)$，选生成元 $g$，令 $x=\{g\}\bmod m$。则
$$
 A_0\cong\mathbb Z/m,\quad A_1\cong\mathbb Z/d,\quad
 A_n=0\quad(n\ge2).
$$
环的次数一元素 $x$ 满足 $dx=0$、$x^2=0$。若 $q$ 为奇数，$-1=g^{(q-1)/2}$，所以 $\lambda=((q-1)/2)x$；若 $q$ 为偶数则 $\lambda=0$。

从 (74.2) 得到每个次数的显式群同构
$$
 \boxed{(B_r)_n\cong
 (\mathbb Z/m)^{\binom rn}\oplus
 (\mathbb Z/d)^{\binom r{n-1}}.}
 \tag{74.5}
$$
约定二项系数在下标不在 $0,\ldots,r$ 时为零。故 $n>r+1$ 时群消失，$n=r+1$ 时群为 $\mathbb Z/d$，它在 $d=1$ 时也消失。每个群的大小是 $m^{\binom rn}d^{\binom r{n-1}}$。这里没有用大小猜测同构，而是先给出直接可取坐标的分解。

**例 1。** 取 $q=3,m=2,r=2$，则 $x=\{-1\}\ne0$，$\lambda=x$，$x^2=0$。各阶维数为 $1,3,3,1$，其后为零。次数三的非零类是 $x\epsilon_1\epsilon_2$。又 $\epsilon_1^2=x\epsilon_1\ne0$，这说明即使在模二环中，均匀化方向也不是外代数生成元。

**例 2。** 取 $q=5,m=2,r=2$。维数与例 1 相同，但 $\lambda=2x=0$，于是 $\epsilon_i^2=0$。例 1 存在次数一元素的非零平方；例 2 任意次数一元素平方为零（模二下交叉项相消）。故这两个分次环不能同构。

## 74.4 代数闭基域：真正的外代数情形

若 $k$ 为代数闭域且 $m\cdot1_k\ne0$，则每个 $a\in k^\times$ 都可写为 $b^m$。因此每个正次数符号都是 $m$ 的倍数（在第一个参数开根即可），故 $A_n=0$ 对 $n\ge1$。这时 $A_0=\mathbb Z/m$、$\lambda=0$，(74.2) 和 (74.3) 给出
$$
 K_*^M(k_r)/m\cong
 \bigwedge_{\mathbb Z/m}(\epsilon_1,\ldots,\epsilon_r).
 \tag{74.6}
$$
外代数此处按张量代数商的定义要求所有次数一向量的平方为零，即使在模二下仍保留此条件。两个环标准基一致、乘法一致，因而这是分次环同构，而不只是分次群同构。

例如 $k=\mathbb C,r=3$ 时，$\{t_1,t_2,t_3\}\bmod m$ 的阶恰为 $m$，因为连续三次温和剩余给 $1\bmod m$，也可由 (74.2) 的唯一最高次基读出。

## 74.5 实基域：任意高阶的非消失

令 $k=\mathbb R,m=2$，记 $x=\{-1\}\bmod2$。正实数都是平方，负实数是 $-1$ 与一个平方的乘积。所以每个纯符号在模二后是 $0$ 或 $x^n$，从而每个 $A_n$ 至多有两个元素。要证明 $x^n$ 非零，定义
$$
 \chi:\mathbb R^\times\to\mathbb F_2,\qquad
 \chi(a)=\begin{cases}0,&a>0,\\1,&a<0.\end{cases}
$$
这是乘法群至加法群的同态。令形式变量 $X$ 为次数一，按 $\{a\}\mapsto\chi(a)X$ 定义张量代数映射。对 $a\ne0,1$，$a$ 与 $1-a$ 不可能同时为负，故 $(\chi(a)X)(\chi(1-a)X)=0$，映射消去全部 Steinberg 关系并下降至 $A$。它将 $x^n$ 送为 $X^n\ne0$，所以
$$
 A\cong\mathbb F_2[x],\qquad\deg x=1.
$$
特别是 $\lambda=x$，由 (74.1) 推出
$$
 K_*^M(k_r)/2\cong
 \mathbb F_2[x,\epsilon_1,\ldots,\epsilon_r]/
 (\epsilon_i^2-x\epsilon_i:1\le i\le r).
 \tag{74.7}
$$
所有变量在模二下交换。由标准基得每个次数 $n$ 的 $\mathbb F_2$ 维数为
$$
 \sum_{s=0}^{\min(n,r)}\binom rs,
$$
当 $n\ge r$ 恒为 $2^r$。因此不存在有限域例子中的最终消失。若改用奇数模 $m$，每个非零实数都有 $m$ 次实根，实系数域的正次数群模 $m$ 都消失，得到与 (74.6) 一样的外代数形式。可见整数模和系数域共同决定平方及高阶消失，不应仅由 Laurent 方向数量推断。

## 习题

<div data-mb-exercise="ch74-ex01">

在 $r=3$ 的情形，设 $\eta=a+b\epsilon_1\epsilon_3+c\epsilon_2\epsilon_3$ 为次数 $n$ 的元素，写出读取 $b,c$ 的复合映射，并解释其他两项为什么不会干扰各自结果。

</div>

<div data-mb-exercise="ch74-ex02">

令 $k=\mathbb F_7,m=6,r=2$。列出 $K_n^M(k_2)/6$ 在 $0\le n\le4$ 的群结构，求 $\epsilon_1^2\epsilon_2$ 的阶。

</div>

<div data-mb-exercise="ch74-ex03">

令 $k=\mathbb F_4,m=3,r=3$，求次数 $2,3,4,5$ 的群大小。若 $x$ 为系数域的次数一生成元，证明 $x\epsilon_1\epsilon_2\epsilon_3$ 非零，并求其阶。

</div>

<div data-mb-exercise="ch74-ex04">

设 $k=\mathbb C$、$r=4$、$m=8$。比较 $\epsilon_1\epsilon_3\epsilon_2$ 与 $\epsilon_2\epsilon_1\epsilon_3$，求这两个元素的阶，并计算平方 $(\epsilon_1+3\epsilon_2)^2$。

</div>

<div data-mb-exercise="ch74-ex05">

在 $\mathbb R((t_1))((t_2))$ 的模二环中，计算 $\epsilon_1^3\epsilon_2^2$ 并证明非零。给出次数五的完整基，求其维数。

</div>
