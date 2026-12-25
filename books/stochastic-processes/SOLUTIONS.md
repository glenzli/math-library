# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 初始分布为 $\delta_{\text{晴}}$。由命题 1.5，明天的分布是 $P$ 的晴行，后天则用这个分布再乘一次 $P$：
$$
\begin{aligned}
\mu_1&=(\tfrac34,\tfrac14,0),\\
\mu_2&=\tfrac34(\tfrac34,\tfrac14,0)+\tfrac14(\tfrac12,\tfrac14,\tfrac14)
=(\tfrac{11}{16},\tfrac14,\tfrac1{16}).
\end{aligned}
$$
明天若是晴天，第二步转雨的概率为零；明天若是雨天，第一步的概率已经为零。唯一有正概率的两步路线是晴、阴、雨。由命题 1.2，其概率为 $\tfrac14\cdot\tfrac14=\tfrac1{16}$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 设初始分布为 $(x,y,z)$，其中 $x,y,z\ge 0$ 且 $x+y+z=1$。由命题 1.5 和例 1.3 的矩阵，明天是阴天的概率总为 $\tfrac14$，明天是雨天的概率为 $\tfrac14y+\tfrac12z$。后者等于 $\tfrac14$ 时，明天是晴天的概率便等于 $\tfrac12$。因此要求恰好是
$$
y+2z=1,\qquad x+y+z=1.
$$
两式相减得 $x=z$。所以全体可能的初始分布为
$$
(s,1-2s,s),\qquad 0\le s\le\tfrac12.
$$
再知道以后各天的分布也不能唯一确定初始分布。由命题 1.5 和矩阵乘法的结合律，对每个整数 $t\ge 1$，都有 $\mu_t=\mu_1P^{t-1}$。例如 $(0,1,0)$ 和 $(\tfrac12,0,\tfrac12)$ 是两个不同的初始分布，却从时刻 $1$ 起有完全相同的各时刻分布。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 令 $f$ 在雨天取 $1$，在晴、阴两种天气取 $0$，并令 $T$ 为例 1.3 的转移算子。雨天总数是 $f(X_1)+f(X_2)+f(X_3)$。由命题 1.7 和期望的线性性，只需将 $Tf,T^2f,T^3f$ 的阴天坐标相加。直接计算得
$$
Tf=\begin{pmatrix}0\\ \tfrac14\\ \tfrac12\end{pmatrix},
\qquad
T^2f=\begin{pmatrix}\tfrac1{16}\\ \tfrac3{16}\\ \tfrac5{16}\end{pmatrix},
\qquad
(T^3f)(\text{阴})=\tfrac12\cdot\tfrac1{16}+\tfrac14\cdot\tfrac3{16}
+\tfrac14\cdot\tfrac5{16}=\tfrac5{32}.
$$
故雨天总数的期望为 $\tfrac14+\tfrac3{16}+\tfrac5{32}=\tfrac{19}{32}$。

再令 $h_n(i)$ 表示从 $i$ 出发、接下来 $n$ 天一天雨都不下的概率，取 $h_0(i)=1$。由命题 1.2，把各条无雨路径的第一步因子提出，剩下的路径从第一步到达的状态出发。第一步只能到晴或阴，故
$$
h_{n+1}(i)=p_{i,\text{晴}}h_n(\text{晴})+p_{i,\text{阴}}h_n(\text{阴}).
$$
先算得 $h_1(\text{晴})=1$、$h_1(\text{阴})=\tfrac34$。再用晴、阴两行，得到
$$
\begin{aligned}
h_2(\text{晴})&=\tfrac34+\tfrac14\cdot\tfrac34=\tfrac{15}{16},\\
h_2(\text{阴})&=\tfrac12+\tfrac14\cdot\tfrac34=\tfrac{11}{16},\\
h_3(\text{阴})&=\tfrac12\cdot\tfrac{15}{16}+\tfrac14\cdot\tfrac{11}{16}=\tfrac{41}{64}.
\end{aligned}
$$
取补事件，未来三天至少有一天是雨天的概率为 $\tfrac{23}{64}$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 按命题 1.11 证明中的平稳条件 $(a+b)r=a$，取 $r=\tfrac13$，得到 $b=2a$。反过来，这个等式也保证 $(\tfrac23,\tfrac13)$ 平稳。结合 $a,b\in[0,1]$，所有参数对为
$$
(a,b)=(a,2a),\qquad 0\le a\le\tfrac12.
$$
当 $a=0$ 时，$P=I$，平稳律不唯一，且从状态 $1$ 出发有 $r_t=1$，不趋于 $\tfrac13$。

当 $0<a\le\tfrac12$ 时，由命题 1.11，平稳律唯一，且从 $r_0=1$ 出发，对于 $t\ge 1$，
$$
r_t-\tfrac13=\tfrac23(1-3a)^t.
$$
这些参数都满足 $|1-3a|<1$，所以 $r_t\to\tfrac13$。具体地：

- $0<a<\tfrac13$ 时，乘子在 $0$ 与 $1$ 之间，偏差始终为正并严格递减。
- $a=\tfrac13$ 时，乘子为零，第一步达到 $\tfrac13$，此后保持。
- $\tfrac13<a\le\tfrac12$ 时，乘子为负且绝对值小于 $1$，偏差交替变号并趋于零。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 状态 $2$ 一旦到达便不会离开，因为它的一步转移行是 $(0,0,1)$。若在时刻 $t$ 还处于 $\{0,1\}$，那么此前每一步都必须留在这两个状态中。唯一这样的路线是从 $0$ 开始交替。由命题 1.2，其概率为 $q^t$，而且终点由 $t$ 的奇偶性决定。因此对每个整数 $t\ge 0$，
$$
\mu_t=
\begin{cases}
(q^t,0,1-q^t),&t\text{ 为偶数},\\
(0,q^t,1-q^t),&t\text{ 为奇数}.
\end{cases}
$$
由命题 1.4，从 $0$ 出发在时刻 $t$ 回到 $0$ 的概率就是 $(P^t)_{00}$。这个概率在正偶数步为 $q^t>0$，在奇数步为零。所以按定义 1.13，$R(0)=\{2,4,6,\ldots\}$，周期为 $2$。

由于 $0<q<1$，有 $q^t\to 0$，故 $\mu_t\to(0,0,1)$。与例 1.12 相比，允许返程的步数并未改变，但偶数步的返程概率不再恒为 $1$，而是趋于零。两条奇偶子列在状态 $0$ 上因此有同一个极限。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 从 $2$ 出发一步必到 $1$，因此 $M=1$ 时不可能有正的统一下界。从 $1$ 出发，若第一步到 $2$，则第二步回到 $1$，仍未吸收；若第一步去往其他状态，就已经吸收。因此
$$
\mathbb P_1(T\le 2)=\frac12+\frac16=\frac23.
$$
从 $2$ 出发，第一步必到 $1$，第二步吸收的概率同样为 $2/3$。从 $0$ 或 $3$ 出发，$T=0$。故最小的 $M$ 为 $2$，此时最大的 $\varepsilon$ 为 $2/3$。

该链的两个非吸收状态都有正概率路径进入吸收集合。由命题 2.4，记 $h=h_{\{3\}}$，则 $h(0)=0$、$h(3)=1$，且
$$
h(1)=\frac13 h(2)+\frac16,\qquad h(2)=h(1).
$$
解得 $h(1)=h(2)=1/4$。对于均值，$m(0)=m(3)=0$，且
$$
m(1)=1+\frac13m(2),\qquad m(2)=1+m(1).
$$
代入得 $m(1)=2$、$m(2)=3$。从 $2$ 出发，均值正好等于命题 2.3 的上界 $M/\varepsilon=3$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 对每个 $i\notin A$，在所有从 $i$ 通往 $A$ 的正概率路径中选一条最短的，记长度为 $\ell$。它在末点之前不能经过 $A$，否则可在首次进入 $A$ 时截断。它也不能重复经过某个非吸收状态：若路径两次经过同一状态，就可以去掉两次经过之间的那段，从第一次出现处接到第二次出现后的下一状态。这一步的转移概率仍为正，所得路径更短。

所以末点之前的 $\ell$ 个状态都是不同的非吸收状态，因而 $\ell\le N$。由 2.1 节的路径概率公式，这条路径的概率至少为 $\delta^\ell$。由于 $0<\delta\le 1$，
$$
\mathbb P_i(T\le N)\ge\delta^\ell\ge\delta^N.
$$
从 $A$ 内出发时，左端为 $1$，也满足下界。这就是命题 2.3 所需的同一对 $M,\varepsilon$。

为说明步数不能普遍缩短，取状态集 $\{0,1,\ldots,N\}$，令 $0$ 吸收，每个 $i\ge 1$ 都确定地走向 $i-1$。从 $N$ 出发恰好第 $N$ 步才吸收，因此对每个少于 $N$ 的步数，吸收概率都是零。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 对 $n\ge 1$，一条恰在第 $n$ 步首次到达 $2$ 的路径，前 $n$ 次转移都不是从 $2$ 出发。由 2.1 节的路径概率公式，只改 $2$ 的转移行不会改变这类路径的概率。对这些路径求和，便知首次到达时间在每个正整数处的概率不变。时间为零的概率只由起点决定，而时间为无穷大的概率是剩余的概率，故整个分布不变。

改造后的有限齐次链以 $\{2\}$ 为吸收集合，且从 $0,1$ 都能沿正概率路径到达 $2$。命题 2.4 给出
$$
m(2)=0,\qquad m(0)=1+m(1),\qquad
m(1)=1+\frac12m(0).
$$
解得 $m(0)=4$、$m(1)=3$、$m(2)=0$。这些也是原链的首次到达时间期望。

在原链中，从 $2$ 出发，第一次在正时间回到 $2$ 必须先走一步到 $1$。由 2.1 节的固定时刻条件路径性质，从那时起的剩余等待与从 $1$ 首次到达 $2$ 同分布，所以平均返回步数为 $1+m(1)=4$，不是 $m(2)=0$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 对正整数 $L$，逐项相加相邻整数的平方差，有
$$
\min(T,L)^2=\sum_{n=0}^{L-1}(2n+1)\mathbf 1_{\{T>n\}}.
$$
取期望并令 $L$ 递增到无穷。取命题 2.3 的 $M,\varepsilon$，记 $\rho=1-\varepsilon$。当 $kM\le n<(k+1)M$ 时，$\mathbb P_i(T>n)\le\rho^k$ 且 $2n+1\le 2(k+1)M$，所以
$$
v(i)=\sum_{n=0}^{\infty}(2n+1)\mathbb P_i(T>n)
\le 2M^2\sum_{k=0}^{\infty}(k+1)\rho^k
=\frac{2M^2}{\varepsilon^2}<\infty.
$$
最后一个级数等于两个几何级数的乘积，因为乘积中 $\rho^k$ 共有 $k+1$ 项。

从 $a\in A$ 出发有 $v(a)=0$。从 $i\notin A$ 出发，若第一步落在 $j$，总等待是 $1+T'$，其中剩余步数 $T'$ 按命题 2.4 证明中的第一步分解，与从 $j$ 出发的 $T$ 同分布。展开平方，得到
$$
v(i)=1+2\sum_{j\in S}P(i,j)m(j)+\sum_{j\in S}P(i,j)v(j)
\qquad(i\notin A).
$$
这里的 $m$ 已由式 $(2.2)$ 确定。两个实值解的差在 $A$ 上为零，在其他状态满足 $d(i)=(Pd)(i)$。这正是命题 2.5 证明中处理的差：吸收性使 $d=Pd$ 在全体状态成立，进而 $|d(i)|\le \max_j|d(j)|\,\mathbb P_i(T>n)$。令 $n$ 趋于无穷可知 $d=0$。

在例题 2.7 中，$m(1)=1/(1-r)$，且两端的 $m,v$ 都为零。因此
$$
v(1)=1+\frac{2r}{1-r}+r v(1),
\qquad
v(1)=\frac{1+r}{(1-r)^2}.
$$
减去均值的平方，得到从 $1$ 出发的方差为 $r/(1-r)^2$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 从 $i\ge 1$ 出发，前 $n$ 步不吸收的唯一走法，是每一步都把状态加一。和 2.1 节中一样，按齐次马尔可夫性逐步相乘，得到
$$
\mathbb P_i(T>n)
=\prod_{t=0}^{n-1}\frac{i+t}{i+t+1}
=\frac{i}{i+n}\qquad(n\ge 0).
$$
$n=0$ 时空乘积为 $1$。从 $0$ 出发则 $T=0$，故上式之外的情形为 $\mathbb P_0(T>n)=0$。

对每个固定的 $i\ge 1$，尾概率随 $n$ 趋于零，因此 $T$ 以概率一有限。但命题 2.3 证明中的尾和恒等式只用到了 $T$ 是非负整数型等待时间，不要求有限状态集，所以
$$
\mathbb E_iT=\sum_{n=0}^{\infty}\frac{i}{i+n}=+\infty
\qquad(i\ge 1),
$$
因为这个和是一个正倍数的调和级数尾部。从 $0$ 出发的期望是零。对任意固定的正整数 $M$，
$$
\mathbb P_i(T\le M)=\frac{M}{i+M}\longrightarrow 0
\qquad(i\to\infty).
$$
故不存在正的统一下界 $\varepsilon$。

实际的吸收概率为常数函数 $u(i)=1$。概率方程是
$$
u(0)=1,\qquad
u(i)=\frac{1}{i+1}u(0)+\frac{i}{i+1}u(i+1)
\qquad(i\ge 1).
$$
它还有别的实值解。例如 $d(i)=i$ 满足 $d(0)=0$，且对 $i\ge 1$，下一步的 $d$ 值的均值为 $\frac{i}{i+1}(i+1)=i=d(i)$。因此 $u+d$ 也是解，尽管它不是概率函数。这不与命题 2.5 矛盾：这里状态集无限，实值函数不再自动有界。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 在两个状态上，若给状态 $1$ 的概率相差 $d$，给状态 $0$ 的概率就相差 $-d$。按定义 3.1，总变差为 $|d|$。矩阵 $Q$ 的两行给状态 $1$ 的概率分别为 $a$ 和 $1-b$，因此定义 3.3 给出
$$
\delta(Q)=|1-a-b|.
$$

设相应的第 $n$ 步概率为 $p_n,q_n$。当 $a+b>0$ 时，将命题 1.11 的两份轨道表达式相减，平稳项抵消，得到 $p_n-q_n=(1-a-b)^n(p-q)$。当 $a+b=0$ 时，$Q=I$，同一等式仍成立。因而 $n$ 步后的距离是
$$
|1-a-b|^n\,|p-q|,
$$
其中 $n=0$ 时幂取 $1$。

当 $0<a+b<2$ 时，上式的收缩因子小于 $1$，定理 3.9 在 $m=1$ 时适用，所有初始分布都收敛到唯一的平稳分布。其值已由命题 1.11 求出，就是
$$
\left(\frac{b}{a+b},\frac{a}{a+b}\right).
$$
余下的情形是 $a+b=0$ 或 $a+b=2$，此时 $|1-a-b|=1$。从两个不同的确定起点出发，相应分布对所有 $n$ 都相距 $1$，不可能收敛到同一个分布。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 对任意 $x,x',y\in S$，在所有行中取得的列最小值不会超过在指定的两行中取得的最小值，因此
$$
\min_{w\in S}P(w,y)\le\min\{P(x,y),P(x',y)\}.
$$
对列求和，再对行对取最小值，由命题 3.5 得 $c(P)\le1-\delta(P)$，整理即得所求不等式。

矩阵 $M$ 的每一列都有零，所以 $c(M)=0$，也不存在一列在所有行中都为正。任意两条不同行的零都出现在不同列，故恰有两列在这两行中同时为正，每列贡献 $1/3$ 的共同质量。同行与自身的共同质量是 $1$。于是按命题 3.5，
$$
\delta(M)=1-\frac23=\frac13.
$$
这也说明，所有行没有共同的正概率位置，并不妨碍每一对行都有重合，从而产生严格收缩。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 由命题 3.7，$P^m$ 是行随机矩阵。对它的任意两行，单是第 $z$ 列就贡献了至少 $\varepsilon$ 的共同质量，因为
$$
\min\{P^m(x,z),P^m(x',z)\}\ge\varepsilon.
$$
由命题 3.5，$\rho=\delta(P^m)\le1-\varepsilon<1$。所以定理 3.9 适用，给出唯一的平稳分布 $\pi$，并且
$$
\|\mu P^n-\pi\|_{\mathrm{TV}}
\le\rho^{\lfloor n/m\rfloor}
\le(1-\varepsilon)^{\lfloor n/m\rfloor}.
$$
指数为零时两个幂都取 $1$；指数为正时，最后一步来自 $0\le\rho\le1-\varepsilon$。

在给定数值下，取 $N=30$。当 $n\ge30$ 时，$\lfloor n/3\rfloor\ge10$，于是
$$
(3/4)^{\lfloor n/3\rfloor}
\le (3/4)^{10}
=\frac{59049}{1048576}
<\frac{65536}{1048576}
=\frac1{16}.
$$

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 一步转移中，新状态的第一位必等于旧状态的第二位，所以
$$
P((i,j),(u,v))=I(j,u)Q(u,v),
$$
其中 $I(j,u)$ 是两状态单位矩阵的元素。这就是 $n=1$ 的公式，因为 $Q^0=I$。

若公式在 $n$ 时成立，则对中间状态 $(a,b)\in\{0,1\}^2$ 求和，有
$$
\begin{aligned}
P^{n+1}((i,j),(u,v))
&=\sum_{a,b\in\{0,1\}} Q^{n-1}(j,a)Q(a,b)I(b,u)Q(u,v)\\
&=\sum_{a\in\{0,1\}}Q^{n-1}(j,a)Q(a,u)Q(u,v)\\
&=Q^n(j,u)Q(u,v).
\end{aligned}
$$
归纳给出所求公式。

由定义 3.1，从 $(i,j)$、$(i',j')$ 出发的两份 $n$ 步分布相距
$$
\begin{aligned}
&\frac12\sum_{u,v\in\{0,1\}}
\big|Q^{n-1}(j,u)-Q^{n-1}(j',u)\big|Q(u,v)\\
&\qquad=\frac12\sum_{u\in\{0,1\}}
\big|Q^{n-1}(j,u)-Q^{n-1}(j',u)\big|,
\end{aligned}
$$
因为 $Q$ 非负且每行和为 $1$。按定义 3.3 对起点取最大值，得到 $\delta(P^n)=\delta(Q^{n-1})$。例 3.6 中，每走一步，灯的两个分布之间的距离恰好乘 $1/4$；从 $e_0,e_1$ 出发时，初始距离为 $1$。同一起点的距离为零，故这两个不同起点的距离就是行差的最大值。因此
$$
\delta(P^n)=(1/4)^{n-1},\qquad n\ge1.
$$
特别地，$n=1$ 时系数仍为 $1$，没有把单位矩阵对应的零步误算成一次收缩。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 记唯一的平稳分布为 $\pi$，第 $x$ 行的极限为 $\lambda_x$。总变差收敛蕴含各坐标收敛，这是命题 3.2 对单点事件的估计。对
$$
P^{n+1}(x,\cdot)=P^n(x,\cdot)P
$$
逐坐标取极限；因矩阵乘法中的求和只有有限项，得到 $\lambda_x=\lambda_xP$。所以每个 $\lambda_x$ 都是平稳分布，由唯一性可知 $\lambda_x=\pi$。

再由定义 3.1 的三角不等式与定义 3.3，
$$
\delta(P^n)\le 2\max_{x\in S}\|P^n(x,\cdot)-\pi\|_{\mathrm{TV}}.
$$
右边是有限多个趋于零的量的最大值的两倍，因此趋于零。取充分大的整数 $m\ge1$，便有 $\delta(P^m)<1$。

只保留平稳分布唯一的假设时，例 3.11 的翻转矩阵 $F$ 就是反例：它有唯一的平稳分布，但 $\delta(F^m)=1$ 对每个 $m\ge1$ 都成立。只保留每一行都有极限的假设时，可取两状态单位矩阵 $I$。它的各行恒定，因而各自收敛；但两行集中在不同状态，且 $I^m=I$，所以由命题 3.5，$\delta(I^m)=1$ 对每个 $m\ge1$ 都成立。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1。** 把第 $x$ 行乘上 $\pi(x)$，得到相邻两帧的联合概率矩阵
$$
F=\frac{1}{15}\begin{pmatrix}1&2&1\\1&2&2\\2&1&3\end{pmatrix}.
$$
它的列和依次为 $4/15,5/15,6/15$，正是 $\pi P$ 的三个分量，所以 $\pi P=\pi$。由命题 4.1，反向核的第 $x,y$ 项为 $F(y,x)/\pi(x)$，因此
$$
P^{\leftarrow}=\begin{pmatrix}
1/4&1/4&1/2\\
2/5&2/5&1/5\\
1/6&1/3&1/2
\end{pmatrix}.
$$
正放时，指定记录的概率为 $(4/15)(1/4)(1/6)=1/90$。倒放时，由命题 4.1 的路径公式，概率为 $(4/15)(1/2)(1/3)=2/45$，也就是正放中记录 $(1,2,0)$ 的概率。两者不等，因此链不可逆。也可直接用命题 4.3：$F(0,1)=2/15$，而 $F(1,0)=1/15$，细致平衡不成立。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2。** 核 $P$ 对称，所以 $(1/2,1/2)$ 与 $P$ 满足细致平衡。由命题 4.3，此分布平稳，且 $P$ 关于它可逆。

实际初始分布是 $\mu_0=(3/4,1/4)$。按有限齐次链的分布更新法则，
$$
\mu_1=\mu_0P=(5/8,3/8),\qquad
\mu_2=\mu_1P=(9/16,7/16).
$$
用正向相邻两帧的联合概率除以末帧概率，得到
$$
\begin{aligned}
\mathbb P(Y_1=1\mid Y_0=0)
&=\frac{\mu_1(1)P(1,0)}{\mu_2(0)}=\frac16,\\
\mathbb P(Y_2=1\mid Y_1=0)
&=\frac{\mu_0(1)P(1,0)}{\mu_1(0)}=\frac1{10}.
\end{aligned}
$$
同样是从 $0$ 到 $1$，两步的条件概率不同，所以不能用同一个核。

不过它仍有马尔可夫性质。第一步只有当前状态可供条件化。第二步对任意 $i,j,k\in\{0,1\}$，由正向路径的乘积公式，
$$
\mathbb P(Y_2=k\mid Y_0=i,Y_1=j)
=\frac{\mu_0(k)P(k,j)P(j,i)}{\mu_1(j)P(j,i)}
=\frac{\mu_0(k)P(k,j)}{\mu_1(j)}.
$$
各分母为正，且结果只依赖当前状态 $j$，不依赖 $i$。因此倒放是一条非齐次马尔可夫链。这不违背命题 4.1：这里的实际初始分布不是平稳分布。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3。** 因为 $\pi P=\pi$，所以 $\pi P^m=\pi$。从 $\pi$ 起步，倒放长度为 $m$ 步的记录。由命题 4.1，倒放的两端给出
$$
(P^{\leftarrow})^m(x,y)
=\mathbb P(X_0=y\mid X_m=x)
=\frac{\pi(y)P^m(y,x)}{\pi(x)}.
$$
最后一项正是对核 $P^m$ 使用式 (4.1) 得到的反向转移概率。

四状态例中，$C$ 和 $U$ 的各列之和都是 $1$，所以均匀分布对 $P$ 平稳。由于 $P(0,1)=5/8$ 而 $P(1,0)=1/8$，命题 4.3 表明每步记录不可逆。每两步记录时，对相邻记录间那一帧的状态求和，路径乘积中的每一段就变成一个 $P^2$ 因子，因此记录所得的链以 $P^2$ 为核。由 $CU=UC=U^2=U$，
$$
P^2=\frac14 C^2+\frac34 U.
$$
在四点环上，前进两格是交换对面两点，故 $C^2(x,y)=C^2(y,x)$。于是 $P^2$ 对称，且均匀分布仍平稳。再用命题 4.3，得出每两步记录的链可逆。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4。** 由命题 4.1，$P^{\leftarrow}$ 是转移核，所以逐行平均所得的 $R$ 也是转移核。由式 (4.1)，
$$
\pi(x)R(x,y)=\tfrac12\bigl(\pi(x)P(x,y)+\pi(y)P(y,x)\bigr).
$$
右边交换 $x,y$ 后不变，因此 $\pi$ 与 $R$ 满足细致平衡。$\pi$ 处处正，故由命题 4.3，$\pi$ 平稳且 $R$ 关于它可逆。

记只掷一次硬币所得的过程为 $Z$。给定硬币结果，过程从 $\pi$ 起步，且所选的核以 $\pi$ 为平稳分布。这对 $P$ 是题设，对 $P^{\leftarrow}$ 来自命题 4.1。因而任意时刻的相邻两帧 $(x,y)$ 的概率，在两种选择下分别为 $\pi(x)P(x,y)$ 和 $\pi(x)P^{\leftarrow}(x,y)$；各取一半，恰得 $\pi(x)R(x,y)$。

取五点定向环及其均匀平稳分布。命题 4.1 给出反向核每步后退一格。事件 $(Z_0,Z_1)=(4,0)$ 和 $(Z_0,Z_1)=(1,0)$ 各有概率 $1/10$。前一个事件说明硬币选了前进，于是 $Z_2=1$；后一个说明选了后退，于是 $Z_2=4$。尽管当前状态都是 $0$，下一帧是 $1$ 的条件概率分别为 $1$ 和 $0$。因此不能只凭当前状态给出下一步的条件分布，$Z$ 不是马尔可夫链。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5。** 若处处正的平稳分布 $\pi$ 使 $P$ 可逆，由命题 4.3，三对状态分别满足细致平衡。将 $0$ 到 $1$、$1$ 到 $2$、$2$ 到 $0$ 对应的三个等式相乘，两边消去正因子 $\pi(0)\pi(1)\pi(2)$，就得到题设的乘积等式。

反过来，设乘积等式成立。令
$$
w_0=1,\qquad w_1=\frac{P(0,1)}{P(1,0)},\qquad
w_2=\frac{P(0,2)}{P(2,0)},\qquad
\pi(i)=\frac{w_i}{w_0+w_1+w_2}.
$$
非对角元为正，故权重均有定义且为正。这样选取权重已经使 $w_0P(0,1)=w_1P(1,0)$、$w_0P(0,2)=w_2P(2,0)$。剩下的等式 $w_1P(1,2)=w_2P(2,1)$，代入权重并乘上正数 $P(1,0)P(2,0)$，恰好就是题设的乘积等式。归一化不改变这些等式，对角项也总与自身相等，因此 $\pi$ 与 $P$ 满足细致平衡。由命题 4.3，$\pi$ 平稳，且 $P$ 关于 $\pi$ 可逆。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。**

1. 所有状态沿轮转方向互通，且每个状态都能一步返回自身，所以链不可约且非周期。均匀分布是平稳的：每个状态从自身和前一个状态各收到 $1/6$ 的概率质量。因此 $\bar r=1/3$，中心化报酬按状态顺序为 $(2/3,-1/3,-1/3)$。Poisson 方程在状态 $i$ 上是
   $$
   \tfrac12\bigl(h(i)-h(i+1)\bigr)=f(i).
   $$
   因此 $h(0)-h(1)=4/3$，$h(1)-h(2)=-2/3$，$h(2)-h(0)=-2/3$。联立归一化条件 $h(0)+h(1)+h(2)=0$，得到
   $$
   (h(0),h(1),h(2))=(2/3,-2/3,0).
   $$

2. 由命题 5.5，起点为 $2$ 时，偏差为 $h(2)-(P^nh)(2)=-(P^nh)(2)$。一步后，$(Ph)(2)=(h(2)+h(0))/2=1/3$，所以 $n=1$ 时偏差为 $-1/3$。

   为算第四期，令 $(Cg)(i)=g(i+1)$，仍按模 $3$ 计算。则 $P=(I+C)/2$，$C^3=I$；又因 $h$ 的三个值之和为零，$(I+C+C^2)h=0$。所以
   $$
   P^3h=\tfrac18(2I+3C+3C^2)h=-\tfrac18h,
   \qquad
   (P^4h)(2)=-\tfrac18(Ph)(2)=-\tfrac1{24}.
   $$
   因此 $n=4$ 时偏差为 $1/24$，与 $n=1$ 时符号相反。由式 (5.3) 用于中心化函数 $h$，$(P^nh)(2)\to 0$，所以偏差的极限为零。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。**

1. 由 $\pi f=0$ 及 $\pi P=\pi$，
   $$
   \pi e=\pi f-\pi u+\pi Pu=0.
   $$
   又有 $(I-P)(h-u)=e$。由命题 5.4，$h-u$ 与 $\sum_{t\ge 0}P^t e$ 只差一个常数。因此只需估计该级数和的振幅。

   对任意两个分布 $\nu,\eta$，从 $e$ 中减去其最大值与最小值的中点，不改变 $(\nu-\eta)e$，并给出
   $$
   |(\nu-\eta)e|\le \operatorname{osc}(e)\|\nu-\eta\|_{\mathrm{TV}}.
   $$
   若 $t=km+s$，其中 $0\le s<m$，可以对 $\delta_xP^s,\delta_yP^s$ 连用 $k$ 次式 (5.2)。于是对任意 $x,y$，
   $$
   |(P^te)(x)-(P^te)(y)|\le \operatorname{osc}(e)q^{\lfloor t/m\rfloor}.
   $$
   将两点的级数逐项相减，再对这个界求和。由于 $\sum_{t\ge 0}q^{\lfloor t/m\rfloor}=m/(1-q)$，取 $x,y$ 为级数和取到最大值与最小值的状态，便得到所求振幅界。

2. 由命题 5.5，真实偏差是 $\mu h-\mu P^nh$。减去估计后，得到
   $$
   \mu(h-u)-\mu P^n(h-u).
   $$
   $\mu$ 与 $\mu P^n$ 都是概率分布，两项都介于 $h-u$ 的最小值与最大值之间。故绝对误差至多为 $\operatorname{osc}(h-u)$，再用第 1 问即可。这个界不要求先替 $u$ 选定零点。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。**

1. $h(X_j)$ 与 $(Ph)(X_{j-1})$ 都位于 $h$ 的最小值与最大值之间，故 $|\Delta_j|\le B$。若 $i<j$，给定 $X_0,\ldots,X_{j-1}$ 时，$\Delta_i$ 已经确定，而命题 5.5 给出 $\Delta_j$ 的条件均值为零。因此
   $$
   \mathbb E_\mu[\Delta_i\Delta_j]
   =\mathbb E_\mu\!\left[
   \Delta_i\,\mathbb E_\mu[\Delta_j\mid X_0,\ldots,X_{j-1}]
   \right]=0.
   $$

2. 令 $M_n=\sum_{j=1}^n\Delta_j$。展开平方后，交叉项的期望由第 1 问全部消去，故 $\mathbb E_\mu[M_n^2]=\sum_{j=1}^n\mathbb E_\mu[\Delta_j^2]\le nB^2$。式 (5.4) 的首尾差绝对值至多为 $B$。由 $(a+b)^2\le 2a^2+2b^2$，
   $$
   \mathbb E_\mu\!\left[\left(\frac{S_n}{n}-c\right)^2\right]
   \le \frac{2B^2+2\mathbb E_\mu[M_n^2]}{n^2}
   \le \frac{2B^2}{n}+\frac{2B^2}{n^2}.
   $$

3. 固定 $\varepsilon>0$。由第 2 问，
   $$
   \mathbb P_\mu\left(\left|\frac{S_{k^2}}{k^2}-c\right|>\varepsilon\right)
   \le \frac{2B^2}{\varepsilon^2}\bigl(k^{-2}+k^{-4}\bigr).
   $$
   这里用的是：平方误差在超过阈值的事件上至少为 $\varepsilon^2$。右边对 $k\ge 1$ 可求和。因此，从 $k=K$ 开始至少发生一次这种超阈值事件的概率，至多为这串上界的尾和，随 $K\to\infty$ 趋于零。这说明对固定 $\varepsilon$，超阈值事件几乎必然只发生有限次。对 $\varepsilon=1,1/2,1/3,\ldots$ 同时应用这个结论，得到 $S_{k^2}/k^2\to c$ 几乎必然成立。

   对 $k^2\le n<(k+1)^2$，令 $L=\max_{x\in E}|r(x)-c|$。第 $k^2$ 期之后最多增加 $2k+1$ 笔中心化报酬，每笔的绝对值不超过 $L$。于是
   $$
   \left|\frac{S_n}{n}-c\right|
   \le \left|\frac{S_{k^2}}{k^2}-c\right|+\frac{(2k+1)L}{k^2}.
   $$
   两项都几乎必然趋于零。对命题 5.8 中的有限不可约链，取 $c=\pi r$，该命题保证 $h-Ph=r-c\mathbf 1$ 有解。因此无论链是否有周期，也无论从哪个分布起步，实际平均报酬都几乎必然趋于 $\pi r$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。**

1. 每个状态从另一组的两个状态各收到 $1/8$ 的概率质量，所以均匀分布 $\pi$ 是平稳的。设 $g$ 在 $A$ 上取 $f$ 的 $A$ 组平均值，在 $B$ 上取 $f$ 的 $B$ 组平均值。由于 $\pi f=0$，两组的平均值互为相反数，所以 $Pg=-g$。令 $u=f-g$，则 $u$ 在每组内的平均值都为零，故 $Pu=0$。因此
   $$
   P^tf=(-1)^t g,\qquad t\ge 1.
   $$
   若任一组的平均值非零，级数的项不趋于零；若两组平均值都为零，则 $Pf=0$，级数只剩第零项 $f$。这给出了充要条件与收敛时的和。

2. 由 $Pu=0$、$Pg=-g$，可得
   $$
   h=u+\tfrac12 g=f-\tfrac12 g,\qquad (I-P)h=u+g=f.
   $$
   $u$ 与 $g$ 的 $\pi$ 均值都为零，所以 $\pi h=0$。这条链不可约：可以一步到另一组的任意状态，也可以两步到本组的任意状态。因此由命题 5.8，这就是唯一的归一化解。对于 $n\ge 1$，有 $P^nh=(-1)^ng/2$。以 $f$ 作为报酬，在命题 5.5 中取 $c=0$，得到
   $$
   \mathbb E_x\!\left[\sum_{t=0}^{n-1}f(X_t)\right]
   =\begin{cases}
   f(x), & n\text{ 为奇数},\\
   f(x)-g(x), & n\text{ 为正偶数}.
   \end{cases}
   $$
   所以两组平均值都为零时，两个结果相同；否则在任一确定起点，两种账期的结果不同。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。**

1. 因为 $a,b$ 都是吸收状态，在这两点上 $h-Ph$ 恒为零。方程因此要求 $u=c$ 且 $v=c$，所以 $u=v$ 是必要条件。若 $u=v$，取 $c=u=v$，则只剩状态 $s$ 处的一条方程：
   $$
   \tfrac12 h(s)-\tfrac14 h(a)-\tfrac14 h(b)=3-c.
   $$
   任取 $h(a),h(b)\in\mathbb R$，再令
   $$
   h(s)=2(3-c)+\tfrac12\bigl(h(a)+h(b)\bigr)
   $$
   即可。故 $u=v$ 也是充分条件，上式给出了全部解。

2. $\delta_a,\delta_b$ 各自一步后保持不变，所以它们的平均 $\pi$ 也是平稳分布，且 $\pi r=1$。从 $s$ 出发，第 $t$ 期仍在 $s$ 的概率为 $2^{-t}$，因为离开后不会回来。其余概率平均分到 $a,b$，因为每次从 $s$ 跳往两者的概率相同。因此
   $$
   \mathbb E_s[r(X_t)]=3\cdot 2^{-t}+1\cdot(1-2^{-t})
   =1+2\cdot 2^{-t}.
   $$
   对 $t=0,\ldots,n-1$ 求和，得到
   $$
   \mathbb E_s S_n-n\pi r=4(1-2^{-n}).
   $$
   有界性只针对从 $s$ 起步的**期望**。若改从 $a$ 起步，与同一基准 $n\pi r=n$ 的差为 $-n$；从 $b$ 起步则为 $n$。第 1 问需要一个在所有状态都成立的方程。这条链可约，相对于所选的一个平稳分布中心化，并不能使两个吸收状态接受同一个基准。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。**

1. 从 $2$ 出发，最快也要走完 $2\to0\to1\to2$ 才能回到 $2$，故 $L$ 至少为 $3$。在三步内，从 $2$ 回返只能走这条路径，概率恰为 $p^2$。从 $0$ 出发可以沿 $0\to1\to2$ 在两步内命中，概率为 $p^2$；从 $1$ 出发一步命中的概率为 $p$，不小于 $p^2$。因此最小块长为 $3$，此时最大的共同下界为 $p^2$。按命题 6.2 的分块递推，对每个 $x\in\{0,1,2\}$ 和整数 $k\ge0$，
   $$
   \mathbb P_x(\tau_2^+>3k)\le(1-p^2)^k,\qquad
   \mathbb E_x\tau_2^+\le\frac{3}{p^2}.
   $$
   改为 $\tau_2$ 后，从 $2$ 出发在时刻 $0$ 就命中，而从 $0$ 出发仍至少要两步。两步对所有起点已经足够给出正命中概率，所以最小块长为 $2$。

2. 从 $0$ 出发，一圈内恰数一次 $0$。第一步前进才会数到 $1$，且只数一次，概率为 $p$；连续前进两步才会数到 $2$，也只数一次，概率为 $p^2$。所以 $m_0=1+p+p^2$。这条链沿 $0\to1\to2\to0$ 的每一步都有正概率，故不可约。由定理 6.4，
   $$
   \pi(2)=\frac{p^2}{1+p+p^2},\qquad
   \mathbb E_2\tau_2^+=\frac{1+p+p^2}{p^2}<\frac{3}{p^2}.
   $$
   严格不等式来自 $0<p<1$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。**

1. 对固定 $n$，事件 $\{n<T,\ X_n=x\}$ 属于 $\mathcal F_n$。按第一章的齐次马尔可夫性质，在这份记录下，下一步到 $y$ 的概率为 $P(x,y)$。对 $n$ 求和，非负项允许与期望交换，得到
   $$
   \mathbb E_a J(x,y)
   =P(x,y)\sum_{n\ge0}\mathbb P_a(n<T,\ X_n=x)
   =P(x,y)\mathbb E_a N_a(x).
   $$
   由定理 6.4，最后一项等于 $m_a\pi(x)P(x,y)$。

2. 一圈恰有一步进入 $a$，就是最后一步；若 $T=1$，这一步是 $a\to a$，也照样计入。因此 $J(x,a)=\mathbf 1_{\{X_{T-1}=x\}}$。由第 1 问和定理 6.4，
   $$
   \mathbb P_a(X_{T-1}=x)=\frac{\pi(x)P(x,a)}{\pi(a)}.
   $$
   另一方面，$\mathbb P_a(X_1=x)=P(a,x)$。因为每个 $\pi(a)>0$，两种分布对每个 $a$ 都相等，等价于对每对 $a,x$ 都有 $\pi(x)P(x,a)=\pi(a)P(a,x)$。这正是第四章《把马尔可夫链倒着播，什么时候看不出区别》中的细致平衡等式。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。**

1. 不可约性保证存在从 $a$ 到 $b$ 的正概率路径。取其中最短的一条，它在中途不可能回到 $a$，否则可以删掉回到 $a$ 为止的那一截。沿这条路径到达 $b$ 时尚未回到 $a$，故 $q_{ab}>0$。

   由命题 6.8，各周期是否访问过 $b$ 相互独立，每段访问过的概率都是 $q_{ab}$。因此 $\mathbb P_a(K>0)=1$，且对整数 $k\ge1$，
   $$
   \mathbb P_a(K>k)=(1-q_{ab})^k.
   $$
   特别地，$K$ 几乎必然有限；若 $q_{ab}=1$，则 $K=1$。

   记第 $i$ 段长度为 $L_i=S_i-S_{i-1}$。事件 $\{K\ge i\}$ 只检查前 $i-1$ 段，因此由命题 6.8 它与 $L_i$ 独立。不需要 $K$ 本身与 $L_i$ 独立。逐段加总并对非负项取期望，
   $$
   \mathbb E_a S_K
   =\mathbb E_a\!\left[\sum_{i\ge1}L_i\mathbf 1_{\{K\ge i\}}\right]
   =m_a\sum_{i\ge1}\mathbb P_a(K\ge i)
   =\frac{m_a}{q_{ab}}.
   $$

2. 第一次到 $b$ 落在第 $K$ 段内，而段内在终点之前不会再见到 $a$。所以 $S_K$ 是 $\tau_b$ 之后第一次到达 $a$ 的时刻。命题 6.2 保证 $\tau_b$ 几乎必然有限。在每个事件 $\{\tau_b=n\}\in\mathcal F_n$ 上，$X_n=b$；按固定时刻 $n$ 的齐次马尔可夫性质，剩余等待 $S_K-n$ 的条件分布是从 $b$ 出发的 $\tau_a$ 的分布。对 $n$ 求和，得到 $\mathbb E_a(S_K-\tau_b)=\mathbb E_b\tau_a$。由第 1 问和定理 6.4，
   $$
   \mathbb E_a\tau_b+\mathbb E_b\tau_a
   =\mathbb E_a S_K
   =\frac{1}{\pi(a)q_{ab}}.
   $$
   对调 $a,b$ 后，左边不变，右边换成 $1/(\pi(b)q_{ba})$。两边分母都为正，故 $\pi(a)q_{ab}=\pi(b)q_{ba}$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。**

固定整数 $j\ge0$，记 $g_j(x)=\mathbb P_x(\tau_a=j)$。对每个固定的时刻 $t$，令 $D_t=\inf\{s\ge0:X_{t+s}=a\}$，它允许取零。按第一章的齐次马尔可夫性质，给定 $\mathcal F_t$ 后，事件 $\{D_t=j\}$ 的条件概率为 $g_j(X_t)$。而 $\{t<T\}$ 由 $\mathcal F_t$ 判定，所以可以先在每个固定的 $t$ 上条件化，再对 $t$ 求和。

用定理 6.4 将 $\pi(x)$ 换成 $\mathbb E_a N_a(x)/m_a$，得到
$$
\begin{aligned}
m_a\mathbb P_\pi(\tau_a=j)
&=\sum_{x\in S}\mathbb E_a N_a(x)\,g_j(x)\\
&=\mathbb E_a\!\left[\sum_{t=0}^{T-1}g_j(X_t)\right]\\
&=\mathbb E_a\!\left[\sum_{t=0}^{T-1}\mathbf 1_{\{D_t=j\}}\right].
\end{aligned}
$$
最后一步使用了上述条件化；各项非负，交换求和与期望是合法的。

现在逐条路径计数。时刻 $0$ 已经在 $a$，所以 $D_0=0$。对 $1\le t<T$，下一次见到 $a$ 恰在时刻 $T$，所以 $D_t=T-t$。因此 $0,1,\ldots,T-1$ 这些距离各出现一次，包括 $T=1$ 时只出现 $0$ 的情形。最后一行的计数恰为 $\mathbf 1_{\{T>j\}}$，这就证明了所求分布。

再乘以 $j$ 并对 $j\ge0$ 求和，用非负项交换期望与求和，得到
$$
\mathbb E_\pi\tau_a
=\frac{\mathbb E_a\!\left[\sum_{j=0}^{T-1}j\right]}{m_a}
=\frac{\mathbb E_a[T(T-1)]}{2m_a}
=\frac{\mathbb E_a[T^2]-m_a}{2m_a}.
$$
命题 6.2 给出的几何尾界保证 $\sum_{j\ge0}j\,\mathbb P_a(T>j)<\infty$：按每 $L$ 项分块，这个和至多为 $L^2\sum_{k\ge0}(k+1)(1-\varepsilon)^k$。因此上式中的二阶矩有限。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 因 $\pi J=\pi$，有 $\pi P=\pi$。而
$$
\pi(x)P(x,y)=(1-a)\pi(x)\mathbf1_{\{x=y\}}+a\pi(x)\pi(y)
$$
对称，故细致平衡成立。$a>0$ 且 $\pi$ 处处正，链不可约。算子 $Jf=(\pi f)\mathbf1$，在常函数空间上为恒等，在中心化子空间上为零。因此 $P$ 在两个子空间上的特征值分别是 $1$ 与 $1-a$，且后一值非负，所以 $\gamma=\gamma_{\mathrm{abs}}=a$。对任意出发点 $x$，有
$$
\delta_xP^n-\pi=(1-a)^n(\delta_x-\pi).
$$
这由 $\delta_xJ=\pi$ 得递推后直接归纳。取总变差并最大化，得到 $d(n)=(1-a)^n(1-\pi_{\min})$（$n=0$ 时第一因子为 $1$）。若 $a=1$，一步以后已精确平稳。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 因每步必跨部，从 $\pi$ 开始时，一步后在 $A$ 的概率就是初始在 $B$ 的概率 $\pi(B)$；由平稳性，这又等于 $\pi(A)$，故各为 $1/2$。令 $f=\mathbf1_A-\mathbf1_B$，则 $Pf=-f$ 且 $\pi f=0$，所以 $-1$ 是非常数特征值。普通间隙由不可约性和命题 7.1 为正，但 $\rho=1$，由定理 7.4 不混合。

令 $\widetilde P=(I+P)/2$。同一个特征基上的特征值变为 $(1+\lambda_j)/2$，全落在 $[0,1]$。所以 $\widetilde P$ 的普通间隙为 $1-(1+\lambda_2)/2=\gamma/2$，绝对间隙也等于 $\gamma/2$。加入停留不仅改变时间尺度，还去掉了特征值 $-1$ 引起的逐步换号。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 在中心化特征基 $(v_j)_{j\ge2}$ 上写 $f=\sum_{j\ge2}a_jv_j$。因为 $1-\lambda_j\ge1-\lambda_2=\gamma>0$，中心化解必为
$$
h=\sum_{j\ge2}\frac{a_j}{1-\lambda_j}v_j .
$$
该表达式也直接验证方程和中心化，因此唯一。由正交性，
$$
\|h\|_{2,\pi}^2=\sum_{j\ge2}\frac{a_j^2}{(1-\lambda_j)^2}
\le \gamma^{-2}\|f\|_{2,\pi}^2 .
$$
对 $f=v_2$ 取到等号。周期性可能使 $P^n f$ 来回换号，例如 $\lambda_j=-1$，这时不能用 $\sum_{n\ge0}P^n f$ 的普通收敛来保证存在性；但该特征值在 $I-P$ 上变为 $2$，仍可除。因此有限维的中心化求逆不要求链混合。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** $\pi=(1/3,1/3,1/3)$ 由对称性平稳。直接相乘，$v=(1,0,-1)$ 与 $w=(1,-2,1)$ 分别对应特征值 $3/4$ 与 $1/4$，加上常函数的特征值 $1$，给出全部谱。矩阵对称，故同一向量转置作分布行向量的差时也按相应倍率演化。

从左端出发，初始分布与 $\pi$ 的差为 $\tfrac12v+\tfrac16w$（此处将两个向量作行向量）。记 $r=(3/4)^n$、$s=(1/4)^n$，则第 $n$ 步误差向量为
$$
(r/2+s/6,\ -s/3,\ -r/2+s/6).
$$
因 $0<s\le r$，只有第一项为正，总变差为 $r/2+s/6$。从右端出发由反射对称得到同一结果。从中站出发，初始差为 $-w/3$，总变差为 $2s/3$。相减得到端站的距离大出 $(r-s)/2\ge0$，所以 $d(n)=\frac12(3/4)^n+\frac16(1/4)^n$；$n=0$ 时两种出发距离相同，之后端站较远。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 由定义，$\chi^2(\mu\mid\pi)=\|h_\mu\|_{2,\pi}^2$，且 $h_{\mu P^n}=P^n h_\mu$。在中心化子空间上，命题 7.1 的特征展开表明 $\|P^n h_\mu\|_{2,\pi}\le\rho^n\|h_\mu\|_{2,\pi}$，给出所求上界。

选非零中心化特征函数 $v$，特征值 $\lambda$ 的绝对值等于 $\rho$。取足够小的实数 $c\ne0$，使 $1+cv(x)>0$ 对每个状态成立，定义 $\mu(x)=\pi(x)(1+cv(x))$。由于 $\pi v=0$，它确实是概率分布且不同于 $\pi$，而 $h_\mu=cv$。故分子分母之比恰为 $\lambda^{2n}=\rho^{2n}$（$n=0$ 时等于 $1$）。若 $\rho=0,n\ge1$，所有这些比较都为零，结论一样成立。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 在两状态上解 $\pi(0)a=\pi(1)b$ 与总质量为一，得 $\pi=(b/(a+b),a/(a+b))$，且细致平衡成立。特征值为 $1,1-a-b$，所以普通谱间隙 $\gamma=a+b$。若 $a\ge b$，状态 $0$ 的质量不超过一半，故 $\Phi=a$；若 $a\le b$，状态 $1$ 的质量不超过一半，故 $\Phi=b$。相等时两单点都可取，得到同一个流量比。因此 $\Phi=\max(a,b)$，而 $a=b$ 时确有 $\gamma=a+b=2\Phi$。这里计算的是普通间隙，允许 $a+b>1$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 此链对称，$\pi$ 均匀。环上任意非空真子集至少有两条边跨越边界：沿环走一周，既要离开又要返回。每条无向边的单向平稳流量为 $1/(4N)$。取连续的 $\lfloor N/2\rfloor$ 个点便恰有两条边跨越，故
$$
\Phi=\frac1{2\lfloor N/2\rfloor}.
$$
将状态编号为模 $N$ 的整数，$f_k(j)=e^{2\pi i kj/N}$（$0\le k<N$）由几何和公式正交，形成复值状态函数空间的一组基。直接代入 $P$，得特征值
$$
\lambda_k=\tfrac12+\tfrac14e^{2\pi i k/N}+\tfrac14e^{-2\pi i k/N}
=\tfrac12+\tfrac12\cos(2\pi k/N).
$$
若只用实函数，可取这些模式的实部、虚部，所得实矩阵的特征值不变。除 $k=0$ 外，最大值出现在 $k=1,N-1$。故 $\gamma=\sin^2(\pi/N)$。Cheeger 下界为 $1/(8\lfloor N/2\rfloor^2)$，与精确间隙有同样的 $N^{-2}$ 量级，因为在 $[0,\pi/2]$ 上 $2u/\pi\le\sin u\le u$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 自环在式（7.1）中没有贡献，逐条边的假设给出 $\mathcal E_P(f,f)\ge c\mathcal E_K(f,f)$。两链使用相同的方差分母，故取式（7.2）的最小值得 $\gamma(P)\ge c\gamma(K)$。对任意非空 $A$ 且 $\pi(A)\le1/2$，跨界边都是非自环边，故 $Q_P(A,A^c)\ge cQ_K(A,A^c)$。除以相同的 $\pi(A)$ 再取最小，得到 $\Phi(P)\ge c\Phi(K)$。

当 $P=(1-a)I+aK$，每条非自环边的权重都恰被乘以 $a$。因此每个 Dirichlet 商与每个区域导通率都恰乘 $a$，得到 $\gamma(P)/\gamma(K)=\Phi(P)/\Phi(K)=a$，两分母在不可约情形为正。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 该链对称，平稳分布均匀。任一允许的 $A$ 至多有两站，且至少一条跨界边的转移概率不小于 $\varepsilon$，故 $Q(A,A^c)/\pi(A)\ge\varepsilon/2$。取 $A=\{1,2\}$，恰跨越中央一条边，故 $\Phi=\varepsilon/2$。

记 $L=I-P$。反射将 $1,2,3,4$ 倒置。偶子空间的向量形如 $(u,v,v,u)$，此时中央边没有值差，$L$ 在 $(u,v)$ 上作用为 $(\tfrac14(u-v),\tfrac14(v-u))$，其特征值是 $0,1/2$。奇子空间的向量形如 $(u,v,-v,-u)$，其作用矩阵为
$$
\begin{pmatrix}1/4&-1/4\\-1/4&1/4+2\varepsilon\end{pmatrix}.
$$
两个特征值为 $1/4+\varepsilon\pm\sqrt{1/16+\varepsilon^2}$。较小值为正，因为 $(1/4+\varepsilon)^2>1/16+\varepsilon^2$；它至多为 $\varepsilon\le1/4$，故比偶子空间的 $1/2$ 小，也比奇子空间的另一值小。因此
$$
\gamma=\tfrac14+\varepsilon-\sqrt{1/16+\varepsilon^2}.
$$
下界用 $\sqrt{1/16+\varepsilon^2}\le1/4+2\varepsilon^2$，这可由对两个非负量直接平方得到。于是 $\gamma\ge\varepsilon-2\varepsilon^2\ge\varepsilon/2$，上界已由根号不小于 $1/4$ 得出。此例中实际间隙与 $\Phi$ 同阶，Cheeger 的平方下界不一定给出正确的量级。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 记 $\nu=\pi(\cdot\mid A)$。在证明式（8.2）时，真正控制的是跨界事件首次发生的概率，而不仅仅是第 $n$ 步落在 $A^c$。在平稳链上，事件 “$X_0\in A$ 且前 $n$ 步内退出” 包含于 $n$ 个一步跨界事件的并。因此其概率至多为 $nQ(A,A^c)$；对 $X_0\in A$ 条件化后得到
$$
\Pr_\nu(N\le n)\le n\Phi(A),\qquad
\Pr_\nu(N>n)\ge (1-n\Phi(A))_+ .
$$
由正整数值等待时间的尾和公式（逐点 $N=\sum_{n\ge0}\mathbf1_{\{N>n\}}$，再用单调收敛），
$$
\mathbb E_\nu N\ge\sum_{n\ge0}(1-n\Phi(A))_+
\ge\int_0^\infty(1-t\Phi(A))_+\,dt
=\frac1{2\Phi(A)} .
$$
积分比较使用被积函数单调不增。若只知道第 $n$ 步在 $A^c$ 的概率，会漏掉退出后又回到 $A$ 的路径，不能直接推出这个首退时间估计。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 对角元告诉我们，状态 $0$ 的等待时间是参数为 $3$ 的指数变量，离开后以 $2/3$ 跳到 $1$、以 $1/3$ 跳到 $2$。状态 $1$ 的等待时间是参数为 $1$ 的指数变量，离开后必到 $0$。状态 $2$ 的离开速率为零，因此吸收。因为从 $0$ 出发的等待时间和目的地独立，第一次跳变在 $t$ 内且目的地为 $1$ 的概率为
$$
\frac23(1-e^{-3t}),\qquad t\ge0.
$$
按定理 9.3 的期望导数公式，在各起点下的初始导数排成列就是
$$
Qf=\begin{pmatrix}2\cdot4+1\cdot9\\1\cdot0-1\cdot4\\0\end{pmatrix}
=\begin{pmatrix}17\\-4\\0\end{pmatrix}.
$$
在状态 $0$，两条可能的跳变都向更大的函数值移动；在状态 $1$，第一次跳变会让函数值减少；在状态 $2$，函数值保持不变，这也核对了符号。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 将 $p(0)=0$ 和 $p(0)=1$ 分别代入例 9.5 的公式，取另一列为 $1-p(t)$，得到
$$
P(t)=
\begin{pmatrix}
(1+2e^{-3t})/3 &2(1-e^{-3t})/3\\
(1-e^{-3t})/3 &(2+e^{-3t})/3
\end{pmatrix}.
$$
平稳律为 $(1/3,2/3)$。从 $0$ 出发，想要第二列超过 $1/2$，等价于 $e^{-3t}<1/4$，故 $t>(\log4)/3$。$\alpha t=2t$ 只是 $t\downarrow0$ 时转移概率的一阶项；当 $t>1/2$ 它甚至大于 $1$，而真转移概率始终不超过 $2/3$。有限时间内的结果还计入跳到 $1$ 后再次离开的可能性。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 取行向量 $(p_0(t),p_1(t),p_2(t))=\delta_0P(t)$。由 $p'=pQ$，
$$
p_0'=-p_0,\qquad p_1'=p_0-p_1,\qquad p_2'=p_1.
$$
初始向量是 $(1,0,0)$，第一式给 $p_0=e^{-t}$；第二式乘 $e^t$ 得 $(e^t p_1)'=1$，所以 $p_1=te^{-t}$。由概率总和为一，$p_2=1-e^{-t}(1+t)$，且其导数也确为 $p_1$。由路径构造，从 $0$ 到 $2$ 必须依次等完两个独立的参数为 $1$ 的指数时间。它们的期望各为 $1$，因而到达时刻的期望是 $2$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 由平稳方程，三条边的平稳流量满足 $\pi_0=2\pi_1=3\pi_2$。归一后得到 $\pi=(6,3,2)/11$。只在跳变时看状态，则每一步必按 $0,1,2$ 轮转，三态的平稳律是均匀的，它描述的是跳变次数比例而不是时间比例。

连续时间以 $\pi$ 起步时，给定当前状态分别要等参数为 $1,2,3$ 的指数时间，其条件均值分别是 $1,1/2,1/3$。取全期望得
$$
\frac6{11}+\frac3{11}\frac12+\frac2{11}\frac13=\frac{49}{66}.
$$
若改为在实际跳变后按跳变状态的均匀平稳律开始，所求的平均则为 $(1+1/2+1/3)/3=11/18$，两种抽看时刻不相同。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 依命题 9.2 的同一均匀变量耦合，前 $k$ 段真实等待时间逐一不小于独立参数为 $\Lambda$ 的指数变量 $E_1,\ldots,E_k$。路径上若进入吸收状态而凑不足 $k$ 段，就没有“至少 $k$ 次”的事件。因此待估概率至多为 $\Pr(\sum_{\ell=1}^k E_\ell\le t)$。在区域 $s_\ell\ge0,\sum_\ell s_\ell\le t$ 内，这些指数变量的联合密度为 $\Lambda^k e^{-\Lambda\sum_\ell s_\ell}\le\Lambda^k$。

记该区域的体积为 $V_k(t)$。$V_1(t)=t$；对最后一个坐标 $s\in[0,t]$ 积分，有
$$
V_k(t)=\int_0^t V_{k-1}(t-s)\,ds
=\frac1{(k-1)!}\int_0^t(t-s)^{k-1}\,ds=\frac{t^k}{k!}.
$$
归纳给出全部 $k$ 的公式，所以所求上界为 $\Lambda^k V_k(t)=(\Lambda t)^k/k!$。在固定 $k$ 和短时间 $t$ 下，它也明确给出了至少 $k$ 次跳变的高阶量级上界。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 由 $R=I+Q/3$，可得
$$
R=\begin{pmatrix}1/3&2/3&0\\0&0&1\\0&0&1\end{pmatrix}.
$$
以 $\delta_0$ 左乘 $R$ 和 $R^2$，分别得到 $(1/3,2/3,0)$ 和 $(1/9,2/9,2/3)$。此时 $\omega t=1$，把第 $0,1,2$ 步分别乘 $e^{-1},e^{-1},e^{-1}/2$ 后相加，截断向量为
$$
e^{-1}(25/18,7/9,1/3).
$$
各分量和为 $5/(2e)$，故遗漏质量 $\delta_2=1-5/(2e)$。首个漏项是 $w_3=e^{-1}/6$，之后各项的比值最多为 $1/4$，尾界为 $2/(9e)$。对截断向量归一化后，总变差误差不超过准确尾质量 $\delta_2$，而 $2/(9e)$ 又是这个上界的一个更易计算的上界。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 此时 $R$ 的对角元为零、两个非对角元为一，每步必定换态。从 $0$ 出发，在 $k$ 步后位于 $0$ 当且仅当 $k$ 为偶数。故
$$
P(t)_{00}=e^{-t}\sum_{j=0}^{\infty}\frac{t^{2j}}{(2j)!}
=e^{-t}\frac{e^t+e^{-t}}2=\frac{1+e^{-2t}}2.
$$
第二列概率为 $1-P(t)_{00}$，所以连续时间的行分布趋于 $(1/2,1/2)$。离散链也有这个平稳律，但从 $0$ 开始，其分布严格在 $\delta_0,\delta_1$ 之间交替，没有分布极限。Poisson 步数把两种奇偶混合，且两种奇偶的概率差是 $e^{-2t}$，故没有这个障碍。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** $R$ 的每一步确定地沿三环走一格。任意起点到任意目标有一个 $k\in\{0,1,2\}$ 步的路径，且这一项在 $R^k$ 中为 $1$。在 $t_0=1$，相应三个权重是 $e^{-1},e^{-1},e^{-1}/2$，故每个 $P(1)_{ij}$ 至少为 $1/(2e)$，$\rho$ 至少为 $3/(2e)$。由命题 9.4 的平稳方程，三条边流量相等，因而平稳律为 $(1,1,1)/3$。它离 $\delta_0$ 的总变差是 $2/3$，所以在非负整数时刻 $k$，
$$
\|\delta_0 P(k)-\pi\|_{\rm TV}
\le\frac23\bigl(1-3/(2e)\bigr)^k.
$$
这里没有精确求 $P(1)$ 每个条目，只用每对状态的一条短路径就获得了收敛上界。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** 非零的边要求 $\pi_0=2\pi_1$ 和 $\pi_0=3\pi_2$；$1,2$ 之间两向速率都是零，不给新约束。归一得到 $\pi=(6,3,2)/11$。由 $\omega=3$，
$$
R=\begin{pmatrix}1/3&1/3&1/3\\2/3&1/3&0\\1&0&0\end{pmatrix}.
$$
在 $0,1$ 和 $0,2$ 两对上，两个方向的 $\pi_iR_{ij}$ 都等于 $2/11$；另一对仍为零，对角项自动满足平衡。若 $D_\pi=\operatorname{diag}(\pi)$，这说明 $D_\pi R=R^\top D_\pi$，从而 $D_\pi R^k=(R^\top)^kD_\pi$。按定理 10.1 用 Poisson 权重求和，得到 $D_\pi P(t)=P(t)^\top D_\pi$，即任意时间的细致平衡。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 记 $P=P(s)$、$B=\widetilde P_m(s)$、$\delta=\delta_m(s)$。它们都是行随机矩阵，且对任一概率行向量 $\gamma$，有 $\|\gamma P-\gamma B\|_{\rm TV}\le\delta$。对任意非负整数 $k$，用两项三角不等式，
$$
\begin{aligned}
\|\mu P^{k+1}-\mu B^{k+1}\|_{\rm TV}
&\le\|(\mu P^k-\mu B^k)P\|_{\rm TV}
   +\|\mu B^kP-\mu B^kB\|_{\rm TV}\\
&\le\|\mu P^k-\mu B^k\|_{\rm TV}+\delta .
\end{aligned}
$$
第一项用了行随机矩阵不放大总变差，第二项用了 $\mu B^k$ 仍是概率向量。由 $k=0$ 的误差零开始归纳，取 $k=\ell$ 即得所求，因为 $P^\ell=P(t)$。逐段归一化保持了概率质量，使每一步都能直接重用同一个误差界；未经归一的向量不是概率分布，应另外计入多段中遗漏的质量。

</div>


## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 取内部排序 $0,1$，则
$$
Q_E=\begin{pmatrix}-a&a\\0&-b\end{pmatrix},\quad Q_{EB}=(0,b)^{\mathsf T},\quad
G_E=\begin{pmatrix}1/a&1/b\\0&1/b\end{pmatrix}.
$$
所以起点零的均值是 $1/a+1/b$。给定 $\alpha>0$，$(\alpha I-Q_E)^{-1}Q_{EB}$ 第一项为 $ab/[(a+\alpha)(b+\alpha)]$。直接从路径看，$\tau_B$ 是独立的参数为 $a,b$ 的两个指数等待时间之和；均值相加，拉普拉斯变换相乘，得到相同的答案。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 修改后 $-Q_E=\begin{pmatrix}6&-4\\-1&4\end{pmatrix}$，故 $G_E=\frac1{20}\begin{pmatrix}4&4\\1&6\end{pmatrix}$。平均时间为 $(8/20,7/20)=(2/5,7/20)$，右出口向量是 $G_E(0,3)^{\mathsf T}=(3/5,9/10)^{\mathsf T}$。乘快状态零的所有出速率不改变从零出发的下一跳目的地比例，所以不改变跳跃链的路径和出口；它缩短每次在零的等待，从零或从一开始的总首达时间都可能随之缩短。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 第一次跳向 $b,c$ 的机会各为一半，时间独立地服从速率二的指数分布。故击中概率是 $1/2$，并以概率 $1/2$ 永不击中，均值为 $+\infty$。折现出口是 $(1/2)\cdot2/(\alpha+2)=1/(\alpha+2)$。若内部排序为 $0,c$，则 $Q_E=\begin{pmatrix}-2&1\\0&0\end{pmatrix}$，其零行使 $-Q_E$ 奇异；加入正折现 $\alpha$ 才能得到可逆矩阵。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 一单位时间恰有一次响铃的概率为 $4e^{-4}$。起点零时，该铃令链直跳 $L$ 的条件概率为 $1/4$；起点一时，直跳 $R$ 的条件概率为 $3/4$，故一格时间的最小到达概率至少为 $e^{-4}$。由确定时刻的马尔可夫性，$\Pr_i(\tau_B>k)\le(1-e^{-4})^k$ 对两起点都成立。将尾积分按单位长度分段，每段用左端点概率上界，得到 $\mathbb E_i\tau_B\le\sum_{k=0}^\infty(1-e^{-4})^k=e^4$。这个界主要是为了控制尾部，它远宽于例题精确均值。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 由定义，$(G_E)_{ij}$ 是起点 $i$ 在边界前累计待在 $j$ 的期望时间。以相应单位成本加权即得
$$
G_E(2,1)^{\mathsf T}
=\frac1{10}\begin{pmatrix}4&2\\1&3\end{pmatrix}(2,1)^{\mathsf T}
=(1,1/2)^{\mathsf T}.
$$
交换时间积分与期望合法，因为成本非负；也可用有界成本乘有限首达均值产生的可积上界。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** $\tau\sim\operatorname{Exp}(2)$，$Qf$ 在零为二、在一为零，故 $M_t^f=\mathbf1_{\{\tau\le t\}}-2(t\wedge\tau)$。平方率也是在零为二、在一为零；利用 (12.4)，
$$
\mathbb E(M_t^f)^2=2\mathbb E(t\wedge\tau)
=2\int_0^t e^{-2s}\,ds=1-e^{-2t}.
$$
在 $\tau$ 停住得到 $M_\tau^f=1-2\tau$，均值零、方差 $4\operatorname{Var}(\tau)=1$，也与平方率累计的期望 $2\mathbb E\tau=1$ 一致。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 平方率分别为 $\Gamma_f(0)=a$、$\Gamma_f(1)=b$。设 $\nu=a+b$，从零出发在零的概率为 $b/\nu+(a/\nu)e^{-\nu s}$，可由一阶前向方程解出。故平方率期望为 $b+(a-b)[b/\nu+(a/\nu)e^{-\nu s}]$；积分得到
$$
\mathbb E(M_t^f)^2=\frac{2ab}{\nu}t+\frac{a(a-b)}{\nu^2}(1-e^{-\nu t}).
$$
当 $a=b$，指数修正项为零，直线斜率是 $a$，回到例题 12.5。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 内部值为 $h(0)=3/5,h(1)=9/10$。因此
$$
\Gamma_h(0)=2(3/10)^2+(3/5)^2=27/50,\qquad
\Gamma_h(1)=(3/10)^2+3(1/10)^2=3/25.
$$
利用 $G_E(27/50,3/25)^{\mathsf T}$，两个平均平方率积分是 $6/25$ 与 $9/100$，恰为 $(3/5)(2/5)$ 和 $(9/10)(1/10)$。也可直接用停止链的 $Qh=0$，此时止住的鞅增量是边界的 Bernoulli 读数减去其条件起点均值，平方期望正好是相应 Bernoulli 方差。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** 对 $f=\mathbf1_{\{b\}}$，$Qf(0)=1$，$Qf(c)=Qf(b)=0$。在时刻 $s$ 还处于零的概率为 $e^{-2s}$，所以定理 12.1 的确定时刻公式给 $\mathbb E_0 f(X_t)=\int_0^t e^{-2s}\,ds=(1-e^{-2t})/2$。因为 $b$ 吸收，该期望就是 $\Pr_0(\tau_B\le t)$；随 $t$ 增长，事件单调增加至「曾击中」，得概率 $1/2$。但 $\tau_B=\infty$ 的概率也是 $1/2$，不能把 $X_{\tau_B}$ 当作总有定义的有限状态值；原公式的无界停止假设并未满足。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 给定 $\mathcal F_s$，在 $t\ge s$ 的指数加权读数的条件期望是 $(e^{-\alpha t}P(t-s)f)(X_s)$。对 $t$ 求导得 $(e^{-\alpha t}P(t-s)(Qf-\alpha f))(X_s)$，正是补偿项的条件被积函数。积分从 $s$ 到 $t$ 验证鞅性质。停在 $t\wedge\tau_B$ 后，内部的补偿积分恒为零，所以 $f(i)=\mathbb E_i[e^{-\alpha(t\wedge\tau_B)}f(X_{t\wedge\tau_B})]$。若已击中，取值为 $e^{-\alpha\tau_B}g(X_{\tau_B})$；若始终未击中，该项由有界性和 $e^{-\alpha t}\to0$ 而趋零。用支配收敛得到所求的折现出口，即使 $\tau_B$ 有无穷远质量也成立。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解答。** $Q$ 的迹为 $-5$、行列式为 $4$，所以特征多项式为 $z^2+5z+4$，根为 $-1,-4$。右方程 $Qh=-h$ 的第一行要求 $h_2=2h_1$；左方程 $\nu Q=-\nu$ 要求两分量相等。令 $\nu\boldsymbol1=1$ 得 $\nu=(1/2,1/2)$；再用 $\nu h=(3/2)h_1=1$ 得 $h=(2/3,4/3)^{\mathsf T}$。杀死率列向量为 $k=(2,0)^{\mathsf T}$，所以 $\nu k=1$，与 $\lambda=1$ 一致。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解答。** 主投影为
$$
J=h\nu=\begin{pmatrix}1/3&1/3\\2/3&2/3\end{pmatrix}.
$$
另一条特征方向的投影是 $I-J$，故 $K_t=e^{-t}J+e^{-4t}(I-J)$。相加各行得到从一、二出发的生存概率分别为 $(2e^{-t}+e^{-4t})/3$ 与 $(4e^{-t}-e^{-4t})/3$。从一出发在生存条件下处于二的概率为
$$
\frac{(e^{-t}-e^{-4t})/3}{(2e^{-t}+e^{-4t})/3}
=\frac{1-e^{-3t}}{2+e^{-3t}},
$$
从零起步并趋于 $1/2$，与 $\nu_2$ 相同。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解答。** 标量矩阵 $\kappa I$ 与 $G$ 交换，故 $K_t=e^{-\kappa t}e^{tG}$。$e^{tG}$ 保守，$K_t\boldsymbol1=e^{-\kappa t}\boldsymbol1$，所以从任何活起点都有相同生存概率。取 $G$ 的不可约平稳分布 $\nu$，则 $\nu Q=-\kappa\nu$，且 $Q\boldsymbol1=-\kappa\boldsymbol1$，故 $\lambda=\kappa,\ h=\boldsymbol1$ 已按 $\nu h=1$ 归一化。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解答。** 起点固定在任一状态时，给定活着仍必在该状态，因此两个点质量都是准平稳。对起始分布 $(a,1-a)$、$0<a<1$，到时刻 $t$ 两个状态的未归一化质量分别为 $ae^{-t},(1-a)e^{-2t}$。归一化后第一项为 $a/[a+(1-a)e^{-t}]\to1$，条件极限是低杀死率的状态一。当 $a=0$，从状态二根本到不了一，极限仍是状态二。缺少不可约性后不再有共用极限。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解答。** 令两个活状态以速率 $1$ 互相跳转，每处均以同一速率 $\kappa>0$ 吸收。由练习 13.3，不论起点分布如何，吸收时刻都精确服从 $\operatorname{Exp}(\kappa)$。但起点 $\delta_1$ 时，给定未吸收的状态律就是无杀死两状态链的第 $t$ 时刻律，在任意 $t>0$ 已对状态二给正质量，因而不是起点的点质量。指数生存与条件比例不变是两个性质，前者不能单独推出后者。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** $h_2/h_1=2$，所以一到二的速率变为 $1\cdot2=2$，二到一变为 $2\cdot(1/2)=1$，也可直接代入 $H^{-1}QH+\lambda I$。因此
$$
\widetilde Q=\begin{pmatrix}-2&2\\1&-1\end{pmatrix}.
$$
流量平衡 $2\pi_1=\pi_2$ 加上总和为一，解得 $(1/3,2/3)$，和 $(\frac12\cdot\frac23,\frac12\cdot\frac43)$ 一致。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** $K_t=e^{-\kappa t}e^{tG}$，$\lambda=\kappa,\ h=\boldsymbol1$，所以 $H=I$，Doob 变换的指数因子恰把衰减消去，留下 $e^{tG}$。$\nu$ 就是 $G$ 的平稳分布，$\pi_j=\nu_jh_j=\nu_j$。因为杀死率不看状态，条件生存没有理由偏好哪一种活状态，跳转速率也不改动。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** 由练习 13.2 的两生存概率与 $\nu=(1/2,1/2)$，固定 $u$ 的极限向量为
$$
e^u\left(\tfrac12\frac{2e^{-u}+e^{-4u}}3,\quad
\tfrac12\frac{4e^{-u}-e^{-4u}}3\right)
=\left(\tfrac13+\tfrac16 e^{-3u},\ \tfrac23-\tfrac16 e^{-3u}\right).
$$
$u=0$ 时是截止处的 $\nu$；再让 $u$ 变长，额外的指数项消失，留下 $(1/3,2/3)$，是 Q 过程的平稳比例。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** 对 $i\ne j$，
$$
(m_i h_i^2)\widetilde q_{ij}
=m_i q_{ij} h_i h_j
=m_j q_{ji}h_j h_i
=(m_j h_j^2)\widetilde q_{ji}.
$$
这是变换后的详细平衡。归一化后给一个概率平稳分布，而 Q 过程不可约、平稳分布唯一，所以它等于 $\pi_j=\nu_jh_j$。这也反推出原来的左向量 $\nu_j$ 与 $m_jh_j$ 成正比。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** 原过程从一出发，等待第一次离开一（包括吸收）的速率是 $3$，因此无条件不离开概率为 $e^{-3s}$。若还要求活到 $T$，窗口不离开后仍在状态一，由 Markov 性，此时条件概率为
$$
e^{-3s}\frac{(K_{T-s}\boldsymbol1)(1)}{(K_T\boldsymbol1)(1)}
\longrightarrow e^{-3s}e^s=e^{-2s}.
$$
这正是变换后状态一的离开率 $2$ 对应的概率。不能因变换后没有杀死就把状态一的离开率草率改成原先向状态二的速率 $1$；生存条件也改变了跨活状态的相对权重。

</div>

## 第十五章　随机选一个目的地，等待竟然与起点无关

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解。** 若 $i\ne j$，每一步独立以概率 $\pi_j$ 命中目标，故 $\tau_j$ 为从 $1$ 开始的几何变量，$h_{ij}=1/\pi_j$；若 $i=j$，则 $h_{jj}=0$。另一方面，$Z=(I-\Pi+\Pi)^{-1}=I$，式（15.1）给出同样结果。加权时每个非初始目标贡献 $\pi_j/\pi_j=1$；目标越难到达也越不容易被抽到，因此总和恒为 $d-1$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解。** 平稳方程 $\pi_0p=\pi_1q$ 给 $(\pi_0,\pi_1)=(3/5,2/5)$。从 $0$ 等到 $1$ 的均值为 $1/p=3$，从 $1$ 等到 $0$ 的均值为 $1/q=2$。两个随机目标均值分别是 $(2/5)3$、$(3/5)2$，皆为 $6/5$。另一特征值是 $1-p-q=1/6$，由谱式得 $1/(1-1/6)=6/5$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解。** 平稳概率在环上均匀。给定起点，按单向顺序到达各目标分别用 $0,1,\ldots,d-1$ 步，因此随机目标均值为 $(d-1)/2$。覆盖整张环则要等到最后一站（离初始点还差一边才绕完）的首次到达，用 $d-1$ 步。前者对指定但随机的目标平均，后者把同时看到全部目标的完成时刻当作最大值。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解。** 固定目标 $j$，到达方程在 $i\ne j$ 写为 $(I-P)h_j=1$，目标处为零。新矩阵满足 $I-[(1-a)I+aP]=a(I-P)$，所以将旧的列解除以 $a$ 正好给新解，由唯一性得到所有到达期望均乘 $1/a$。平稳概率不变，随机目标均值也按该倍率。或者，新非平凡特征值为 $(1-a)+a\lambda_k$，谱式中每一项的分母都乘 $a$，给同样的 Kemeny 常数变化。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解。** $\pi=(1/2,1/2)$，在常数方向 $P=\Pi=I$（指它们在该方向上的作用），在零和方向 $P=-I$、$\Pi=0$。因此对 $n\ge0$，$P^n-\Pi=(-1)^n(I-\Pi)$；项本身不会趋于零，普通级数不收敛，而折现和为 $(I-\Pi)/(1+r)$，极限为 $(I-\Pi)/2$。直接作用在两个方向上，$I-P+\Pi$ 分别为乘 $1,2$，所以 $Z=\Pi+(I-\Pi)/2$，折现极限正是 $Z-\Pi$。

</div>

## 第十六章　走遍一张有限路线图，平均要多少步

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解。** 从任一不同于目标的状态开始，每一步以 $1/d$ 命中，所以 $h^-_E=h^+_E=d$；式（16.1）上下界都是 $dH_{d-1}$。若已访问 $k$ 站，之后每次独立重抽碰到新站的概率为 $(d-k)/d$，等到下一站的均值为 $d/(d-k)$；起点已记入访问集合，所以从 $k=1$ 加到 $d-1$，同样得到 $dH_{d-1}$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解。** 单向环上，最短非零到达距离为 $1$，最大为 $d-1$，皆为确定步数。因此界给 $H_{d-1}\le\mathbb E C_E\le(d-1)H_{d-1}$，而真实覆盖为 $d-1$。上界是真实值的 $H_{d-1}$ 倍，随 $d$ 以对数量级增大。环上真实访问顺序固定，Matthews 界无需得知这个特殊结构，代价是允许了更坏的补访。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解。** 对首次到 $\{0,L\}$，端点的期望为零，内部满足 $u(i)=1+[u(i-1)+u(i+1)]/2$，代入 $u(i)=i(L-i)$ 即对。对首次到右端 $L$，取 $v(i)=L^2-i^2$；它在 $L$ 为零，内部满足同一个二阶差分，在反射端 $0$ 满足 $v(0)=1+v(1)$。首次到达方程唯一，所以从 $0$ 到 $L$ 的期望为 $L^2$；另一方向由对称性相同。覆盖全图恰需碰到两个端点，沿路径中间站都会访问。因此先以期望 $i(L-i)$ 找到任一端点，再以期望 $L^2$ 走到另一端，给 $\mathbb E_i C_E=i(L-i)+L^2$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解。** 从 $x\in S$ 起直接用式（16.1）的左端，并利用 $C_E\ge C_S$。从 $x\notin S$ 起令 $\tau_S$ 为首次进入 $S$ 的时刻；因每步只处在一个站，此时此前未见过任何 $S$ 中的站，刚进入时仅访问了一个 $S$ 中站。强 Markov 性给从该站往后覆盖 $S$ 的条件期望不小于 $BH_{s-1}$，不论首先进入的是哪一站。因此全程期望不小于此值；实际上还可以把 $\mathbb E_x\tau_S$ 加到这个子集覆盖下界上。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解。** 取每块 $L=200$ 步，因从任意当前位置重新覆盖失败的概率不超过 $100/200=1/2$。七块后还未覆盖的概率至多 $2^{-7}<0.01$，所以 $1400$ 步足够。若仅用一次 Markov 不等式，要让 $100/L\le0.01$，可取 $L=10000$ 步。分块方法能够更紧，是因为每次重启全图覆盖的期望上界对任意当前状态均有效。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解。** 三条边都是桥，分别切开任何一条都使 $a,b$ 分离，所以每条边从左到右都流过一单位。依次的电压降是 $1/2,1/3,1/6$，总降为一，故 $R(a,b)=1$。以 $b$ 的势为零向左累加，得到 $\phi(y)=1/6,\ \phi(x)=1/2,\ \phi(a)=1$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解。** 从 $a$ 首步到 $b$ 的概率是 $1/3$，这时立刻成功；首步到 $x$ 的概率是 $2/3$，从 $x$ 下一步即到 $a$ 或 $b$，成功概率为 $3/5$。所以总成功概率是 $1/3+(2/3)(3/5)=11/15$。因 $c_a=3$，由 $c_aR(a,b)(11/15)=1$ 算得 $R(a,b)=5/11$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解。** 取原图中关于这两个端点的单位电流势 $\phi$，把所有新顶点的势设成 $\phi(x)$。这样接入的每条边电位差为零，因此新顶点散度为零，旧顶点的散度也不变，仍满足扩充图的单位源汇方程。由扩充图连通，解只差常数，端点势差便与原图相同。这个结论不等于说新路不会改变随机步行的时间。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解。** 分别取由 $a$ 两条邻边组成的割与由 $b$ 两条邻边组成的割，它们没有公共边，跨割电导都为二；合在一起给 $R(a,b)\ge1/2+1/2=1$。让两支各送 $1/2$ 单位流，共四条边，能量是 $4(1/2)^2=1$，达到下界。单独只用其中任一割，得到的仅是 $R(a,b)\ge1/2$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解。** 固定 $u(a)=1,u(b)=0$，无论是否加直连边，$x$ 处仍取两个邻点的平均，故 $u(x)=1/2$。旧图从 $a$ 流出的电流是 $1/2$，新图加上直连边的一单位，变为 $3/2$，有效电阻分别为 $2$ 与 $2/3$。从 $a$ 出发，旧图只有经 $x$ 的支路，成功概率 $1/2$；新图有 $1/2$ 的概率直接到 $b$，另外 $1/2$ 的概率经 $x$，所以总成功概率是 $1/2+(1/2)(1/2)=3/4$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 解。** 记 $H_i=\mathbb E_i\tau_m$，且 $H_m=0$。在 $0$ 点有 $H_0=1+H_1$，在内点有 $H_i=1+(H_{i-1}+H_{i+1})/2$。于是差分 $D_i=H_i-H_{i-1}$ 满足 $D_1=-1,\ D_{i+1}=D_i-2$，即 $D_i=-(2i-1)$。从 $i=1$ 到 $m$ 累加，得到 $H_0=\sum_{i=1}^m(2i-1)=m^2$。反射对称给回程亦为 $m^2$。每条边电阻一，$R(0,m)=m$，而 $V_w=2m$，通勤公式同样得到 $2m^2$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 解。** 原图顶点权重 $c_a,c_x,c_b$ 依次为 $1,4,3$。朝 $b$ 时，两次切开的出发侧权重分别为 $1,5$，故 $h_b(a)=1/1+5/3=8/3$。朝 $a$ 时，先切电导为三的边只含 $b$，再切电导为一的边含 $b,x$，故 $h_a(b)=3/3+7/1=8$。两式相加为 $32/3$，而 $V_wR(a,b)=8(1+1/3)=32/3$。这也给出通勤时间不能平分为两个相等单程的例子。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 解。** 新旧图的 $a,b$ 间路径只有 $ab$，有效电阻都为一。旧图两向均一步即到；新图从 $b$ 仍一步到 $a$，但从 $a$ 到 $b$ 的唯一割把 $a,x$ 放在出发侧，顶点原图权重之和变为 $(1+w)+w=1+2w$。按树上公式该方向正好增加 $2w$ 步，通勤时间也从 $2$ 增到 $2+2w$。电阻不变，总权重却由 $2$ 增到 $2+2w$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 解。** 尚未达到固定目标时，下一步正好到达它的概率是 $1/(n-1)$，不依赖当前在哪个非目标点，因此等待是参数 $1/(n-1)$ 的几何步数，均值 $n-1$。两向相同，$V_w=n(n-1)$，故 $R(a,b)=2(n-1)/(n(n-1))=2/n$。所有非对角到达期望相等，Matthews 的上下界均为 $(n-1)H_{n-1}$，所以它就是任一起点的精确平均覆盖步数。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 解。** 在两端固定电位差为一，每段弧的内点势沿路等差，故两段各自流出 $1/k,1/(n-k)$，合起来给 $R(a,b)=k(n-k)/n$。环有一个反射交换两个端点，两个单程期望相等；因 $V_w=2n$，各为 $k(n-k)$。这个乘积的最大整数值在 $k$ 最接近 $n/2$ 时取得，即 $\lfloor n^2/4\rfloor$。直接代入 Matthews 的上界，得到覆盖期望至多 $H_{n-1}\lfloor n^2/4\rfloor$，无需用通勤时间替代这里已算出的单程时间。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1** 前一读数为 $1$ 的概率是 $c_1=1/2$，条件下 $f_1=(3/4,1/4)$。预测第二工况的分布为 $(5/8,3/8)$，读数为 $0$ 后未归一化为 $(5/32,9/32)$，故 $c_2=7/16$、$f_2=(5/14,9/14)$、$\mathcal L=7/32$。从第一工况起看到第二读数 $0$ 的后向概率为 $\beta_1=(3/8,5/8)$。将首期前向向量 $(3/8,1/8)$ 逐项乘后向概率，再除以 $7/32$，得到 $\gamma_1=(9/14,5/14)$。在末端，$\gamma_2=f_2$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2** 四种路径和记录一起出现的概率依序为 $(9,9,1,9)/128$（行列依次为 $A,B$）。除以 $\mathcal L=28/128$，得 $\xi_1=\bigl(\begin{smallmatrix}9&9\\1&9\end{smallmatrix}\bigr)/28$。切换后验概率是两个非对角元之和 $(9+1)/28=5/14$。行和 $(18,10)/28=(9,5)/14$ 是 $\gamma_1$；列和 $(10,18)/28=(5,9)/14$ 是 $\gamma_2$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3** 设每个未来因子的公共值为 $g(y_s)$。给定任意未来隐路径，对应读数的概率总是 $\prod_{s>t}g(y_s)$；对未来路径求和仍得同一乘积。因此 $\beta_t(i)$ 不依赖于 $i$，平滑时它在归一化中完全抵消，$\gamma_t=f_t$。若其乘积为零，整份记录也不可能，本题已排除。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4** 首次读出 $0$ 的概率 $c_1=1/2$，条件状态确定为 $A$。因为转移是恒等的，第二期仍为 $A$，读出 $1$ 的概率 $c_2=0$，整份记录概率零。条件在该记录上的分布没有由模型给定，不能将第二期任意改成均匀向量，也不能返回一个归一化的平滑后验。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5** 读数无区分能力，后验等于先验路径律。第一期的边际众数为 $A$（概率 $2/5$）。第二期边际为 $(0,3/5,2/5)$，众数为 $B$；其中去到 $B$ 的是 $B,C$ 两条路径的质量之和。转移 $A\to B$ 的概率为零，所以逐坐标选众数拼出的 $(A,B)$ 甚至不是可行路径。最有可能的完整路径反而是 $(A,C)$，概率 $2/5$。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1** 初始后验给 $\lambda^+=(9/14,5/14)$。把 $\xi_1$ 逐行标准化，得 $P^+=\bigl(\begin{smallmatrix}1/2&1/2\\1/10&9/10\end{smallmatrix}\bigr)$。对状态 $A$，第一读数贡献 $9/14$ 给读数 $1$，第二读数贡献 $5/14$ 给读数 $0$；总数为一，故 $g_A^+(1)=9/14$。对状态 $B$，两期的责任依次为 $5/14,9/14$，故 $g_B^+(1)=5/14$。其他字母的概率各为补数。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2** 单份记录概率为 $\sum_i\lambda_i g_i(y_1)$，多台设备只把这些项相乘，仍没有任何 $P_{ij}$ 出现。由此所有有相同 $\lambda,g$ 的转移矩阵都给同一份数据分布，不能识别 $P$。对应的 EM 转移责任之和是空和，所有行都没有可用于更新的计数。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3** 旧模型下路径和整份记录独立，故每一时刻的后验始终是平稳分布 $\gamma_t(i)=\lambda_i$，并有 $\xi_t(i,j)=\lambda_iP_{ij}$。各读数责任 $M_i(y)$ 是 $\lambda_i$ 乘上全部记录中读数 $y$ 的次数，逐行归一化后都等于总体经验读数频率，因此各行仍相同。若有非空转移记录，$N_{ij}$ 是 $\lambda_iP_{ij}$ 乘上总站间次数；严格正的 $\lambda_i$ 可在归一化时约掉，得到 $P_{ij}^+=P_{ij}$。同样 $\lambda^+=\lambda$。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4** 设 $\pi$ 是交换两个状态的置换。可写成 $\lambda_i'=\lambda_{\pi(i)}$、$P_{ij}'=P_{\pi(i),\pi(j)}$、$g_i'(y)=g_{\pi(i)}(y)$。对一条隐路径 $(i_t)$，新模型的联合概率等于旧模型为路径 $(\pi(i_t))$ 和同一记录赋予的联合概率。隐路径的逐点换名是双射，求和后观测似然不变；这与状态名字是否有额外物理含义是两件事。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5** 把分数计数换为严格正的 $N_j+a_j-1$，逐行概率和仍为一。由对数凹性，最优为 $p_j^+=(N_j+a_j-1)/\sum_k(N_k+a_k-1)$。这相当于在 $Q$ 上加入行对数先验，Jensen 下界在两侧都加入同一个先验差后，证明的是观测对数似然加对数先验的目标不降。原观测似然单独未必不降：先验可能将最常见的转移概率往自己偏好的方向推离最大似然点。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** $++,+-,-+,--$ 的似然比分别为 $9/4,3/4,3/4,1/4$。只有 $++$ 的概率质量高于均匀律，正差为 $(9/4-1)/4=5/16$，所以取事件 $\{++\}$ 达到总变差。由 (21.1) 得卡方距离 $(1+1/4)^2-1=9/16$，Cauchy–Schwarz 上界为 $3/8$，不必与精确总变差相等。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** $i\in A$ 时 $w_A(x^{[i]})-w_A(x)=-2w_A(x)$，$i\notin A$ 时为零，相加便得特征值。在均匀律下 $\mathbb E_\pi w_Aw_B=0$ 若 $A\ne B$，因为对称差中含一个独立对称符号；若相等则为 $1$。将乘积 $\prod_i(1+\delta x_i)$ 展成 $\sum_A\delta^{|A|}w_A(x)$，剔除常数项后平方积分，得 $\sum_{k=1}^n\binom nk\delta^{2k}=(1+\delta^2)^n-1$。最小正的衰变特征值为 $2$，但一级衰变模式有 $n$ 个，高维混合不能用一项代替全部。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 第一时刻 $n\delta^2=n e^{-4(\log n)/5}=n^{1/5}\to\infty$，用正号总数的检验得 $d_n\ge1-8n^{-1/5}\to1$。第二时刻 $n\delta^2=n^{-1/5}\to0$，用平方距离得 $d_n\le\tfrac12\sqrt{\exp(n^{-1/5})-1}\to0$。两界约束的是同一个尺度的两端，而不能在该尺度为常数时单独给出精确轮廓。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** 第一标准对应 $\Phi^{-1}((1+\varepsilon_1)/2)=1/2$，公式中的偏移为 $-\frac12\log1=0$；第二标准对应正态分位数 $1$，偏移为 $-\frac12\log2$。第一标准较小，需要等得更久，两种混合时间之差趋于 $\frac12\log2$，而公共的主要增长项为 $(1/4)\log n$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 把速率 $1$ 的 Poisson 时钟用均匀的独立坐标标记拆分，第 $i$ 个坐标获得独立速率 $1/n$ 的时钟；或者直接从生成元看，新生成元是 $Q_n/n$。所以新时间 $t$ 对应旧时间 $t/n$，混合位置为 $(n/4)\log n$，窗口量级为 $n$；在 $t=(n/4)\log n+cn$ 时得到 (21.2) 的同一个轮廓。若恰跳固定次数而没有停步，每一步都翻转总体奇偶性，到时只可能占据某个奇偶类，而平稳均匀律将一半质量分给另一个类。这样的过程不能从 Poisson 化结论直接推出同样混合。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解答。** $++,+-,-+,--$ 对应似然比 $15/8,9/8,5/8,3/8$。前两项的质量正差相加为 $[(15/8-1)+(9/8-1)]/4=1/4$，即总变差。分离距离用最小比例，得 $1-3/8=5/8$。至少一个坐标未刷新的概率是 $1-(1-1/2)(1-1/4)=5/8$，所以分离与刷新尾相等，且这里严格大于总变差。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解答。** 两次首刷新独立，因此
$$
\mathbb P(T>t)=e^{-2r_1t}+e^{-2r_2t}-e^{-2(r_1+r_2)t}.
$$
对 $t\ge0$ 积分得 $\mathbb ET=1/(2r_1)+1/(2r_2)-1/[2(r_1+r_2)]$。两个时钟同时在走，所等的是后结束者；代数上 $\max(S_1,S_2)=S_1+S_2-\min(S_1,S_2)$，减去的正是同时等待的那一段。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解答。** $\bigl(1-e^{-2t}\bigr)^n\ge1-\varepsilon$ 恰当且仅当 $e^{-2t}\le1-(1-\varepsilon)^{1/n}$，故首次时刻为 $-\frac12\log[1-(1-\varepsilon)^{1/n}]$。写 $b=-\log(1-\varepsilon)>0$，则方括号为 $1-e^{-b/n}=b/n+O(n^{-2})$，所以最早时刻等于 $\frac12\log n-\frac12\log b+o(1)$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解答。** 记慢组大小 $m=\lfloor\sqrt n\rfloor$，快组大小 $n-m$。在总变差中心，慢组平方和 $m e^{-2t}\to e^{-2c}$，快组平方和 $(n-m)e^{-4t}\to e^{-4c}$，最大偏差趋零，故极限为 $2\Phi(\frac12\sqrt{e^{-2c}+e^{-4c}})-1$。在分离中心，慢组一次和 $m e^{-t}\to e^{-c}$，快组一次和 $(n-m)e^{-2t}\to e^{-2c}$，最大偏差亦趋零，故分离趋于 $1-\exp[-e^{-c}-e^{-2c}]$。这两个时刻都能看见两组贡献，但累加方式不同。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解答。** 例 22.4 给 $t_{\rm mix}(1/8)/n\to\frac12\log4$、$t_{\rm mix}(1/4)/n\to\frac12\log2$，两者之比趋于 $2$，不是 $1$。在任意一组二状态坐标上，$w_A$ 的衰变特征值为 $2\sum_{i\in A}r_i$，所以单慢坐标和全体都取 $r_i=1/n$ 的模型都具有相同谱间隙 $2/n$。后一模型却由练习 21.5 有位置 $(n/4)\log n$、宽度 $O(n)$ 的截断；间隙相同不能分清是一个慢模式拖尾，还是许多模式一起退场。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解答。** (23.2) 给 $r_H(1)=(2^{2H}-2)/2=2^{2H-1}-1$。三种值分别为 $1/\sqrt2-1<0$、$0$、$\sqrt2-1>0$。由于这两增量是中心高斯，负相关表示一个为正时另一个更偏向为负，正相关相反；当 $H=1/2$ 时相关为零，在联合高斯下两者独立。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解答。** $B_H(3t)$ 是方差 $(3t)^{2H}$ 的中心正态，故四阶矩为 $3(3t)^{4H}$。把两个时间代入 (23.1)，得到 $\operatorname{Cov}(B_H(t),B_H(-t))=(1-2^{2H-1})t^{2H}$。两个区间虽然不重叠，分数布朗运动并没有普遍的独立增量；除 $H=1/2$ 外，协方差一般非零。$B_H(-t)$ 还是对应从 $-t$ 到 $0$ 的正向增量的反号，方向要分清。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解答。** 写 $f(k)=k^{2H}$、$a_k=f(k)-f(k-1)$。对 $k\ge1$，$2r_H(k)=a_{k+1}-a_k$，所以方差
$$
m+2\sum_{k=1}^{m-1}(m-k)r_H(k)
=m+\sum_{k=1}^{m-1}(m-k)(a_{k+1}-a_k)
=m+f(m)-m\,a_1=m^{2H},
$$
其中 $a_1=1$。这也等于 $\operatorname{Var}(B_H(m)-B_H(0))$。若误当成各步独立，方差会始终写成 $m$；实际在 $H>1/2$ 时增长更快，在 $H<1/2$ 时增长更慢。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解答。** $H=0$ 时核在零附近的阶是 $|\xi|$，不造成发散；在无穷处，可在每个区间 $[2\pi j+\pi/2,2\pi j+3\pi/2]$ 上用 $1-\cos\xi\ge1$，从下方比较到只差常数倍的调和级数，故发散。$H=1$ 时远处由 $2|\xi|^{-3}$ 控制可积，但零附近 $(1-\cos\xi)|\xi|^{-3}\sim(2|\xi|)^{-1}$，所以在零端发散。这说明定理中 $0<H<1$ 来自两端积分的不同限制。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解答。** 两个区间相隔正距离，(23.1) 对两个时间的混合导数在此区域存在，只有 $-\tfrac12(y-x)^{2H}$ 的部分参与混合求导，结果为 $H(2H-1)(y-x)^{2H-2}$。对 $x\in[s,t]$、$y\in[u,v]$ 积分，四角项正是两个增量的协方差。因此在 $H\ne1/2$ 时，符号由 $2H-1$ 决定；等于 $1/2$ 时该混合导数为零，协方差也为零。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**练习 24.1 解答。** $H=1/2$ 时网格增量独立、方差 $1/n$，故 $Q_n\overset d=\chi_n^2/n$，均值 $1$、方差 $2/n$。这与定理 24.1 中所有非零滞后 $r_H(k)$ 为零时的方差等式一致。用 Chebyshev 在所有整数上直接求和，得到的上界正比于 $\sum_n1/n$，不收敛，因此不能以此推出所有整数 $n$ 上的几乎必然收敛。二进网格则使这组上界可和；前一种论证不够，并不等于前一种收敛是假的。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**练习 24.2 解答。** $4H-4=-2/5$，方差上界为 $O(n^{-2/5})$。沿 $n=2^j$ 有 $\sum_j2^{-2j/5}<\infty$，所以尽管比 $1/n$ 慢，仍可用同一个 Borel–Cantelli 论证。因 $1-2H=-4/5$，原 $Q_{2^j}$ 与 $(2^j)^{-4/5}$ 几乎必然等价，趋零。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**练习 24.3 解答。** $H=1/4$ 时 $Q_{2^j}\sim(2^j)^{1/2}$、$A_{2^j}\sim\sqrt{2/\pi}(2^j)^{3/4}$。$H=3/4$ 时 $Q_{2^j}\sim(2^j)^{-1/2}$、$A_{2^j}\sim\sqrt{2/\pi}(2^j)^{1/4}$，各等价式均几乎必然成立。后一情形的平方和趋零，若过程是连续半鞅就迫使二次变差为零，从而有限变差；但绝对和发散使总变差无穷，排除了连续半鞅。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**练习 24.4 解答。** 取独立标准正态 $U,Z$，令 $V=rU+\sqrt{1-r^2}Z$。所得二元向量是中心高斯且有指定协方差矩阵，故与目标同律（$r=\pm1$ 时也可用此式）。因为 $\operatorname{Cov}(|U|,|Z|)=0$，且 $||V|-|Z||\le|r|(|U|+|Z|)$，Cauchy–Schwarz 与 $\sqrt{\operatorname{Var}|U|}\le1$ 给
$$
|\operatorname{Cov}(|U|,|V|)|\le |r|\sqrt{\mathbb E(|U|+|Z|)^2}\le 2|r|.
$$
最后一步用 $L^2$ 三角不等式和两个标准正态的二阶矩。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**练习 24.5 解答。** 写 $E_i=\epsilon_{i+1}-\epsilon_i$，由网格内独立与方差相同，$\mathbb E E_i^2=2\sigma^2$。若 $|i-j|>1$，两平方用到的噪声不交，因而独立；其他项二阶矩由噪声四阶矩统一控制。于是 $n^{-1}\sum_i E_i^2$ 的方差为 $O(n^{-1})$，沿二进子列用 Chebyshev 与 Borel–Cantelli 得几乎必然趋于 $2\sigma^2$，不需要各网格独立。另一方面定理 24.1 给 $Q_n/n\sim n^{-2H}\to0$；归一化交叉项 $\left|n^{-1}\sum_i E_i\Delta_i^n\right|$ 由两份平均平方乘积的平方根控制，故也趋零。因此 $n^{-1}\sum_i(Y_{i+1}-Y_i)^2\to2\sigma^2$。此时读数的平方和呈 $n$ 阶，比值 $\log Q_n(Y)/\log n\to1$，直接套粗糙度公式会错读成 $H=0$。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**练习 25.1 解答。** 两个权重分别为 $(1/3)e^{-Y_t-t/2}$ 与 $(2/3)e^{Y_t-t/2}$，胜算是 $2e^{2Y_t}$. 当 $Y_t=1/2$ 时第二状态概率为 $2e/(1+2e)$。由于状态固定，两个似然都只含 $Y_t$ 与 $t$；在这个模型里，中间曲线不再提供额外的状态信息。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**练习 25.2 解答。** 令 $A_t=\exp(hY_t-h^2t/2)$。这时所有对角因子都相等，$K_Y=Q^\mathsf T$，故 $\rho_t=A_t e^{Q^\mathsf Tt}\mu$。状态边际是概率向量，所以 $S_t=A_t$、$\pi_t=e^{Q^\mathsf Tt}\mu$。观测可以支持或反对“有这个统一漂移”的整体模型，却区分不了其中不同的隐藏状态，故只改变未归一化质量。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**练习 25.3 解答。** 沿 $y(t)=t$，$h_1=0$ 的对角因子为一，$h_2=2$ 给 $e^{2t-4t/2}=1$，所以 $D_y=I$，且 $u'=Q^\mathsf Tu$。令 $p_2(t)$ 为状态 2 的分量，它满足 $p_2'=2(1-p_2)-p_2=2-3p_2$，初始为零。于是 $p_2(1)=\tfrac23(1-e^{-3})$，$p_1(1)=\tfrac13+\tfrac23e^{-3}$。这个结果来自连续路径版本，并没有把原 Itô 模型的二次变差替换成直线的二次变差。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**练习 25.4 解答。** 由塔式期望，$\mathbb E^0\rho_t(i)=\mathbb E^0[L_t\mathbf1_{\{X_t=i\}}]$。给定整条状态路径时 $\mathbb E^0 L_t=1$，所以这就是原链的边际。加总为一。通常不能把分子和分母各自取期望再相除：例如静态两状态先验各半，漂移为 $0$ 和 $1$ 时，第二状态后验为 $L/(1+L)$，其中参考律下 $L=e^{Y_t-t/2}$，$\mathbb E^0 L=1$ 而 $t>0$ 时 $L$ 非常数。严格凹性给 $\mathbb E^0[L/(1+L)]<1/2$。若改用真实观测律取期望，则条件后验的平均自然等于状态边际；两种期望用的测度不同。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**练习 25.5 解答。** $K_y(t)$ 的非对角 $(j,i)$ 元是 $q_{ij}D_{ii}(t)/D_{jj}(t)$，正性与生成矩阵的那条有向边完全相同。用积分因子消掉对角项后，逐次逼近式由从正初值经若干正边的有序积分组成。不可达状态没有任何这样的项，所以其权重为零。若一条路径有 $r$ 条边，在时长 $t>0$ 内可积分于 $0<s_1<\cdots<s_r<t$；每个系数在对应边上处处正，这个集合有正体积，故至少该项为正。原点已经有正初值的状态只用零步项。乘回严格正的 $D_y$ 再归一化都不会改变支撑。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**练习 26.1 解答。** $\bar h_t=-1+3p_t=-1/4$，$\Delta=3$。漂移 $2(3/4)-1/4=5/4$；创新项乘数 $3(1/4)(3/4)=9/16$，于是 $d[p]_t/dt=(9/16)^2=81/256$。实际 $I$ 的增量也可写成 $dY_t+dt/4$；组合漂移时，不能在创新式和原观测式中再扣一遍均值。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**练习 26.2 解答。** 胜算对数为
$$
\ell_t=\ell_0+\Delta Y_t-\tfrac12(h_1^2-h_0^2)t.
$$
若真实状态是 $i$，$Y_t=h_it+W_t$，而 $W_t/t\to0$ 几乎处处。因此 $\ell_t/t$ 在状态 1 时趋于 $+\Delta^2/2$，在状态 0 时趋于 $-\Delta^2/2$。由于 $\Delta\ne0$，$\ell_t$ 最终发散到相应方向，而 $p_t=e^{\ell_t}/(1+e^{\ell_t})$ 分别趋一或零。这里状态从不切换；并未证明持续切换时把过去拉长也必能完全辨认当前状态。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**练习 26.3 解答。** 时刻 1 状态 1 对状态 0 的胜算为 $e^{Y_1-1/2}=e^{-1/2}$，实时概率 $1/(1+e^{1/2})$。未来时段 $(1,2]$ 的相对似然为 $\exp((Y_2-Y_1)-(2-1)/2)=e^{3/2}$，乘到原胜算得 $e^1$，故平滑概率 $e/(1+e)$。状态整段固定，答案也就是用时刻 2 的整段观测更新同一状态的概率；若状态可以切换，左端和右端状态不再是同一随机变量。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**练习 26.4 解答。** 对角矩阵是 $D_Y(s)=A_s I_d$，其中 $A_s=e^{hY_s-h^2s/2}>0$。所以 $K_Y(s)=Q^\mathsf T$、$u(s)=e^{Q^\mathsf T s}\mu$。由于 $Q\mathbf1=0$，后向终值 $b(T)=A_T\mathbf1$ 的解是恒定的 $b(s)=A_T\mathbf1$。在 (26.6) 归一化时这个公共因子消掉，平滑概率与实时滤波同为 $u(s)$。未来读数的似然对于所有当前状态完全一样。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**练习 26.5 解答。** 若给定时刻 $s$ 的真实状态和此前联合记录，未来隐藏状态仍由该状态经 $e^{Qu}$ 的行转移律生成。对隐藏状态在 $\mathcal Y_s$ 下的列分布平均，得 $e^{Q^\mathsf T u}\pi_s$。对平滑向量应用条件期望的塔式恒等式，因为 $\mathcal Y_s\subseteq\mathcal Y_T$，就还原 $\pi_s(i)$。这是对还没看到的后续读数做平均，不是在每个后续路径上两者相等；练习 26.3 的两项即是反例。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

在 $x$ 处首步方程是 $h(x)=1/4+h(x)/4$，所以 $h(x)=1/3$。矩阵对称、$\pi$ 均匀，容量为 $(1/3)(1/4)(1-1/3)=1/18$。访问 $a$ 的期望次数 $(1/3)/(1/18)=6$；访问 $x$ 的期望次数 $(1/9)/(1/18)=2$。两者之和是八，初始停在 $a$ 已计入。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

正向平衡分布集中于 $a_2$，反向的起始边界是单点 $\{b\}$，所以反向分布集中于 $b$。反向电势为 $1-h$，四点的值依次 $0,0,2/3,1$，其迹均值为 $5/12$。容量仍是 $1/24$，故反向平均步数为 $(5/12)/(1/24)=10$。两边使用同样容量，但占用恒等式的加权电势分别为 $7/12$ 与 $5/12$，因此正向是十四、反向是十。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

在 $a,x$ 的顺序下，
$$
I-P_{CC}=\begin{pmatrix}1/4&-1/4\\-1/4&3/4\end{pmatrix},\qquad
G_B=\begin{pmatrix}6&2\\2&2\end{pmatrix}.
$$
取第一行乘奖励向量得到 $6\cdot2+2\cdot7=26$。由 (27.3) 算则是 $[(1/3)2+(1/3)(1/3)7]/(1/18)=26$，两条路得到同一结果。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

扩大 $B$ 增加了必须取零的点，极小问题的可行集只会缩小，故容量不能下降。新边界让 $h$ 在两点 $a_1,a_2$ 等于一、其余等于零。只有跨过 $a_2x$ 一条边贡献，从而容量是 $(1/4)(1/4)=1/16$，平衡起点仍为 $a_2$。加权电势为 $\pi(A)=1/2$，平均命中新边界为 $8$ 步，小于原来的 $14$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

逐点有 $\mathbf1_A\le h\le\mathbf1_{\Omega\setminus B}$，乘上正的 $\pi(x)$ 求和，两个界是 $\pi(A)/\operatorname{cap}$ 和 $(1-\pi(B))/\operatorname{cap}$。下界取等恰当 $h$ 在全部非边界点为零，上界取等恰当那些点全为一。取单位电导路径 $a-b-x$ 且 $A=\{a\},B=\{b\}$，从 $x$ 必先到 $b$，只取下界；改成 $x-a-b$，从 $x$ 必先到 $a$，只取上界。两条线路在非边界点都具有正的平稳质量，故另一个等号确实不成立。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

$P_{VV}=P(x,x)=1/4$，所以出入 $x$ 的 Green 因子是 $4/3$。两个方向换站概率都是 $(1/4)(4/3)(1/2)=1/6$，迹链自环各为 $5/6$。片段平均时长在 $a,b$ 分别为 $1+(1/4)(4/3)=4/3$、$1+(1/2)(4/3)=5/3$。从 $a$ 命中 $b$ 之前迹链总在 $a$，平均需 $6$ 步；乘从 $a$ 起的每段时长得原链平均 $8$ 步。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

原链在三站均匀，$\pi(U)=2/3$，上一章算得容量 $1/18$，也可用出发流量 $\pi(a)P^U(a,b)=(1/3)(1/6)$ 直接核对。迹链归一后两站各占 $1/2$，故容量是 $(1/2)(1/6)=1/12$。未归一的迹链边权为 $\pi(a)P^U(a,b)=1/18$，归一时边电导整体除以 $\pi(U)$，所以两个数字并不冲突。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

$x$ 只能回到 $a$，所以经 $x$ 的一段只在迹链里增加 $a$ 的自环，迹链两方向互跳仍为 $r$，与 $s$ 无关。$x$ 的绿函数是 $1/s$，故 $\ell_U(a)=1+q/s$。迹链从 $a$ 到 $b$ 的步数是成功率 $r$ 的几何变量，而到达前每个起点都在 $a$，因此原链平均时间为 $(1+q/s)/r$，在 $s\downarrow0$ 时无界。该链可逆：平稳权可取 $\pi(a)=\pi(b)$、$\pi(x)=\pi(a)q/s$ 后统一归一。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

如果要求对任意原始起点都给同一个宏观核，从每个 $a\in A$ 单独起步，下一步宏观状态为 $B$ 的概率必须相同；从 $B$ 同理，得必要性。反过来，给定原始当前状态的跨区率在同一区内恒定，因此再条件于任意宏观历史，取条件期望后仍只依赖当前区，得到同一个宏观核。未命中 $B$ 时，下一轮无论在哪个 $A$ 点都以 $p$ 成功，逐轮相乘得 $P_a^U(\tau_B^U>k)=(1-p)^k$ 对 $k\ge0$，所以平均为 $1/p$。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

逐条迹路径上，在命中 $B$ 之前每个 $Y_k$ 都位于 $U\setminus B$，所以每项片段均值都在该集合的最小和最大值之间。求和取期望即得两个夹界。以 $b$ 为目标时只有 $a$ 可在到达前出现，两个界同为 $6(4/3)=8$；改以 $a$ 为目标，两界同为 $6(5/3)=10$。统一乘 $1/\pi(U)=3/2$ 却在两个方向都给九，一个偏大、一个偏小；它没有保持停时前的状态构成。

</div>

## 第二十九章

[返回本章](29_empirical_occupation_and_flow_large_deviations.md)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

五条边各出现一次：$N_{01}=N_{12}=N_{21}=N_{10}=N_{02}=1$。零态出二、入一，散度 $+1/T$；一态出入各二，散度零；二态出一、入二，散度 $-1/T$。正的是初态，负的是末态，与流出减流入的约定一致。如果改成流入减流出，端点符号也须同时换掉。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

在目标占用下，$b_{01}=(1/2)2=1$，$b_{10}=(1/2)1=1/2$，故
$$
 I=\Phi(4/5,1)+\Phi(4/5,1/2)
   =\tfrac45\log(32/25)-\tfrac1{10}.
$$
用于把这份读数变成普通情况的两条新跳率都等于 $(4/5)/(1/2)=8/5$；这里目标流已经固定，构造的是实现它的跳率，而不是对目标占用单独进行流最小化。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

流入与流出的边每点各只有一条，平衡迫使所有流相等，设为 $k$。记 $b_i=\mu(i)q_i>0$，目标代价是 $\sum_i\Phi(k,b_i)$。对 $k>0$ 求导是 $m\log k-\sum_i\log b_i$，二阶导为 $m/k>0$；故最小点 $k_*=(\prod_i b_i)^{1/m}$。此时所有对数项之和为零，最小速率是 $\sum_i b_i-mk_*$。若某个 $b_i=0$，有限速率只允许该边流零，平衡迫使环上全部为零，速率是 $\sum_i b_i$；也和几何平均置零后的公式相同。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

各 $\Phi$ 非负，且为零恰在 $k_{ij}=\mu(i)q_{ij}$。在这组流上，零散度正是 $\mu Q=0$，由不可约性等价于 $\mu=\pi$。反过来把 $\mu=\pi$、$k=\pi(i)q_{ij}$ 代入，每项都为零。对三态等速单向环，$\pi$ 均匀，若公共跳率为 $a>0$，顺向流都是 $a/3$，逆向边不存在、视为零。各站进出平衡，但逐对方向不相等；若强行要求逐对相等便会错误排除原链的典型流。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

$k=0$ 时每条边的代价是 $\mu(j)q_{j\ell}$，只有从 $i$ 出发的边有贡献，所以 $I(\delta_i,0)=q_i$。从 $i$ 出发，在时间 $T$ 内一直不跳的概率恰是 $e^{-Tq_i}$，确与此速率相合。从别处出发，目标 $\mu_T=\delta_i$ 本身概率为零，因为第一次停留时间几乎必然严格正；这不反驳大偏差下界，它针对的是包含目标的开邻域，允许在初期用有界时间沿可达路径走到 $i$，再在后续几乎全程留在 $i$。

</div>

## 第三十章

[返回本章](30_reversible_occupation_rate_and_reward_spectrum.md)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

在状态 $1$ 的目标占用 $x=1/2$ 时，代价 $J(1/2)=(1-1/\sqrt2)^2=3/2-\sqrt2$。端点 $x=0$ 与 $x=1$ 分别给 $2$ 与 $1$；只有 $2(1-x)=x$ 时两平方根相同，得 $x=2/3$ 的零代价。这也是长期平稳时在状态 $1$ 的占用比例。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

两边跳率各自对称，所以 $\pi=(1/3,1/3,1/3)$。第一条边两向的最优流为 $\sqrt{(1/4)(1/2)}=1/\sqrt8$，第二条边因为率为二，两向流均为 $2/\sqrt8$。能量是
$$
 (1+2)(\sqrt{1/2}-\sqrt{1/4})^2=3(1/\sqrt2-1/2)^2.
$$
若 $\mu=\delta_1$，所有流均为零，退出率为 $1+2=3$，所以速率是三。用（30.1）也可从两条跨零边依次得到一与二。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

对每条有边的 $\{i,j\}$，均有 $b_{ij},b_{ji}>0$，要在（30.2）的求和上取得总上界，则各边的 AM–GM 均须取等号。条件是 $b_{ij}u_j/u_i=b_{ji}u_i/u_j$，即 $u_j/u_i=\sqrt{\rho_j/\rho_i}$。图连通，沿任一路径相乘，得到 $u_i=C\sqrt{\rho_i}$ 对全部 $i$ 成立，$C>0$。反过来这些向量的确使每边等号成立；整向量统一缩放不改比值，但不同状态各自缩放若不相同，就会破坏至少一条边的等号。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

倾斜矩阵为 $\begin{pmatrix}-a&a\\ b&s-b\end{pmatrix}$，迹 $s-a-b$，行列式 $-as$。解二次特征方程得到较大根
$$
 \Lambda(s)=\tfrac12\left[s-a-b+\sqrt{(s+a-b)^2+4ab}\right].
$$
故 $\Lambda'(0)=\tfrac12[1+(a-b)/(a+b)]=a/(a+b)$，是平稳时状态 $1$ 的占用率，也就是平稳平均报酬。再求导得 $\Lambda''(0)=2ab/(a+b)^3$，正性反映瞬时收益不是常数。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

由 $\sqrt{1+\varepsilon z_i}=1+\varepsilon z_i/2+O(\varepsilon^2)$，有限图上可同时控制所有余项，代入（30.1）得
$$
 J(\mu_\varepsilon)=\frac{\varepsilon^2}{4}
       \sum_{\{i,j\}}c_{ij}(z_i-z_j)^2+O(\varepsilon^3).
$$
系数为零恰在每条边上 $z_i=z_j$；图连通便是全体坐标相同，且 $\sum_i\pi(i)z_i=0$ 迫使该常数为零。因此非零方向的二次系数严格正。这里边是无向只数一次，若改写为对有序双向边求和则系数还须另除以二。

</div>


## 第三十一章

[返回本章](31_joint_jump_reward_covariance_and_central_limit.md)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

平稳律为 $(1/3,2/3)$。带符号跳数是 $X_T-X_0$，本身只改首尾，故 $m=2/3$ 也可由 $\pi g$ 算出。具体地 $g_0=2$、$g_1=0$，在状态零处的方程给 $2(h_1-h_0)=-(2-2/3)$，即 $h_1-h_0=-2/3$，状态一处也满足。修正后两条边各记 $1/3,-1/3$，各边平稳流率为 $2/3$，故长期方差率为 $2(2/3)(1/3)^2=4/27$，与只记占用时间一致。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

记 $s=a+b$。$\pi=(b,a)/s$，两笔的均值率分别为 $a/s$ 与 $2ab/s$。两笔 Poisson 解从零到一的差分别是 $1/s$ 与 $(b-a)/s$。占用账的两条修正跳权为 $1/s,-1/s$；跳数账的两条为 $2b/s,2a/s$。共用的边流率 $ab/s$ 给
$$
 \Sigma_{11}=\frac{2ab}{s^3},\qquad
 \Sigma_{12}=\frac{2ab(b-a)}{s^3},\qquad
 \Sigma_{22}=\frac{4ab(a^2+b^2)}{s^3}.
$$
所以 $b>a$ 时交叉项为正，$a>b$ 时为负，等速时为零。若停在状态一而该处切出速率更高，时间账与跳数账在长尺度上便有正的共同波动。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

记 $q_i=1,2,3$，三条边流必须相等。取 $S=\sum_i1/q_i=11/6$，则 $\pi_i=1/(Sq_i)$ 且 $\pi_i q_i=1/S$。跳数均值率为 $m=3/S=18/11$。方程在第 $i$ 站给 $q_i[1+h_{i+1}-h_i]=m$，故修正跳权为 $m/q_i$，三个势差和为零（下标模三）。于是长期方差率为
$$
 \frac1S\sum_i(m/q_i)^2=\frac{2646}{1331}.
$$
完整圈数就是 $\lfloor N_T/3\rfloor$，与 $N_T/3$ 只差有界误差。均值率除以三得 $6/11$，方差率除以九得 $294/1331$。作为另一核对，一圈的耗时是三个独立指数时间之和，均值 $11/6$、方差 $49/36$；更新计数方差常数为二者的 $\operatorname{Var}/(\operatorname{mean})^3$，结果相同。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

新账 $A_T'=A_T+Tc+\phi_{X_T}-\phi_{X_0}$。新漂移为 $g'=g+c+Q\phi$，故 $m'=m+c$（$\pi Q=0$）。归一化 Poisson 解改为 $h'=h-\phi+\sum_i\pi_i\phi_i$，满足 $\pi h'=0$ 和 $Qh'=-(g'-m')$。边上的新势差正好抵消新增的边权，因而 $\eta'=\eta$，$\Sigma'=\Sigma$，鞅部分完全相同。向量各坐标用同一个状态链，所以此结论同时保持交叉项。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

令 $n=|S|$、$e=|E|$。线性方向由任意的状态系数 $r$ 与边系数 $w$ 指定。零方向按命题 31.4 是一维常数状态系数与所有边势差。势函数映到边势差的核是常数（由强连通性），像维数为 $n-1$。两类系数在不相交的坐标块，故联合核维数为 $1+(n-1)=n$，在 $n+e$ 维观测里秩为 $e$。常数占用方向来自总占用时间恒为 $T$；固定节点的流出减流入是该节点在起点的指示减终点的指示。所有节点的进出差合计恒零，其余 $n-1$ 条独立，恰与势差维数一致。

</div>

## 第三十二章

[返回本章](32_finite_chain_reward_moderate_deviations.md)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

等速时每次等待独立同为 $\mathrm{Exp}(\lambda)$，所以 $N_T$ 为参数 $\lambda T$ 的 Poisson 变量，$\Lambda(s)=\lambda(e^s-1)$，与初态无关。扣掉 $\lambda T$ 后用（32.5）的原定义，
$$
 L_T(\theta)=\lambda\frac{e^{\varepsilon_T\theta}-1-\varepsilon_T\theta}{\varepsilon_T^2}
   =\frac{\lambda\theta^2}{2}+\frac{\lambda\theta^3}{6}T^{-1/3}+O(T^{-2/3})
$$
对每个固定 $\theta$ 成立。非零的 $\theta$ 有 $T^{-1/3}$ 的三次修正；$\theta=0$ 时整式恒零，无须称其修正非零。指数速度是 $T^{1/3}$，而原偏移尺度是 $T^{2/3}$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

令 $D_\theta$ 的对角元为 $e^{\theta^{\mathsf T}\phi_i}$。对 $i\ne j$，$(D_\theta^{-1}K_\theta D_\theta)_{ij}=q_{ij}e^{\theta^{\mathsf T}(w_{ij}+\phi_j-\phi_i)}$，而相似对角元不变。加状态常数给
$$
 K_\theta'=D_\theta^{-1}K_\theta D_\theta+(\theta^{\mathsf T}c)I .
$$
所以局部特征值只平移 $\theta^{\mathsf T}c$，恰与 $m'=m+c$ 的中心化相消。Hessian 及其中间尺度的速率不变；这也与原路径只多固定线性项及有界端点差相符。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

二维协方差为 $\operatorname{diag}(3,0)$：Poisson 总跳数的方差率为三，净跳数是端点差。速率在 $(x,0)$ 处为 $x^2/6$，在第二坐标非零处为无穷。将第一方向的门槛取 $z=2$，得到 $\lim_{T\to\infty}T^{-1/2}\log P(N_T-3T\ge 2T^{3/4})=-2/3$。净跳数绝对值至多为一，所以超过等同尺度的正门槛最终不可能，概率为零。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

令 $y=\lambda+z$。对 Poisson 总跳数用正倾斜参数 $s$，Markov 界的最佳指数成本为 $\sup_{s\ge0}\{s y-\lambda(e^s-1)\}$，最优 $s=\log(y/\lambda)>0$。为见这是精确对数率，以 $k=\lceil yT\rceil$ 的单点概率作下界，用 $\log(k!)=k\log k-k+O(\log k)$ 可得到同一指数。因此固定偏差成本为
$$
 J(z)=(\lambda+z)\log(1+z/\lambda)-z .
$$
$J(0)=J'(0)=0$，而 $J''(z)=1/(\lambda+z)<1/\lambda$ 对 $z>0$，两次积分得 $J(z)<z^2/(2\lambda)$。另一方面，$\varepsilon_T=T^{-1/2}$ 会使 $b_T=1$，不是增长的指数速度；$Z_T$ 直接有中心极限下的正态非平凡尾，不能用（32.5）后的高速度集中论证替代。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

写有限成本向量为 $x=\Sigma^{1/2}y$，取 $y$ 在像空间内，故此表示唯一。成本为 $\|y\|^2/2$，线性约束为 $y^{\mathsf T}\Sigma^{1/2}u=z$。达到最小范数必须且只须 $y$ 与 $\Sigma^{1/2}u$ 同向，比例由约束确定。所求为
$$
 x_*=\frac{z\Sigma u}{u^{\mathsf T}\Sigma u},\qquad
 I(x_*)=\frac{z^2}{2u^{\mathsf T}\Sigma u}.
$$
数值例中分母为三，$x_*=(2,1,0)^{\mathsf T}$，代价 $3/2$。第三坐标分不到偏差，因为它不在像空间；前两项按各自方差率 $2:1$ 分摊。

</div>


## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

令 $u=T/2$。由（33.2），两个状态的分子分别是 $P_u(0,0)P_u(0,1)$ 与 $P_u(0,1)P_u(1,1)$。对称链有 $P_u(0,0)=P_u(1,1)$，两分子相等且两概率之和为一。因此各自概率均为 $1/2$，即使原链在时刻 $u$ 的无条件分布并不均匀。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

终点为零时 $h_t(0)=(1+e^{-4\tau})/2$、$h_t(1)=(1-e^{-4\tau})/2$。由（33.3）得到
$$
 q_{01}^{\rm br}=2\frac{1-e^{-4\tau}}{1+e^{-4\tau}},
 \qquad q_{10}^{\rm br}=2\frac{1+e^{-4\tau}}{1-e^{-4\tau}} .
$$
当 $\tau\to0$，前者与 $4\tau$ 渐近相等并趋零，后者与 $1/\tau$ 渐近相等并趋于无穷。这和终点为一的例题恰好交换两个方向。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

在（33.4）取 $m=0$，$(M^0)_{ij}=1_{\{i=j\}}$。所以若 $i=j$，概率为 $e^{-\omega T}/P_T(i,i)$；若 $i\ne j$，概率为零，因为没有任何时钟更新就不可能改变状态。$N=0$ 是没有任何实际跳转的充分条件，却非必要条件，因为某些时钟更新可能保持原状态。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

给定 $N=1$ 与不同端点，唯一一次离散更新必为 $i\to j$，所以也是实际跳转。时钟位置由（33.4）的条件时间生成法知在 $[0,T]$ 上均匀。但是若 $q_{ij}=0$，则 $M_{ij}=0$，不同端点不能只靠一次更新连起来，事件 $N=1,X_T=j$ 概率为零。此时不能报告在这一零概率条件事件上的实际跳转时间分布；仍需至少足够多的时钟更新才能连接两状态。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

对（33.5）分子中的 $b$ 求和得到 $(M^{m-l})_{aj}$，正好等于分母，故每行和为一。在给定可完成端点条件的当前状态下，下一状态只有当它在剩余 $m-l-1$ 步内有正概率到达 $j$ 时才会被选中（否则分子为零）。由归纳保持这种可达性，最后一次更新后剩余步数为零，此时 $(M^0)_{bj}>0$ 当且仅当 $b=j$，故必到指定终点。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

（34.1）中状态零的分子为 $\int_0^T P_t(0,0)P_{T-t}(0,1)\,dt$。把变量替换为 $T-t$，得到 $\int_0^T P_{T-t}(0,0)P_t(0,1)\,dt$。由于对称链 $P_{T-t}(0,0)=P_{T-t}(1,1)$，恰是状态一的分子。两分母相同，所以期望占用时间相等；又逐路径满足 $O_0+O_1=T$，故它们各为 $T/2$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

共同参数 $\lambda$ 同时改变 $q_{01}$ 和 $q_{10}$。将（34.4）两项相加，记 $N=N_{01}+N_{10}$，并利用 $O_0+O_1=T$，得
$$
 \frac{d}{d\lambda}\log P_T(0,0)=\frac{\mathbb EN}{\lambda}-T.
$$
而给定转移概率的直接导数为 $-2Te^{-2\lambda T}/(1+e^{-2\lambda T})$。整理得 $\mathbb EN=\lambda T(1-e^{-2\lambda T})/(1+e^{-2\lambda T})=\lambda T\tanh(\lambda T)$，期望小于原过程无条件跳数均值 $\lambda T$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

$P_T(0,1)=(1-e^{-2\lambda T})/2$，其对数导数为 $2Te^{-2\lambda T}/(1-e^{-2\lambda T})$。沿用上一题的共同速率得分，得到 $\mathbb EN=\lambda T\coth(\lambda T)$。又每条路径满足 $N_{01}-N_{10}=1$，所以两条件期望分别为 $(\lambda T\coth(\lambda T)+1)/2$ 和 $(\lambda T\coth(\lambda T)-1)/2$。这是由两个线性方程唯一确定的。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

自由更新时 $q_{12}^{\rm new}=2/5$、$q_{13}^{\rm new}=3/5$、$q_{11}^{\rm new}=-(2/5+3/5)=-1$。若约束两速率相同为 $q>0$，该行的期望完整目标变为 $(2+3)\log q-2\cdot5 q$，求导为 $5/q-10$，唯一最大值在 $q=1/2$。约束下两离开速率均为一半，对角率仍为负一。不能在有约束的参数空间中直接使用逐边自由更新。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

链式求导给 $\partial q_{ab}/\partial\beta_{ab}=q_{ab}$，故
$$
 \partial_{\beta_{ab}}\log P_T(i,j)
 =\mathbb E_{i,j}^T N_{ab}-q_{ab}\mathbb E_{i,j}^T O_a .
$$
在全部观测区间求和时有同样公式，其中条件期望必须按求导点的生成元计算。EM 的一次 M 步令 $q_{ab}^{\rm new}\overline O_a=\overline N_{ab}$，这些带横线的统计量却来自旧参数。它只是让旧条件目标在新参数下的自由边得分为零，不意味着新生成元下重新计算的桥期望仍满足相同等式；只有当更新达到固定点（内部正参数、自由允许边的条件下），才能据此推出观察似然在这些方向上的得分为零。

</div>


## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

平稳概率 $\pi_1=b/(a+b)$、$\pi_2=a/(a+b)$，满足 $\pi_1a=\pi_2b$，所以详细平衡成立，链必可逆。中心化空间一维，$L=-Q$ 在该空间的唯一特征值为 $a+b$，故 $L^{-1}f=f/(a+b)$。由（35.2），$\sigma_Q^2(f)=2\|f\|_\pi^2/(a+b)$；在两状态下不存在非零的反自伴随中心化旋转。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

$\sigma_Q^2(f)=2s\|f\|_\pi^2/(s^2+a^2)=2(3)(2)/(9+1)=6/5$；对称化方差 $2\|f\|^2_\pi/s=4/3$。二者比率 $(6/5)/(4/3)=9/10$，严格减少十分之一，与 $s^2/(s^2+a^2)$ 相同。这是在保持对称部分固定的情况下比较。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

若 $D=0$，则 $T=S-DS^{-1}D=S$，配方给上确界 $\langle f,S^{-1}f\rangle_\pi$，最优点 $u=S^{-1}f$。若 $DS^{-1}f=0$，此同一 $u$ 满足 $Tu=Su-DS^{-1}Du=f$，所以它也是非可逆变分问题唯一最优点，额外惩罚为零；两方差相等。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

对非零中心化 $f$，$h=S^{-1/2}f\ne0$。$I-K^2=I+K^*K$ 正定且有限维，所以其逆严格正定。由（35.3），$\sigma_Q^2(f)=2\langle h,(I-K^2)^{-1}h\rangle_\pi>0$。固定合法有限链的反对称部分是有限算子，逆因子的所有特征值仍严格正；可以减少方差，但不能把非零方向完全消掉。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

取 $D=\left(\begin{smallmatrix}0&-1&0\\1&0&0\\0&0&0\end{smallmatrix}\right)$，$S=I$，于是 $K=D$。等号条件是 $Df=0$，恰为 $f=(0,0,z)$，第三维不受环流作用。若前两维至少一项非零，它们在 $K^*K$ 特征值一的子空间上，按（35.3）方差严格下降。这个算子例用于检验条件，尚未声称该三维块一定来自某个具体合法链。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

$j=1,\omega=\pi/2$，所以 $s=2(1-0)=2$、$a=2$。余弦函数的均匀平方范数 $\|f\|_\pi^2=1/2$。由（36.5），长期方差为 $2s\|f\|^2/(s^2+\alpha^2a^2)=2/[4(1+\alpha^2)]$。三种参数依次给 $1/2,2/5,1/4$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$f$ 是 $j=n/2$ 模式，$\omega=\pi$，$s=2c,a=0$，平方范数一。方差为 $2s/s^2=1/c$，与 $\alpha$ 无关。沿两个方向跳一步都把交替符号变为其相反数，因此总跳转速率决定该模式的衰减，偏向不创造额外相位。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

对 $j=1$ 余弦，平方范数 $1/2$。对称链方差为 $1/s_1=1/[c(1-\cos(2\pi/n))]\sim n^2/(2c\pi^2)$。单向链方差为 $s_1/(s_1^2+a_1^2)=1/(2c)$，因为分母 $2c^2(1-\cos\omega_1)$。所以前者按 $n^2$ 增长，后者恒定，尽管（36.7）的平方范数衰减完全相同。比率等于 $\sin^2(\pi/n)$。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

最小正 $s_j$ 为 $1-\cos(2\pi/6)=1/2$。最坏 $L^2$ 收缩因子是 $e^{-t/2}$，由最低频模式达到。公式（36.7）中偏向只进入复相位，故将 $\alpha$ 从零变成一不改变此因子。这个结论本身不保证所有全变差混合曲线相同。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

按（36.2），方差表达式为 $2[1+2/(1+4\alpha^2)+3/(1+9\alpha^2)]$。$\alpha=0$ 时是十二；$\alpha=1$ 时为 $2(1+2/5+3/10)=17/5$；$\alpha=2$ 时为 $2(1+2/17+3/37)=1508/629$（约 $2.40$）。最后一个是抽象算子表达式的数值；若相应生成元有负非对角跳转率，则不是合法 Markov 链，不能把它报告成实际链的长期方差。公式的代数定义域与合法链的统计意义必须区分。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

三个概率比分别为 $7/6,1,1/2$，所以最大可拆质量 $s=1/2$，分离为 $1/2$。从原分布减掉 $s\pi$ 得未归一向量 $(1/3,1/6,0)$，再除以 $1-s$ 得 $(2/3,1/3,0)$。概率逐项之差为 $(1/12,0,-1/12)$，全变差是绝对差之和的一半，即 $1/12$。分离对第三个状态的相对缺口敏感，即使它本来只占总质量的六分之一。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

每步独立以概率 $r$ 刷新，刷新时另抽一个独立样本 $\pi$。第一次刷新 $T$ 只由这些开关决定，而 $X_T$ 由当步抽样决定，故（37.1）成立。在 $t$ 步内没有刷新时仍在 $x$；有刷新时末次刷新位置的样本服从 $\pi$。因此 $\mu_t=(1-r)^t\delta_x+[1-(1-r)^t]\pi$。任意 $y\ne x$ 的概率比达最小，分离为 $(1-r)^t=\mathbb P(T>t)$，所以最短尾。总变差为 $(1-r)^t\|\delta_x-\pi\|_{\rm TV}=(1-r)^t(1-\pi(x))$；两距离之比恒为 $1-\pi(x)$。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

平稳分布是 $(2/3,1/3)$，$\lambda=1/4$。第 1 步到达 1 后必停；若仍为 0，以 $b/(1-a)=(1/2)/(3/4)=2/3$ 的概率停。第 1 步总停概率为 $(1/4)+(3/4)(2/3)=3/4$，与分离尾 $1/4$ 一致。第 2 步的停止质量为 $(1/4)(3/4)$，其中 $2/3$ 位于状态 0，故联合概率是 $1/8$。几何尾之和为 $1/(1-\lambda)=4/3$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

对任意 $t\ge k$，事件 $\{T+k=t\}$ 就是 $\{T=t-k\}$。该事件下当时的样本已按 $\pi$ 分布，再走 $k$ 步的条件状态律为 $\pi P^k=\pi$。所以联合质量是 $\mathbb P(T+k=t)\pi(y)$；$t<k$ 时联合质量为零。$T+k$ 仍是停止时间，也几乎处处有限，返回的是 $X_{T+k}$ 而非一个事后挑选的状态。尾的差为 $\mathbb P(t-k<T\le t)$；此项为正便严格增大。例如取具有正停时概率的最小整数 $t$，此差一定为正。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

从确定点出发，任一步仍是另一确定点，至少一个状态概率为零，分离恒为 1。命题 37.2 要求任意强平稳时间的尾恒不小于 1，这与几乎处处有限矛盾。从 $\pi$ 出发则每步仍为 $\pi$，分离恒为 0，$T=0$ 已经强平稳。问题以给定起始律为准；同一条链虽然有正平稳分布，却不必从每种起点收敛到它。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

递推权为 $(1,1/2,1/2)$，所以 $\pi=(1/2,1/4,1/4)$，$H_0=1/2,H_1=3/4,H_2=1$。第 0 行的上行概率是 $(3/4)/(1/2)\cdot(1/2)=3/4$。第 1 行的下行、留位、上行分别是 $1/6,1/2,1/3$。因此
$$
 P^*=\begin{pmatrix}1/4&3/4&0\\ 1/6&1/2&1/3\\0&0&1\end{pmatrix}.
$$
左侧 $(\Lambda P)(0,0)=P(0,0)=3/4$。右侧的第 0 行是 $\Lambda(0,\cdot)$ 与 $\Lambda(1,\cdot)$ 的混合，在 0 处为 $(1/4)\cdot1+(3/4)\cdot[(1/2)/(3/4)]=3/4$，一致。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

最早要两步才可吸收；恰两步须走 $0\to1\to2$，其对偶概率 $(1/2)(3/8)=3/16$。原链两步到 2 只能走同一路线，概率 $(1/4)^2=1/16$。由 2 是最小比状态，且 $\pi_2=1/3$，分离为 $1-(1/16)/(1/3)=13/16$，恰等于未吸收的尾。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

原链平稳律为 $(5/7,2/7)$。于是上行对偶概率为 $1/(5/7)\cdot(1/2)=7/10$，第 0 行为 $(3/10,7/10)$，第 1 行为 $(0,1)$。吸收时间是成功率 $7/10$ 的几何随机量，均值为 $10/7$。原链行和均为 1，迹为 $(4/5)+(1/2)=13/10$，非平稳特征值为 $3/10$。式（38.7）给 $(7/10)z/[1-(3/10)z]$，等于该几何分布的生成函数。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

每个相邻边界都有 $p_i+q_{i+1}=1$，条件成立。平稳律均匀，第 0 行必上行，第 1 行以 $1/4$ 下返、$3/4$ 上行吸收，故 $A=\left(\begin{smallmatrix}0&1\\1/4&0\end{smallmatrix}\right)$，特征值为 $1/2,-1/2$。生成函数为
$$
 \frac{(3/4)z^2}{1-z^2/4}
 =\sum_{k\ge1}\frac34\left(\frac14\right)^{k-1}z^{2k}.
$$
每从 0 到 1 再决策一次正好花两步，以 $3/4$ 吸收，否则返回 0。故在奇数步的质量为零，偶数步质量恰是展开式；负谱因子本身不是分布，但与正谱因子相乘后得到了此偶数步分布。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

单个几何等待 $G$ 的生成函数是 $g(z)=(1-\lambda)z/(1-\lambda z)$。在 $z=1$ 有 $\mathbb E G=g'(1)=1/(1-\lambda)$，$\mathbb E[G(G-1)]=g''(1)=2\lambda/(1-\lambda)^2$；将两式合并得 $\operatorname{Var}(G)=\lambda/(1-\lambda)^2$，当 $\lambda=0$ 时也给确定一步的零方差。独立等待的方差可相加，故 $\operatorname{Var}(\tau)=\sum_{j=1}^m\lambda_j/(1-\lambda_j)^2$。代本例 $\{1/4,3/4\}$，得 $4/9+12=112/9$。

</div>


## 第三十九章　有限链的熵耗散与张量化

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

零均值二值方向的生成元特征值为 $-2\lambda$，故 $f_t=(1+h_t,1-h_t)$，其中 $h_t=he^{-2\lambda t}$。熵对 $h_t$ 的导数为 $\tfrac12\log[(1+h_t)/(1-h_t)]$，乘上 $h_t'=-2\lambda h_t$ 得时间导数 $-\lambda h_t\log[(1+h_t)/(1-h_t)]$。按（39.1）相应的能量系数是 $\lambda/2$ 乘 $2h_t$ 与这个对数差，恰为导数的负值。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

逐点 $f\log f\le f(f-1)$，而 $\pi(f)=1$，所以 $\pi[f(f-1)]=\pi(f^2)-1=\pi[(f-1)^2]$。这个关系只比较当下的两个量，不把它们的导数变成相同；熵导数用 $\mathcal E(f,\log f)$，平方误差导数用 $2\mathcal E(f,f)$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

$\pi(gh)=1$，且 $gh\log(gh)=h g\log g+g h\log h$。独立性让两项期望等于各自的边际熵，所以总熵相加。固定 $y$ 时，第一坐标的条件熵是 $h(y)\operatorname{Ent}_{\pi_x}(g)$，因为熵对非负的常数倍是一次齐次；其平均为第一边际熵，另一项相同。因此（39.6）在这样的密度上取等。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

均匀点初态的熵为 $\log(4^d)=d\log4$。乘积刷新给 $\rho\ge\alpha$ 的可用界，因此总变差至多 $\sqrt{d\log4/2}\,e^{-\alpha t/2}$。令这个上界不超过 $\epsilon$，得充分时间 $t\ge\max\{0,\alpha^{-1}\log[d\log4/(2\epsilon^2)]\}$。这是通过熵得到的保证，不声称是精确的混合时间。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

由 $\pi(g)=0$，泰勒展开给 $\operatorname{Ent}_\pi(f)=\varepsilon^2\pi(g^2)/2+O(\varepsilon^3)$；在 $\mathcal E(f,\log f)$ 中，边差第一项为 $\varepsilon$ 乘以 $g$ 的边差，第二项也同样至一阶，故为 $\varepsilon^2\mathcal E(g,g)+O(\varepsilon^3)$。除以 $\varepsilon^2$ 再趋零得 $\rho\,\pi(g^2)\le2\mathcal E(g,g)$。对所有允许的 $g$ 取比值的下确界，即得两倍谱隙上界。

</div>

## 第四十章　平方熵不等式与超收缩

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

此时 $q(t)=1+e^t$，要 $q(t)\ge4$，按该曲线需 $t\ge\log3$。对于平稳概率测度，四阶范数不超过任何更高的 $q(t)$ 阶范数，所以在所有后续时刻也由（40.2）给 $\|P_tf\|_{4,\pi}\le\|f\|_{2,\pi}$。这里的最短是指该曲线给的保证。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

在 $q=4$ 时，右减左为
$$
 (b-a)^2\left[\tfrac43(a^2+ab+b^2)-(a+b)^2\right]=(b-a)^4/3.
$$
故非负，且恰在 $a=b$ 时为零。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

零均值函数在二值刷新下满足 $P_t h=e^{-\alpha t}h$。对固定阶数 $r>1$，由于线性项的期望为零，有
$$
  \log\|1+\varepsilon h\|_{r,\pi}
     =\frac{r-1}{2}\varepsilon^2\pi(h^2)+O(\varepsilon^3).
$$
左边的半群范数展开只须把 $\varepsilon$ 换成 $\varepsilon e^{-\alpha t}$、$r$ 换成 $q$。比二次项，得 $(q-1)e^{-2\alpha t}\le p-1$。所以两点常数所给的曲线在这些扰动上已经达到极限，不能统一提速。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

若 $b\ge a$，则 $4(\sqrt b-\sqrt a)^2=(\int_a^b s^{-1/2}\,ds)^2\le(b-a)\int_a^b s^{-1}\,ds=(b-a)(\log b-\log a)$。交换端点亦成立。其能量比较给 $\rho=2/C=2\alpha$ 可用。二值刷新在零均值方向的谱隙为 $\alpha$，练习 39.5 表明 $\rho\le2\alpha$，故不能统一提高。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

由平稳起步和条件期望，联合概率是 $\pi(1_A P_t1_B)$。Hölder 取指数 $4/3$ 与 $4$，再用超收缩，
$$
 \pi(1_A P_t1_B)\le\|1_A\|_{4/3,\pi}\|P_t1_B\|_{4,\pi}
 \le\pi(A)^{3/4}\|1_B\|_{2,\pi}
 =\pi(A)^{3/4}\pi(B)^{1/2}.
$$
上界对任意事件成立，不需要假设这两个时刻已经独立。

</div>


## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

$b_t(x)=-x/(v_0+t)$，$\nabla^2\log p_t(x)=-I_d/(v_0+t)$。故较早位置的条件均值为 $(1-h/(v_0+t))x$，条件协方差为 $(h-h^2/(v_0+t))I_d$。这个例子本身联合高斯，所以这两个矩还确定了完整的一步条件分布。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

协方差非负给 $hI+h^2\nabla^2\log p_t(x)\succeq0$，故对每个 $0<h<t$ 都有 $\nabla^2\log p_t(x)\succeq-I/h$。令 $h\uparrow t$ 得所要求的界。推导只对 $t-h>0$ 的密度使用卷积求导，所以 $\mu_0$ 不必自身有密度。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

中间状态记为 $y$，最终较早状态为 $z$。相乘得
$p_{t-h}(y)\varphi_h(x-y)/p_t(x)$ 乘以
$p_{t-h-k}(z)\varphi_k(y-z)/p_{t-h}(y)$。
$p_{t-h}(y)$ 抵消后，对 $y$ 积分只剩高斯卷积 $\varphi_{h+k}(x-z)$；因此结果为 $p_{t-h-k}(z)\varphi_{h+k}(x-z)/p_t(x)$。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

精确步中分子的变化到一阶是 $h[\Delta(fp_t)-f\Delta p_t]/2$。第二项来自以较早的边际 $p_{t-h}=p_t-(h/2)\Delta p_t+o(h)$ 为输入，它恰好抵消了产品展开中的 $f\Delta p_t$，因此除以 $p_t$ 剩下 $\Delta f/2+(\nabla\log p_t)\cdot\nabla f$。若忘记边际随时变化，就会错误地多出一个零阶项。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

记 $b=(\log p_t)'(x)$、$c=(\log p_t)''(x)$。条件平方均值等于方差加均值平方，即 $h+h^2c+(x+hb)^2$。减去 $x^2$ 除 $h$，再令 $h\downarrow0$，得 $1+2xb$。它与生成元形式作用于平方所得的表达一致，但这里不借助紧支撑函数的鞅命题。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

$v_0+t=4$，较早时刻的无条件方差是 3。精确条件均值 $(1-1/4)x=3x/4$，方差 $1(1-1/4)=3/4$。Euler 也给均值 $3x/4$，却加入方差为 1 的噪声，所以多报 $1/4$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

在 $x=0$ 时，两个初值符号等权、条件均值为零。真方差为 $h(1-h/t)+(ha/t)^2$。它与 Euler 方差 $h$ 之差是 $h^2(a^2-t)/t^2$，因此当且仅当 $a^2>t$ 时，真方差比 $h$ 大。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

在共同耦合中 $X_t=X_0+W_t$，布朗连续性给 $X_t\to X_0$ 几乎必然，所以边际弱收敛。对每个正 $t$，密度 $p_t$ 给 $\{-a,a\}$ 的质量为零，而初始律给 1，因此总变差为 1。弱收敛只测试有界连续函数，不要求这类离散支持集合的概率收敛。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

精确反向转移的串接给定同一个较晚状态，从而输出 $X_0\mid X_T=x$。其正符号后验概率为 $\frac{\exp(2ax/T)}{1+\exp(2ax/T)}$，当 $x>0$ 时严格大于 $1/2$。只有分别按原来 $p_T$ 去平均这些后验，才恢复等权初始律。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

真分布为 $\tfrac12\mathcal N(-1,1/2)+\tfrac12\mathcal N(1,1/2)$：每个符号的桥均值为 $\pm1$，桥方差 $1/2$，且零读数下符号权重相等。Euler 在零处漂移为零，得到 $\mathcal N(0,1)$。譬如真分布的二阶矩为 $1/2+1=3/2$，Euler 的二阶矩是 1，所以它们不等。

</div>


## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

各状态概率为 $1/3$。每对相邻状态的顺逆流分别是 1 和 $1/3$，贡献 $(2/3)\log3$，三对加为 $2\log3$。整环的总顺、逆跳率分别是 3、1，每跳对应 $+\log3,-\log3$，按实际总跳率加权也得到 $2\log3$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

平稳方程 $\pi_0\cdot2=\pi_1\cdot5$ 给 $\pi=(5/7,2/7)$。只看跳率的项为 $\log(2/5)$，初末贡献 $\log(5/2)$，相加为零。它就是一条详细平衡链，不能仅据单向原始跳率较小来判断倒放。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

从某个给定状态出发、在 $[0,T]$ 恰好顺时针跳一次且无其他跳转的事件，正放概率为 $(1/3)Te^{-T}>0$。其反序记录要求一次逆时针跳转，而这个率为零。所以正放律对倒放律不绝对连续，相对熵为 $+\infty$，有限对数密度的公式不能使用。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

详细平衡时每条边 $A_{ij}=0$，故 $\Sigma_T=0$、所问概率为 0。一般取 $B=[s,\infty)$ 得 $P_T(\Sigma_T\le-s)=\mathbb E[e^{-\Sigma_T}\mathbf1_{\{\Sigma_T\ge s\}}]\le e^{-s}P_T(\Sigma_T\ge s)$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

设 $R=dP_T/dP_T^\leftarrow$，观测映射为 $Y=(X_0,X_T)$。由测试函数积分，$Y$ 的正放、倒放密度比是 $R_Y=\mathbb E_{P_T^\leftarrow}(R\mid Y)$。由 $x\log x$ 凸，$\mathbb E_{P_T^\leftarrow}[R_Y\log R_Y]\le\mathbb E_{P_T^\leftarrow}[R\log R]$，恰为两个相对熵的比较。丢掉中间信息不能凭空增加两律的可区分程度。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

$K_0=Q$ 是正向生成元，$K_1=\Pi^{-1}Q^{\mathsf T}\Pi$ 是平稳反向生成元。两者均由 $\mathbf1$ 给特征值 0，最大实部也是 0，故 $\psi(0)=\psi(1)=0$。一般 $\lambda$ 时，部分跳率被指数乘子改变，但对角仍为原退出率，因而不是一般的概率生成元。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

$a=\log4$，故 $\psi(1/2)=4(1/2-1)+1(2-1)=-1$。Poisson 计数模型的指数矩正好为 $e^{T\psi(1/2)}=e^{-T}$，不是只有渐近等价；在 $\Sigma_T\le0$ 的事件上 $e^{-\Sigma_T/2}\ge1$，得到相应上界。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

$j=p-q$ 时，根号为 $p+q$，对数内比值为 1，所以 $I(p-q)=0$。$j=0$ 时只留下 $p+q-2\sqrt{pq}=(\sqrt p-\sqrt q)^2$。通常的电流是 $p-q$，因为方向计数除以 $T$ 依概率趋于各自的速率。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

写 $r_j=(j+\sqrt{j^2+4pq})/(2p)$，则 $r_jr_{-j}=q/p$。$I(j)$ 和 $I(-j)$ 的常数项与根号项相消，余下 $j\log r_j+j\log r_{-j}=j\log(q/p)$。当 $p=q$，代价函数关于 0 对称。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

主特征值简单，因而在零点附近可以微分地选取主右向量（例如归一化 $\pi r_\lambda=1$）。在零点求导并左乘 $\pi$，利用 $\pi Q=0$、$\pi\mathbf1=1$ 与 $\psi(0)=0$，得到 $\psi'(0)=\pi K'_0\mathbf1$。非对角导数 $-q_{ij}A_{ij}$、对角导数为零，故结果是 $-\sum_{(i,j):q_{ij}>0}\pi_iq_{ij}A_{ij}$，即上一章产生率的负数。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

有 $e_n=(1-1/n)e_{n-1}-\xi_n/(\lambda n)$，乘 $n$ 后得到 $ne_n=(n-1)e_{n-1}-\xi_n/\lambda$。对 $n$ 望远镜求和，第一步的初值系数为零，得到所求。独立噪声的平均方差为 $\tau^2/(\lambda^2 n)$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

三种 $b$ 分别为 $2,1/2,1/4$。第一种乘 $\sqrt n$ 后趋 $N(0,1/3)$；第二种乘 $\sqrt{n/\log n}$ 后趋 $N(0,1/16)$。第三种乘 $n^{1/4}$ 后趋向 $C_{1/4}(e_{n_0}-(1/8)\sum_{j>n_0}\xi_j/(jR_j))$，收敛几乎必然且于 $L^2$，并不必为正态。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

由（45.1），$\operatorname{Var}(\sqrt n\,e_n)=nR_n^2 a^2\tau^2\sum_{j\le n}(jR_j)^{-2}\sim a^2\tau^2\log n$。仅方差发散本身不排除紧性，但定理给 $\sqrt{n/\log n}\,e_n$ 趋非退化正态。对固定 $K$，事件 $|\sqrt n\,e_n|\le K$ 等于该归一化值落在长度 $2K/\sqrt{\log n}$ 的区间；用任意固定小区间压住它并让区间缩小，概率趋零，所以不紧。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

噪声中心化，故（45.1）取期望是 $R_ne_{n_0}$。乘 $\sqrt n$ 得渐近主项 $C_b e_{n_0}n^{1/2-b}$。$b>1/2$ 时趋零；$b=1/2$ 时趋 $C_b e_{n_0}$；$b<1/2$ 且初值误差非零时，按其符号发散（若初值误差为零则恒为零）。临界的正确尺度还要除以 $\sqrt{\log n}$，它把此确定项继续压到零。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

方差递推 $v_n=(1-g\lambda)^2v_{n-1}+g^2\tau^2$，由于 $|1-g\lambda|<1$ 得极限 $g^2\tau^2/[1-(1-g\lambda)^2]=g\tau^2/[\lambda(2-g\lambda)]$。固定正步长每次都注入同一尺度的噪声，故平稳散布非零；倒数步长注入的噪声越来越小，误差的方差也会趋零。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

将第一和按 $e_0,\ldots,e_{n-1}$ 重新编号，第二和按 $e_1,\ldots,e_n$ 编号，逐项相减后首末只各出现一次，中间系数为 $w_{j+1}-w_j$。每一步原漂移等于 $-\gamma_j H e_{j-1}$，故乘 $\gamma_j^{-1}$ 消去变化的步长，漂移之和变成 $-H\sum e_{j-1}$。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

$H^{-1}=\operatorname{diag}(1/2,1/3)$，两边乘后得到
$\begin{pmatrix}1&1/6\\1/6&1\end{pmatrix}$。
坐标噪声相关性在逆斜率变换后并未消失；只算对角会错过联合极限的非零交叉项。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

最大绝对系数至多 $(\sum_{j\le n-1}1/j)/(\lambda\sqrt n)=O(\log n/\sqrt n)\to0$。例 46.3 计算的平方系数和趋 $2/\lambda^2$；独立噪声有有限二阶矩，因此 Lindeberg 条件成立，极限为 $N(0,2\tau^2/\lambda^2)$。初值 $e_0/n$ 归一化后可忽略。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

归一化后的边界项为 $O(n^{(\alpha-1)/2})$，所以 $\alpha=0.6$ 时是 $O(n^{-0.2})$，$\alpha=0.9$ 时是 $O(n^{-0.05})$。这是渐近上界，不是有限样本的实际偏差或方差排序；未给出的常数、初值及噪声大小都可以改变有限样本比较。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

最后一步在 $a\lambda>1/2$ 时的方差是 $a^2\tau^2/(2a\lambda-1)$；平均的标量极限方差为 $\tau^2/\lambda^2$。两者之差为
$\frac{\tau^2}{\lambda^2}\frac{(a\lambda-1)^2}{2a\lambda-1}\ge0$，
等号要求 $a=1/\lambda$。平均结论在本章慢于倒数衰减的线性模型下对任何 $a>0$ 成立；它并未让倒数步长的最后一步自动脱离调参。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**解 47.1。** 两行对角元为 $17/20$，非对角元为 $3/20$。最大全交叉比为 $(17/3)^2$，故 $\Delta=2\log(17/3)$、$c=7/10$。第一次状态的坐标除以第二个状态的坐标是赔率；乘似然之后，该赔率添上乘数 $1/100$，即对数赔率减去 $\log100$。两个分布都减去同一个量，对数赔率差的绝对值不变，正是两状态射影距离不变。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**解 47.2。** 上界为 $(3-1)/(3+1)=1/2$。在权重为 $1,9$ 的两点分别分配概率 $3/4,1/4$，使 $\bar r=3$。加权归一后成为 $(1/4,3/4)$；两点的绝对差之和为 $1$，故恰好取到 $1/2$。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**解 47.3。** 共同支撑上的比值为 $3,1/3$，距离为 $\log9$；全变差等于 $1/2$，恰为 $\tanh(\log9/4)$。乘以 $g$ 并归一后两分布都在第一点取一；第三点原来就是零，虽有正似然也不会恢复质量。两个距离都变成零。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**解 47.4。** 取恒等转移和非零的共同状态似然，两种点质量先验在每步之后仍是原来的点质量，全变差一直为一。取两行为 $(1/2,1/2),(0,1)$ 的转移矩阵，仍用无信息读数。任一先验的第一坐标一步减半，第二坐标由归一补足；在两先验之间，第一坐标差的绝对值正是全变差，经过 $t$ 步成了初始差的 $2^{-t}$ 倍。因此这个带零转移的例子仍能忘却初值，且不能从它推出任意读数下都收缩的结论。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**解 47.5。** 线性上界为 $\log9/(4\cdot 2^{t-1})$。在 $t=6$ 为约 $0.01717$，小于 $0.02$；在 $t=5$ 为约 $0.03433$，不能给同样的保证。上界随 $t$ 单调下降，故按这个线性界，第六步是最早保证时刻。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**解 48.1。** 对数似然比绝对值至多 $2(1-2^{-T})\log9$；指数化，下界是 $81^{-(1-2^{-T})}$，上界是 $81^{1-2^{-T}}$。对任意 $T$ 可以统一用 $1/81$ 与 $81$ 作为上下界。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**解 48.2。** 两个指数都是 $2$，故射影界为 $2(3/5)^2\log16=(18/25)\log16$，全变差不超过 $\tanh((9/50)\log16)$。延长窗口后两个指数都加三，新的射影界乘以 $(3/5)^3=27/125$。全变差的双曲正切界不必按同一个比例缩放。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**解 48.3。** $d_0=0$，每步局部项至多 $2(0.005+0.01)=0.03$。几何和给 $d_t\le 0.03/(1-0.8)=0.15$；全变差由 $d_t/4$ 控制，因此任一事件的概率差至多 $0.0375$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**解 48.4。** 从两个当前状态出发生成下一读数的似然分别为 $0.8\cdot0.1+0.2\cdot0.9=0.26$ 与 $0.3\cdot0.1+0.7\cdot0.9=0.66$。与当前滤波逐坐标相乘，得到未归一化质量 $(0.156,0.264)$；两者之和 $0.42$ 是预测似然。归一得到 $(13/35,22/35)$。也可以先预测下一状态分布 $(0.6,0.4)$（这一例恰巧未变），再对观测似然取均值，得到同一个 $0.42$。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**解 48.5。** 每一步观测只给预测分布的所有坐标乘同一个数，归一后就消失了。因此两滤波都是同一个马尔可夫预测。给定任何隐路径，记录的条件概率按独立观测相乘，分别为 $(1/3)^T$ 与 $(1/2)^T$；它们不依赖路径，求和后也是边际概率。第二模型相对第一模型的似然比为 $(3/2)^T$，随 $T$ 无界。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**解 49.1。** 记 $u=1-r$。从零出发，下次出现零恰在第一次清仓时，包括第一步清仓。因此 $\mathbb P_0(\tau_0^+=k)=u^{k-1}r$，$k\ge1$，尾概率求和给 $\mathbb E_0\tau_0^+=1/r$。一轮中时刻 $i$ 若尚未清仓，就恰好在状态 $i$，其它时刻见不到 $i$。故 $\mu_0(i)=u^i$，$\pi(i)=r u^i$。每个状态都能清仓到零，零又能经连续增加到任意状态，所以链不可约。一步之后，零处的质量为 $r\sum_{i\ge0}\pi(i)=r$；任一 $i\ge1$ 处的质量来自 $i-1$ 增加一，为 $u\pi(i-1)=r u^i$。这也直接检验了平稳性。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**解 49.2。** 可先生成原链，再在每次执行原来的一步前等待。当前状态为 $i$ 时，每次尝试以概率 $2^{-i}$ 成功，成功时才执行原转移，等待步数服从取值于正整数的几何分布。每一步的等待都几乎必然有限，取可数交可知原链的每一步最终都会执行。原链几乎必然无限次访问零，改后链也如此；执行转移的概率处处为正，故新链仍不可约。

记新矩阵为 $\widetilde P$。对相邻状态，
$$
\widetilde P(i,i+1)=2^{-i}/3
=2^{-(i+1)}(2/3)=\widetilde P(i+1,i).
$$
故每对状态对计数测度的正反流量相等，对一个固定状态求和得不变测度 $w(i)=1$。其总质量无穷；由定理 49.3，逐点有限的非负不变测度都与它成比例，无法得到平稳概率。这条链由正常返变为零常返。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**解 49.3。** 设 $q=1-p$。由例题 49.5，到达零的概率为 $(q/p)^i$，在 $i=0$ 时这个式子等于一。首次到达算一次访问，此后每次从零开始成功回返的概率为 $f_0=2q$。逐次使用停止时刻的重启性质，得到
$$
\mathbb P_i(N\ge k)=(q/p)^i(2q)^{k-1}\qquad(k\ge1).
$$
对 $k$ 求和，$\mathbb E_iN=(q/p)^i/(1-2q)$。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**解 49.4。** 从 $i>0$ 出发，到达零前的转移与 $p=q=1/2$ 的反射链相同。对 $L>i$，例题中的首步方程给出 $\mathbb P_i(\tau_0<\tau_L)=1-i/L$，送 $L$ 到无穷得到 $\mathbb P_i(\tau_0<\infty)=1$。从负整数出发，映射 $i\mapsto -i$ 把路径律变成从正整数出发的律，故结果相同。从零一步到 $1$ 或 $-1$，所以状态 $0$ 为常返态。不可约性给所有状态常返。每个整数从相邻两点各收到 $1/2$ 的计数测度质量，故计数测度不变。由定理 49.3，它的任意非零倍数都无法归一为概率，因此所有状态都是零常返态。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**解 49.5。** $\delta_b$ 平稳，因为 $b$ 吸收。若还有一个平稳概率在非负整数分支给了正质量，那么将其在该分支的限制归一，便得到该分支原有不可约链的平稳概率；两个分支间无转移，保证限制仍不变。例题 49.5 证明原分支瞬时，推论 49.4 排除了这样的概率。因此 $\delta_b$ 是唯一的平稳概率。增加 $b$ 不改变从零出发的任何路径，零仍以概率 $2(1-p)<1$ 回返。这里不可约性失效，平稳概率只看见吸收分支。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**解 50.1。** 一步把每个状态的质量完整搬到下一格，所以平稳要求三格质量相等，各为 $1/3$。从任意格出发只能在 $3$ 的正整数倍时回到原格，周期为 $3$。一轮各见 $0,1,2$ 一次，时间平均为 $(0^2+1^2+2^2)/3=5/3$；不完整一轮至多两项，除以总时间便消失。第 $n$ 步的分布是 $\delta_{n\bmod 3}$。取事件为这个单点得到概率差 $2/3$；对任一事件，若包含当前点则差至多 $1-1/3$，若不含当前点则差至多其余两点的质量 $2/3$。所以全变差等于 $2/3$。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**解 50.2。** 对 $0\le j<n$，末状态为 $j$ 恰当且仅当第 $n-j$ 步清仓，且后 $j$ 步都未清仓，概率为 $ru^j$。若从未清仓，概率为 $u^n$，末状态为 $n$；没有质量落在 $n$ 以上。平稳质量为 $\pi(j)=ru^j$。两概率在 $j<n$ 上相同，时刻 $n$ 的分布在状态 $n$ 的多余质量为 $u^n-ru^n=u^{n+1}$，与它在 $\{n+1,n+2,\ldots\}$ 缺少的平稳质量相等。对任意集合，概率差的绝对值至多 $u^{n+1}$，且单点 $\{n\}$ 达到，故这就是全变差。两条链共用每步的清仓决定，一旦清仓就同时归零，随后相同。取第二条的初态服从 $\pi$，则对任意第一条初态，时刻 $n$ 不同的概率至多 $u^n$，由指示量之差得同样的全变差上界。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**解 50.3。** 每个初始分布都适用定理 50.1。若 $bu<1$，有 $\sum_i\pi(i)f(i)=r\sum_{i\ge0}(bu)^i=r/(1-bu)$，时间平均几乎必然趋于此值。若 $bu=1$，求和的项均为 $r>0$；若 $bu>1$，这些项逐渐增大。两种情形的平稳期望都无穷。对每个正整数 $M$，有界报酬 $f_M(i)=\min\{b^i,M\}$ 的时间平均几乎必然趋于 $\sum_i\pi(i)f_M(i)$。在这些概率一事件的可数交上，原时间平均的下极限不小于每个截断期望。由单调收敛，截断期望趋于无穷，故原时间平均趋于 $+\infty$。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**解 50.4。** 设状态为 $(i,j)\in\mathbb Z/2\mathbb Z\times\mathbb Z/m\mathbb Z$，$n$ 步后状态为 $(i+n,j+n)$，分别取模。第一次回到初始状态对的正步数是 $\operatorname{lcm}(2,m)$，因为 $n$ 同时是 $2$ 和 $m$ 的倍数正是回返条件。在此之前访问了同样多的互不相同的点；任意两个不同步数若到达同一个点，其差也必须是 $2$ 和 $m$ 的共同倍数。因此每条轨道遍历全部 $2m$ 个状态当且仅当 $m$ 为奇数。这时乘积链不可约，周期是 $2m$。若 $m$ 为偶数，轨道只含 $m$ 个状态，不能到达另一条轨道。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**解 50.5。** 取 $B_M=\{0,1,\ldots,M\}$。链零常返，故在定理 50.1 给出的概率一事件上，每个 $\widehat\nu_n(B_M)$ 都趋于零。固定这事件中的一条路径，任取概率 $\nu$。对任意 $\varepsilon>0$，可选 $M$ 使 $\nu(B_M)>1-\varepsilon$，因为 $B_M$ 递增穷尽全空间。测试事件 $B_M$ 给 $\liminf_n\|\widehat\nu_n-\nu\|_{\mathrm{TV}}\ge 1-\varepsilon$，任取 $\varepsilon$ 且距离至多为一，得所求极限。同一个路径事件适用于所有 $\nu$，因为构造它时只取了固定集合序列对应的可数交。由定理 50.6，每个 $(\delta_0P^n)(B_M)$ 也趋于零；同样选择事件 $B_M$，全变差趋于一。链几乎必然无限多次回到零，但平均回返间隔为无穷，故回返次数相对经过的时间呈次线性增长。很晚的指定时刻见到零的概率可以趋于零，即使零仍在随机选出的时刻不断出现。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**解 51.1。** 定理中的级数是 $\sum_{k\ge1}k^{-\alpha}$。若 $\alpha\le0$，各项不小于一；若 $\alpha>0$，用积分比较知它恰在 $\alpha>1$ 时收敛。命题 51.2 因而给出：当 $\alpha>1$ 时几乎必然爆炸，$\alpha\le1$ 时几乎必然无爆炸。取 $\alpha=2$，单调收敛给
$$
\mathbb E_0\zeta=\sum_{k\ge1}k^{-2}\le 1+\int_1^\infty x^{-2}\,dx=2.
$$
在 $t=4$ 时，$\sum_jp_{0j}(4)=\mathbb P_0(\zeta>4)\le\mathbb E_0\zeta/4\le1/2$。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**解 51.2。** 嵌入跳链是练习 49.4 的简单对称游走，几乎必然访问零无穷次。给定一条这样的嵌入路径，其访问零的编号是固定的无限子序列。在这些编号处，由（51.1）选用的指数变量仍相互独立、参数为 $1$，因为整列指数变量独立于嵌入路径，且 $\lambda_0=1$。强大数定律使这些停留时间的和几乎必然无穷；对嵌入路径再求平均，得到 $\zeta=\infty$ 几乎必然。

另取 $V(i)=1+|i|$，有限子水平集只含有限多个整数。每行只有两个可能的跳转，故漂移的绝对收敛成立。$i\ne0$ 时，一次向外、向内对 $V$ 分别增加和减少一，两者速率相等，故 $(QV)(i)=0$。在零处两种跳转都使 $V$ 增加一，总速率为一，故 $(QV)(0)=1$。可取 $c=1$ 应用定理 51.4。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**解 51.3。** 取 $V(i)=i+1$。各行至多两个非零的跳转速率，故漂移可计算，且 $QV(i)=b-di^2$，在 $i=0$ 时该式给 $b$。由于 $V(i)\ge1$，有 $QV\le bV$。子水平集有限，故无爆炸。在（51.4）取 $i=0$、$R=m+1$、$c=b$，有 $F_R=\{0,\ldots,m-1\}$。跳转幅度为一，所以第一次离开它恰是第一次到达 $m$。于是目标概率至多 $\min\{1,e^{bt}/(m+1)\}$。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**解 51.4。** 令 $D$ 为独立的参数 $c$ 的指数时钟，新增吸收态记作 $z$。原过程若在状态 $i$ 等待，其状态时钟与条件尚未响铃的停止时钟相互独立，参数分别为 $\lambda_i,c$。下一实际跳变的等待是两钟的较小值，参数为 $\lambda_i+c$。停止钟先响时跳到 $z$；各原来的目的地仍以对应的率 $q_{ij}$ 竞争。因此在 $S$ 内保留所有非对角速率，新增 $q'_{iz}=c$，令 $q'_{ii}=-(\lambda_i+c)$，且 $z$ 的整行为零。这包括原来 $\lambda_i=0$ 的情形。若原核为 $P_t$，则改后的核在 $S$ 上为
$$
p'_{ij}(t)=\mathbb P_i(X_t=j,D>t)=e^{-ct}p_{ij}(t).
$$
原过程无爆炸，所以限制行和为 $e^{-ct}$，其损失正好等于 $\mathbb P(D\le t)$，即在观察时刻前主动响铃的概率。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**解 51.5。** 在 $F_R$ 内用原链的等待和目的地生成同一条路径；一旦抽到 $F_R$ 外的目的地，有限近似转到自己的吸收态。每个内部状态的总离开率因此不变，且去吸收态的率为原有的所有外出速率之和。这就实现了题设的有限近似。对 $j\in F_R$，有 $p^{[R]}_{ij}(t)=\mathbb P_i(X_t=j,\tau_R>t)$。与原概率之差为 $\mathbb P_i(X_t=j,\tau_R\le t)$，非负且至多 $\mathbb P_i(\tau_R\le t)$。应用（51.4）即得所需上界。任何 $R\ge V(i)e^{ct}/\varepsilon$ 都足够，且因 $\varepsilon<1$ 和 $c\ge0$ 自动有 $R>V(i)$。

</div>
