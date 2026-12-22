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
