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
