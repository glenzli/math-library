# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1**

常数 $2$ 对 $\mathcal F_0$ 可测且平方可积。$1+B_1$ 对 $\mathcal F_1$ 可测，又因为 $\mathbb E[B_1]=0$、$\mathbb E[B_1^2]=1$，所以
$$
\mathbb E[(1+B_1)^2]=1+2\mathbb E[B_1]+\mathbb E[B_1^2]=2.
$$
因此 $H$ 满足定义 1.3。按定义 1.4，并用 $B_0=0$ 几乎必然，有
$$
I_3(H)=2B_1+(1+B_1)(B_3-B_1).
$$
由定理 1.6，均值为零，方差为
$$
(1-0)\cdot 2^2+(3-1)\cdot 2=8.
$$
第一项 $2B_1$ 对 $\mathcal F_1$ 可测。第二项平方可积，因而可积；引理 1.2 给出 $\mathbb E[B_3-B_1\mid\mathcal F_1]=0$，所以取出因子 $1+B_1$ 后，第二项的条件期望为零。故
$$
\mathbb E[I_3(H)\mid\mathcal F_1]=2B_1.
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2**

$B_1$ 对 $\mathcal F_1$ 可测且平方可积。细化前按分割 $0<1<3$ 取和，得到 $I_3(H)=B_1(B_3-B_1)$。细化到 $0<1<2<3$ 后，$B_1$ 也对 $\mathcal F_2$ 可测，因此可以沿用同一权重。细化后的和为
$$
B_1(B_2-B_1)+B_1(B_3-B_2)=B_1(B_3-B_1),
$$
与命题 1.5 一致。

过程 $K$ 在最后一段用 $B_2$ 作权重；$B_2$ 对 $\mathcal F_2$ 可测且 $\mathbb E[B_2^2]=2$，故该权重符合定义 1.3。在同一细分割上相减，
$$
I_3(K)-I_3(H)=(B_2-B_1)(B_3-B_2).
$$
差过程仅在 $(2,3]$ 上有非零权重 $B_2-B_1$。由定理 1.6，
$$
\mathbb E[(I_3(K)-I_3(H))^2]
=(3-2)\mathbb E[(B_2-B_1)^2]=1.
$$
若两个积分几乎必然相等，这个平方期望就应为零。因此它们并非几乎必然相等。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3**

由 $B_0=0$ 几乎必然，$U=B_1$；第二项是 $V=\mathbf 1_{\{B_1>0\}}(B_2-B_1)$。$U$ 和 $V$ 都平方可积，故 $UV$ 可积。引理 1.2 给出 $\mathbb E[B_2-B_1\mid\mathcal F_1]=0$。指示函数对 $\mathcal F_1$ 可测，所以 $\mathbb E[V\mid\mathcal F_1]=0$。再利用 $U$ 对 $\mathcal F_1$ 可测，
$$
\mathbb E[UV]=\mathbb E[U\,\mathbb E[V\mid\mathcal F_1]]=0.
$$

但 $U,V$ 不独立。因为 $B_2-B_1$ 是非退化正态随机变量，它等于零的概率为零。所以在零概率事件之外，$V=0$ 恰好发生在 $U\le 0$ 时。由标准正态分布的对称性，
$$
\mathbb P(V=0)=\mathbb P(U>0)=\tfrac12,\qquad
\mathbb P(U>0,\ V=0)=0.
$$
最后一个概率不是前两个概率之积，因而不满足独立性。

两段权重分别是常数和左端可测的有界随机变量，故定理 1.6 适用。$U+V$ 的均值为零，且
$$
\operatorname{Var}(U+V)=1+\mathbb E[\mathbf 1_{\{B_1>0\}}^2]
=1+\tfrac12=\tfrac32.
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4**

记 $Y=I_T(H)$、$Z=I_T(K)$。由定理 1.6，两者均值为零且平方可积，因此 $\operatorname{Cov}(Y,Z)=\mathbb E[YZ]$。对 $2YZ=Y^2+Z^2-(Y-Z)^2$ 取期望，并分别应用定理 1.6 的两个等距公式，得到
$$
\begin{aligned}
2\operatorname{Cov}(Y,Z)
&=\mathbb E\!\left[\int_0^T
\bigl(H_t^2+K_t^2-(H_t-K_t)^2\bigr)\,dt\right]\\
&=2\mathbb E\!\left[\int_0^T H_tK_t\,dt\right].
\end{aligned}
$$
这里 $2|H_tK_t|\le H_t^2+K_t^2$，所以右端的时间积分可积。

若 $Y=Z$ 几乎必然，定理 1.6 给出 $\mathbb E[\int_0^T(H_t-K_t)^2\,dt]=0$。按命题 1.5 取共同细化，记其分点为 $u_0,\ldots,u_m$，记第 $j$ 段上 $H,K$ 的权重为 $a_j,b_j$。于是
$$
0=\sum_{j=0}^{m-1}(u_{j+1}-u_j)\mathbb E[(a_j-b_j)^2].
$$
每项非负，且每段长度严格为正，所以对每个 $j$，$\mathbb E[(a_j-b_j)^2]=0$，即 $a_j=b_j$ 几乎必然。把这些有限个例外事件并在一起，仍是零概率事件。在其外，每段的两个权重都相等；而 $H_0=K_0=0$。因此在同一个集合之外，所有时刻的值都相等。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5**

$B_1$ 服从标准正态分布。用其密度计算，
$$
\mathbb E[X]=\frac{1}{\sqrt{2\pi}}\int_{\mathbb R}e^{-x^2/4}\,dx<\infty,
\qquad
\mathbb E[X^2]=\frac{1}{\sqrt{2\pi}}\int_{\mathbb R}1\,dx=+\infty.
$$
令 $D=B_2-B_1$。引理 1.2 表明 $D$ 与 $\mathcal F_1$ 独立，而 $X$ 对 $\mathcal F_1$ 可测。先对 $X$ 和 $|D|$ 的有界截断用独立性，再用单调收敛，得
$$
\mathbb E[|W|]=\mathbb E[X]\mathbb E[|D|]<\infty,
$$
其中 $\mathbb E[|D|]\le (\mathbb E[D^2])^{1/2}=1$。既然乘积可积，就可在条件期望中取出 $X$。由引理 1.2，
$$
\mathbb E[W\mid\mathcal F_1]=X\,\mathbb E[D\mid\mathcal F_1]=0,
$$
所以 $\mathbb E[W]=0$。

但对每个正整数 $m$，
$$
\mathbb E[(X^2\wedge m)D^2]
=\mathbb E[X^2\wedge m]\mathbb E[D^2]
=\mathbb E[X^2\wedge m].
$$
令 $m$ 趋于无穷，由单调收敛，左端趋于 $\mathbb E[W^2]$，右端趋于 $\mathbb E[X^2]=+\infty$。这里左端可测性没有问题，缺少的是权重的平方可积性。因此虽能写出代数乘积 $W$，却不能把这次取和视为定义 1.4 中的简单过程积分。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 设 $h_1,\ldots,h_n$ 是分割的段长。因为 $\sum_i h_i=T$，展开平方得到
$$
\sum_{i=1}^n h_i^2=\frac{T^2}{n}+\sum_{i=1}^n\left(h_i-\frac{T}{n}\right)^2.
$$
由命题 2.4，均方误差是左边的两倍，所以至少为 $2T^2/n$。达到该下界当且仅当右边的每个平方都为零，也就是 $h_i=T/n$ 对每个 $i$ 都成立。以 $0$ 为起点，这些段长唯一确定了等分分割 $t_i=iT/n$。它确实达到最小值 $2T^2/n$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 设 $Z_j$ 为 $\rho$ 上第 $j$ 段的布朗增量，$J_i$ 为落在 $\pi$ 的第 $i$ 段内的那些细段的指标集。因为 $\rho$ 是确定分割，$Z_j$ 相互独立，均值为零，二阶矩为 $k_j$。粗段增量是 $\sum_{j\in J_i}Z_j$，故
$$
Q_\pi(B)-Q_\rho(B)
=\sum_i\left[\left(\sum_{j\in J_i}Z_j\right)^2-\sum_{j\in J_i}Z_j^2\right]
=2\sum_i\sum_{\substack{j<\ell\\j,\ell\in J_i}}Z_j Z_\ell .
$$
把最后一个和平方。来自两对不同指标的乘积里，至少有一个指标只出现一次。该指标的增量独立于其余因子且均值为零，因此该乘积的期望为零。来自同一对指标的项则有 $\mathbb E[Z_j^2 Z_\ell^2]=k_j k_\ell$。于是
$$
\mathbb E[(Q_\pi(B)-Q_\rho(B))^2]
=4\sum_i\sum_{\substack{j<\ell\\j,\ell\in J_i}}k_jk_\ell.
$$
对每个 $i$，有 $\sum_{j\in J_i}k_j=h_i$，所以相应的内和等于 $\tfrac12(h_i^2-\sum_{j\in J_i}k_j^2)$。各 $J_i$ 恰好把全部细段分组，代入即得所求公式。这里没有把 $Q_\pi(B)$ 和 $Q_\rho(B)$ 当作独立变量。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 记 $d_i=g(t_i)-g(t_{i-1})$。展开每一段的平方，得到
$$
Q_\pi(X)-Q_\pi(B)=2\sum_i d_i\Delta_i B+\sum_i d_i^2.
$$
第一项均值为零，第二项是确定数。各段布朗增量独立，二阶矩为 $h_i$，而 $d_i$ 是确定的。因此
$$
\mathbb E|Q_\pi(X)-Q_\pi(B)|^2
=4\sum_i d_i^2 h_i+\left(\sum_i d_i^2\right)^2.
$$
利用 $|d_i|\le Ch_i$，第一项至多为 $4C^2\sum_i h_i^3\le 4C^2T|\pi|^2$。由例 2.2，$\sum_i d_i^2\le C^2T|\pi|$，所以第二项至多为 $C^4T^2|\pi|^2$。这给出所求上界。

命题 2.4 保证 $Q_\pi(B)\in L^2$，而上式说明差也属于 $L^2$，因而 $Q_\pi(X)\in L^2$。沿任意网格趋零的分割序列，差的 $L^2$ 范数趋于零，且由命题 2.4，$Q_\pi(B)$ 在 $L^2$ 中趋于 $T$。用三角不等式并按定义 2.1，$X$ 在 $[0,T]$ 上的二次变差就是 $T$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 记带权平方和为 $A_\pi$，并写
$$
R_\pi=\sum_i f(t_{i-1})h_i,\qquad I=\int_0^T f(t)\,dt.
$$
由引理 2.3，$\mathbb E[A_\pi]=R_\pi$。中心化以后，各项 $f(t_{i-1})((\Delta_i B)^2-h_i)$ 仍相互独立且均值为零。用同一引理计算各项方差，得到
$$
\mathbb E|A_\pi-R_\pi|^2
=2\sum_i f(t_{i-1})^2 h_i^2
\le 2M^2 T|\pi|,\qquad M=\max_{0\le t\le T}|f(t)|.
$$
另一方面，$R_\pi$ 是左端黎曼和。设 $\omega_f(\delta)$ 为所有满足 $|t-s|\le\delta$ 的 $s,t\in[0,T]$ 上的 $|f(t)-f(s)|$ 的上确界。逐段把常值 $f(t_{i-1})$ 与 $f(t)$ 比较，得 $|R_\pi-I|\le T\omega_f(|\pi|)$。连续函数在闭区间上一致连续，所以该上界趋于零。由于 $\mathbb E[A_\pi-R_\pi]=0$，
$$
\mathbb E|A_\pi-I|^2=\mathbb E|A_\pi-R_\pi|^2+|R_\pi-I|^2.
$$
两项都趋于零，所求的均方收敛成立。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 令 $D$ 为各层网格点的并集。它是可数集，且包含 $0$ 和 $T$。固定 $r\in D$，若 $r=0$，则 $V_m(r)=0$。若 $r>0$，取 $k$ 使 $r$ 是第 $k$ 层的网格点。对所有 $m\ge k$，$r$ 仍是网格点，此时 $V_m(r)$ 正是第 $m$ 层网格限制到 $[0,r]$ 上的平方和。该限制分割的段长都是 $T2^{-m}$，段长之和是 $r$，因此段长平方和为 $rT2^{-m}$。这些平方和对 $m\ge k$ 求和有限。由命题 2.6，$V_m(r)\to r$ 几乎必然。对可数集 $D$ 中的点取交，得到一个概率为一的事件，在该事件上所有这些收敛同时成立。

现在固定该事件中的一条轨道。对任意 $k\ge1$，写第 $k$ 层的网格点为 $r_j=jT2^{-k}$。若 $r_j\le t\le r_{j+1}$，由于 $V_m$ 随 $t$ 不减，
$$
V_m(r_j)\le V_m(t)\le V_m(r_{j+1}).
$$
把两端分别与 $r_j,r_{j+1}$ 比较，并用 $t$ 到这两个端点的距离都不超过 $T2^{-k}$，得到
$$
\sup_{0\le t\le T}|V_m(t)-t|
\le \max_{0\le j\le 2^k}|V_m(r_j)-r_j|+T2^{-k}.
$$
固定 $k$ 后，右边的最大值涉及有限多个网格点，随 $m\to\infty$ 趋于零。因此左边的上极限至多是 $T2^{-k}$。再令 $k\to\infty$，得到所求一致收敛。整个比较都在同一个概率为一的事件上完成，无须对不可数多个时刻分别取事件的交集。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 令 $U=P_{s,t}H$、$V=P_{r,v}K$。由命题 3.3，$U,V\in\mathcal H_T$；因而 $U+V$、$U-V$ 也在这个线性空间内。定理 3.2 的线性和等距给出
$$
\begin{aligned}
4\mathbb E[I_T(U)I_T(V)]
&=\|I_T(U+V)\|_2^2-\|I_T(U-V)\|_2^2\\
&=\|U+V\|_T^2-\|U-V\|_T^2\\
&=4\mathbb E\int_0^T U_uV_u\,du .
\end{aligned}
$$
乘积均可积：输出端用随机变量的柯西–施瓦茨不等式，输入端用乘积测度空间中的柯西–施瓦茨不等式。代入 $U,V$ 就得到题中的公式。如果交集没有正长度，交集的指标在时间上几乎处处为零，所以两个积分的混合矩为零。这个结论只给出正交性，不要求独立。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 在 $u=0$ 时，$G_n(0)$ 始终为零；对每个 $u>0$，当 $\varepsilon_n<u$ 后，$G_n(u)$ 也始终为零。但 $\|G_n\|_T^2=\varepsilon_n^{-1}\varepsilon_n=1$。在分割 $0<\varepsilon_n<T$ 上，两个系数都是确定的，故由式 (3.1) 和 $B_0=0$，
$$
Z_n=\frac{B_{\varepsilon_n}}{\sqrt{\varepsilon_n}}.
$$
把相邻两项的差写成
$$
Z_n-Z_{n+1}
=\frac{B_{\varepsilon_n}-B_{\varepsilon_{n+1}}}{\sqrt{\varepsilon_n}}
+\left(\frac1{\sqrt{\varepsilon_n}}-\frac1{\sqrt{\varepsilon_{n+1}}}\right)
 B_{\varepsilon_{n+1}}.
$$
右边是两个独立的中心正态变量之和：较晚的增量独立于 $\mathcal F_{\varepsilon_{n+1}}$。由于 $\varepsilon_{n+1}/\varepsilon_n=1/3$，方差之和为
$$
(1-1/3)+(1/\sqrt{3}-1)^2=2-2/\sqrt{3}.
$$
所以每个差都服从同一个非退化正态分布 $N(0,2-2/\sqrt{3})$。若 $Z_n$ 依概率趋于某个 $Z$，则由三角不等式，$|Z_n-Z_{n+1}|>\delta$ 蕴含 $|Z_n-Z|>\delta/2$ 或 $|Z_{n+1}-Z|>\delta/2$，其概率应趋于零。这与差的分布矛盾，故没有依概率极限。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 对 $0\le u\le v\le T$，命题 3.3 把差写成截出的一段积分，式 (3.2) 给出
$$
\|I_v(H)-I_u(H)\|_2^2
=\int_u^v f(w)\,dw,\qquad f(w)=\mathbb E|H_w|^2 .
$$
由 Tonelli 定理和 $H\in E_T$，$f$ 非负且可积。对任意 $M>0$，右边至多是 $M(v-u)+\int_{\{f>M\}}f(w)\,dw$。先取 $M$ 使尾积分足够小，再令 $v-u$ 足够小，就得到均方连续性。这也覆盖 $0,T$ 两个端点处的单侧极限。

再由定理 3.2 的线性与等距，对每个 $t$，
$$
\|I_t(G_n)-I_t(H)\|_2=\|P_{0,t}(G_n-H)\|_T\le\|G_n-H\|_T.
$$
右边与 $t$ 无关，故可在左边取上确界。这里取的是均方范数的上确界，不是先对随机轨道取上确界。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 由简单积分公式 (3.1)，$Z=XW$，其中 $W=B_t-B_s$ 独立于 $\mathcal F_s$，服从 $N(0,t-s)$。由命题 3.3，
$$
\mathbb E[Z^2\mid\mathcal F_s]=(t-s)X^2.
$$
若 $Z$ 独立于 $\mathcal F_s$，这个条件二阶矩就等于常数 $\mathbb E Z^2$。因 $t-s>0$，$|X|$ 必须几乎必然为常数。

反过来，设 $|X|=d$ 几乎必然。若 $d=0$，则 $Z=0$，独立性成立。若 $d>0$，对任意 $A\in\mathcal F_s$ 和任意 Borel 集 $C\subseteq\mathbb R$，按 $X=d$ 与 $X=-d$ 拆开，有
$$
\begin{aligned}
\mathbb P(A\cap\{Z\in C\})
={}&\mathbb P(A\cap\{X=d\})\,\mathbb P(dW\in C)\\
 &+\mathbb P(A\cap\{X=-d\})\,\mathbb P(-dW\in C).
\end{aligned}
$$
这是因为 $W$ 独立于两个分拆事件。正态分布关于零对称，所以两个与 $W$ 有关的概率相同，右边等于 $\mathbb P(A)\mathbb P(dW\in C)$。取 $A=\Omega$ 可知 $\mathbb P(dW\in C)=\mathbb P(Z\in C)$，独立性得证。

例如，$X=2\mathbf 1_{\{B_s>0\}}-1$ 非常数而绝对值恒为 $1$，对应的 $Z$ 独立于 $\mathcal F_s$。取 $X=1+\mathbf 1_{\{B_s>\sqrt{s}\}}$，则 $|X|$ 的两个值都有正概率，故对应的 $Z$ 不独立于 $\mathcal F_s$。两种情形的条件均值都为零。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 把 $[a,T]$ 等分为 $n$ 格，记 $t_i=a+i(T-a)/n$。在 $(t_i,t_{i+1}]$ 上用 $X(t_i-a)$，在 $(0,a]$ 上用零，得到 $G_n$。因 $X$ 对 $\mathcal F_a$ 可测且平方可积，各格系数满足定义 3.1 的要求。$H$ 也联合可测、平方可积，而且
$$
\|G_n-H\|_T^2
=\mathbb E[X^2]\sum_{i=0}^{n-1}\int_{t_i}^{t_{i+1}}(u-t_i)^2\,du
=\mathbb E[X^2]\,\frac{(T-a)^3}{3n^2}.
$$
由此 $H\in\mathcal H_T$。按定理 3.2，$J_T(G_n)$ 在均方下趋于 $I_T(H)$；由于 $H$ 在 $(a,T]$ 外为零，命题 3.3 给出 $I_T(H)=\int_a^T H_u\,dB_u$。

为辨认这个极限，把每个 $t_i-a$ 写成 $\sum_{j=1}^i(t_j-t_{j-1})$。交换有限求和后，对每个 $j$，余下的布朗增量之和是 $B_T-B_{t_j}$。因此
$$
\begin{aligned}
J_T(G_n)
&=X\sum_{i=0}^{n-1}(t_i-a)(B_{t_{i+1}}-B_{t_i})\\
&=X\sum_{j=1}^{n}(t_j-t_{j-1})(B_T-B_{t_j}).
\end{aligned}
$$
第二行是普通的右端黎曼和乘以 $X$。在 $B$ 路径连续且 $X$ 有限的概率一事件上，它趋于 $X\int_a^T(B_T-B_u)\,du$。几乎必然收敛与均方收敛都推出依概率收敛，而依概率极限几乎必然唯一，所以两种写法表示同一个随机变量。最后由式 (3.2)，其二阶矩为
$$
\mathbb E[X^2]\int_a^T(u-a)^2\,du
=\mathbb E[X^2]\frac{(T-a)^3}{3}.
$$

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 可取共同网格 $0,1,3/2,2,5/2,3$。两套系数都是确定的，所以满足共同网格的适应性与平方可积条件。$HK$ 在 $(0,1]$、$(1,2]$、$(2,3]$ 上分别为 $4,-2,-3$。由命题 4.2，
$$
\operatorname{Cov}(I_3(H),I_3(K))=4-2-3=-1.
$$
在 $(3/2,5/2]$ 上，前半单位时间的乘积系数为 $-2$，后半单位时间为 $-3$。由命题 4.3，所求给定 $\mathcal F_{3/2}$ 的条件交叉矩为
$$
-\frac{2}{2}-\frac{3}{2}=-\frac52.
$$
这里各段的系数乘积都是常数，条件期望不改变它们。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** $U$ 在时刻 $1$ 可测，$U,V$ 在时刻 $2$ 可测，所给系数均平方可积，可以应用命题 4.3。后两段长度均为 $1$，对应的系数乘积为
$$
(1+U)(1-U)=1-U^2,\qquad (U+V)(U-V)=U^2-V^2.
$$
由于 $V$ 独立于 $\mathcal F_1$，且 $\mathbb E V^2=1$，第一问的条件交叉矩为
$$
1-U^2+\mathbb E[U^2-V^2\mid\mathcal F_1]
=1-U^2+U^2-1=0.
$$
第二问只有一段，两个系数在其左端时刻 $2$ 都已知，所以条件交叉矩为 $U^2-V^2$。

分别对最后一段的两个系数取 $\mathcal F_1$-条件均值，得到的都是 $U$，相乘是 $U^2$，不是正确的 $U^2-1$。这是因为两个系数含有同一个尚未观测的 $V$，乘积中的 $-V^2$ 在取条件期望后并不消失。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 取一列最大步长趋于零的确定网格。把每段 $(v,w]$ 上的 $H,K$ 分别换成 $v,B_v^2-v$。这些左端值可测且平方可积；对 $B_v^2-v$，平方可积性来自正态分布的有限四阶矩。

设 $v\le u$，记 $\delta=u-v$、$Z=B_u-B_v$。有
$$
K_u-K_v=2B_vZ+(Z^2-\delta).
$$
$Z$ 独立于 $B_v$，且 $Z$ 的分布关于零对称，所以展开平方后的交叉项均值为零。由例题 4.5 中使用的正态四阶矩，$\mathbb E Z^4=3\delta^2$，故
$$
\mathbb E|K_u-K_v|^2=4v\delta+2\delta^2.
$$
令 $v=0$ 也得到 $\mathbb E|K_u|^2=2u^2$，所以 $K$ 在乘积空间上平方可积。若网格最大步长为 $h$，把误差界在整个时间段上积分，得到 $K$ 的逼近误差平方至多为 $T(4Th+2h^2)$。$H$ 的逐点误差至多为 $h$，所以其误差平方至多为 $Th^2$。两者均趋于零，由定义 4.1 得 $H,K\in\mathcal H_T$。

对 $u\ge s$，把 $B_u$ 写成 $B_s+(B_u-B_s)$。增量独立于 $\mathcal F_s$，均值为零，平方均值为 $u-s$，因此
$$
\mathbb E[K_u\mid\mathcal F_s]=B_s^2-s.
$$
由 Cauchy–Schwarz 不等式，$\mathbb E\int_s^t |uK_u|\,du<\infty$。所以，对任一 $D\in\mathcal F_s$，可用 Fubini 定理计算
$$
\mathbb E\left[\mathbf 1_D\int_s^t uK_u\,du\right]
=\int_s^t u\,\mathbb E[\mathbf 1_D K_u]\,du
=\mathbb E[\mathbf 1_D(B_s^2-s)]\int_s^t u\,du .
$$
这就核对了时间积分的条件期望。代入命题 4.4，所求为
$$
\frac{t^2-s^2}{2}(B_s^2-s).
$$

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 写 $X=I_s(H)$、$Y=I_s(K)$、$U=I_{s,t}(H)$、$V=I_{s,t}(K)$。由定义 4.1 和 §3.2 的线性，两个终值的乘积是 $(X+U)(Y+V)$。四个变量都在 $L^2$ 中，且 $X,Y$ 可取 $\mathcal F_s$-可测的版本。由 §3.3，$U,V$ 给定 $\mathcal F_s$ 的条件均值都是零。

因此两个混合项的条件均值为零。以 $XV$ 为例，先将 $X$ 截为有界的 $X_n=X\mathbf 1_{\{|X|\le n\}}$，则 $\mathbb E[X_nV\mid\mathcal F_s]=X_n\mathbb E[V\mid\mathcal F_s]=0$。由于 $X_n\to X$ 在 $L^2$ 中成立，$X_nV\to XV$ 在 $L^1$ 中成立，再用条件期望的 $L^1$ 收缩性即可去掉截断。$YU$ 的处理相同。剩下的两项中，$XY$ 已是 $\mathcal F_s$-可测的，$UV$ 则可用命题 4.4，得到
$$
\mathbb E[I_t(H)I_t(K)\mid\mathcal F_s]
=I_s(H)I_s(K)+\mathbb E\left[\int_s^t H_uK_u\,du\,\middle|\,\mathcal F_s\right].
$$

记 $A_t=\int_0^t H_uK_u\,du$。它由 Cauchy–Schwarz 不等式可积。取简单适应逼近 $H_n,K_n$，合并网格并加入 $t$，则 $\int_0^t H_nK_n\,du$ 是 $\mathcal F_t$-可测的：每个计入的系数乘积在其左端已经可测，而左端不晚于 $t$。由命题 4.4 证明中的时间积分误差估计，这些量在 $L^1$ 中趋于 $A_t$。再用条件期望的收缩性，得到 $\mathbb E[A_t\mid\mathcal F_t]=A_t$，故 $A_t$ 可取 $\mathcal F_t$-可测的版本。

这样 $M_t$ 在每个时刻都可积且适应。用已证的乘积公式和 $A_t-A_s=\int_s^t H_uK_u\,du$，得到
$$
\begin{aligned}
\mathbb E[M_t\mid\mathcal F_s]
&=I_s(H)I_s(K)+\mathbb E[A_t-A_s\mid\mathcal F_s]
  -\mathbb E[A_t\mid\mathcal F_s]\\
&=I_s(H)I_s(K)-A_s=M_s .
\end{aligned}
$$
这就是鞅所需的条件期望等式。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** $X=x+B$ 是定理 5.2 所要求的常数平移。取 $p(y)=y^4$，有 $p'(y)=4y^3$、$p''(y)=12y^2$，从而
$$
X_t^4=x^4+4\int_0^t X_s^3\,dB_s+6\int_0^t X_s^2\,ds.
$$
随机积分的平方可积性由定理 5.2 的证明保证：$\sup_{s\le T}\mathbb E|X_s|^6<\infty$，且多项式被积过程有左端点阶梯近似。代入 $\mathbb E X_s^2=x^2+s$，由该定理的期望公式得到
$$
\mathbb E X_t^4=x^4+6\int_0^t(x^2+s)\,ds=x^4+6x^2t+3t^2.
$$
特别地，$\mathbb E B_s^4=3s^2$。再对 $p(y)=y^6$ 应用同一个期望公式。此时 $p''(y)=30y^4$，随机积分所需的是十阶绝对矩的有限性，不需要它的具体数值。因此
$$
\mathbb E B_t^6=15\int_0^t\mathbb E B_s^4\,ds
=15\int_0^t3s^2\,ds=15t^3.
$$

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 两个积分都以同一个 $B$ 为积分过程，时段同为 $[0,t]$。其被积过程 $X$ 和 $X^2$ 都是左端点阶梯过程在 $L^2(ds\,d\mathbb P)$ 中的极限，分别可由命题 5.1 的证明和式（5.3）核对。因而第四章命题 4.2 的随机积分协方差公式适用：协方差等于两个被积过程的乘积先作时间积分、再取期望。乘积的绝对可积性由两者的平方可积性和柯西–施瓦茨不等式保证。用例 5.3 的三次矩，
$$
\operatorname{Cov}(I_t,J_t)
=\int_0^t\mathbb E X_s^3\,ds
=\int_0^t(x^3+3xs)\,ds
=xt\left(x^2+\frac32t\right).
$$
若 $t=0$，两个积分都为零。若 $t>0$，括号内严格为正，故协方差为零当且仅当 $x=0$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 由 $X_{t_{i+1}}=X_{t_i}+\Delta B_i$，
$$
R_\pi-\sum_i X_{t_i}^2\Delta B_i
=2\sum_i X_{t_i}(\Delta B_i)^2+\sum_i(\Delta B_i)^3.
$$
由（5.3）取 $q(y)=y^2$，左端点和在 $L^2$ 中趋于 $\int_0^t X_s^2\,dB_s$。对带权平方增量，用（5.4）取 $q(y)=y$，第一项趋于 $2\int_0^t X_s\,ds$。若 $Z\sim N(0,1)$，则
$$
\left\|\sum_i(\Delta B_i)^3\right\|_2
\le (\mathbb E|Z|^6)^{1/2}\sum_i(\Delta t_i)^{3/2}
\le (\mathbb E|Z|^6)^{1/2}t|\pi|^{1/2}.
$$
所以右端点和的 $L^2$ 极限是
$$
\int_0^t X_s^2\,dB_s+2\int_0^t X_s\,ds.
$$
它比 Itô 积分多出的项是 $2xt+2\int_0^t B_s\,ds$，均值为 $2xt$，故当 $t>0$ 时两种极限的均值相同当且仅当 $x=0$。但由例 5.3，这个差的方差为 $4t^3/3>0$。无论 $x$ 取何值，两者都不是几乎处处相等的随机变量。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** $t=0$ 时各项都为零。设 $t>0$，把题给恒等式对 $i$ 相加，得到
$$
tB_t=\sum_i t_i\Delta B_i+\sum_i B_{t_{i+1}}\Delta t_i.
$$
确定性函数 $s\mapsto s$ 与它的左端点阶梯近似的平方距离至多为 $t|\pi|^2$。由第三章的等距延拓，第一项在 $L^2$ 中趋于 $\int_0^t s\,dB_s$。第二项沿任一网格趋零的分割序列，凭布朗路径的连续性几乎处处趋于 $\int_0^t B_s\,ds$。两项都依概率收敛，所以由依概率极限的唯一性，几乎处处有
$$
tB_t=\int_0^t s\,dB_s+\int_0^t B_s\,ds.
$$
将这个等式的三倍从（5.5）在 $x=0$ 时的等式中减去，普通时间积分相消。由 Itô 积分的线性，
$$
B_t^3-3tB_t=3\int_0^t (B_s^2-s)\,dB_s.
$$
被积过程是两个可由平方可积阶梯过程逼近的过程之差：$B_s^2$ 用（5.3）逼近，$s$ 用上面的确定性阶梯过程逼近。因此可以用第三章的零均值性质和 Itô 等距。所求均值为零；由 $\mathbb E B_s^2=s$ 和 $\mathbb E B_s^4=3s^2$，方差为
$$
9\int_0^t\mathbb E(B_s^2-s)^2\,ds
=9\int_0^t(3s^2-2s^2+s^2)\,ds
=6t^3.
$$

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 在确定网格上，按首次满足 $|M_{t_j}|>\lambda$ 的位置分成互不相交的事件 $A_j\in\mathcal F_{t_j}$。在 $A_j$ 上 $|M_{t_j}|^2>\lambda^2$，而条件 Jensen 给出 $|M_{t_j}|^2\le\mathbb E[|M_T|^2\mid\mathcal F_{t_j}]$。于是
$$
\lambda^2\sum_j\mathbb P(A_j)
\le\sum_j\mathbb E[\mathbf1_{A_j}|M_{t_j}|^2]
\le\mathbb E\left[|M_T|^2\mathbf1_{\cup_j A_j}\right]
\le\mathbb E|M_T|^2.
$$
在递增的二进网格上取极限。连续路径的上确界严格超过 $\lambda$ 时，某个二进时刻的值也严格超过它，故超水平事件递增到题中的事件（不计零测集）。因此 $\mathbb P\{\sup_{s\le T}|M_s|>\lambda\}\le\lambda^{-2}\mathbb E|M_T|^2$。对 $M^H$ 用 Itô 等距得上界 $\lambda^{-2}\|H\|_T^2$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 两个过程在 $t\le a$ 时都是零；在 $t>a$ 时，分别为 $M_t^H=B_a(B_t-B_a)$、$M_t^K=B_t-B_a$。由定理 6.3 和推论 6.4，二次变差分别为
$$
B_a^2(t-a)_+,\qquad (t-a)_+,
$$
二次协变差为 $B_a(t-a)_+$。对 $t>a$，$B_t-B_a$ 独立于 $\mathcal F_a$，两个积分终点都是零均值，故终点协方差为
$$
\mathbb E[B_a(B_t-B_a)^2]=\mathbb E[B_a]\,\mathbb E[(B_t-B_a)^2]=0.
$$
但二次协变差 $B_a(t-a)$ 是随机变量，方差为 $a(t-a)^2>0$。零的是它的期望，而不是每条路径上的值。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** $B$ 的左端点简单近似的过程均方误差为 $\frac12\sum_i(\Delta t_i)^2$，所以 $B\in\mathcal H_T$。由第五章命题 5.1，$X_t=I_t(B)$ 对每个确定的 $t$ 几乎必然成立。两侧选择连续版本后，在稠密的可数时刻同时相等，就给出对所有时刻的同时等式。故由定理 6.3，
$$
V_t=\int_0^t B_s^2\,ds,\qquad
\mathbb E V_t=\int_0^t s\,ds=t^2/2.
$$
若 $0\le s\le u\le t$，条件于 $\mathcal F_s$ 有 $\mathbb E[B_u^2\mid\mathcal F_s]=B_s^2+u-s$，所以 $\mathbb E[B_s^2B_u^2]=3s^2+s(u-s)=su+2s^2$。因此 $\operatorname{Cov}(B_s^2,B_u^2)=2\min(s,u)^2$ 对任意 $s,u$ 成立。各积分可交换，因为在有限时段上标准 Brownian 的四阶矩有界，交叉乘积也可由 Cauchy–Schwarz 控制。故
$$
\operatorname{Var}(V_t)=\int_0^t\int_0^t 2\min(s,u)^2\,ds\,du
=4\int_0^t\frac{u^3}{3}\,du=\frac{t^4}{3}.
$$
这也验证了非零时段上的二次变差不是确定的数。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 在有限区间上，连续函数在 $L^2$ 中稠密（可先把有限测度集用有限区间并逼近，再把区间端点用短线段过渡）；连续函数可由确定网格的阶梯函数一致逼近。故取确定阶梯函数 $h_n\to h$ 于 $L^2([0,T])$，视为简单适应过程，得到 $h\in\mathcal H_T$。

给定确定时刻 $t_0<\cdots<t_m$，把这些点插入每个 $h_n$ 的网格。对每个 $n$，$M^{h_n}$ 在这些时段的增量是对互不重叠的 Brownian 增量作确定系数的线性组合，因此互相独立，且是中心高斯变量，第 $j$ 个方差是 $v_{n,j}=\int_{t_{j-1}}^{t_j}h_n(s)^2\,ds$。由 $L^2$ 逼近及 Cauchy–Schwarz，$v_{n,j}\to v_j=\int_{t_{j-1}}^{t_j}h(s)^2\,ds$。又由分段等距，实际的增量向量在均方中趋于 $M^h$ 的对应增量向量。

为明确识别极限分布，在辅助概率空间取相互独立的标准正态量 $Z_j$。第 $n$ 个增量向量与 $(\sqrt{v_{n,j}}\,Z_j)_j$ 同分布，而后者在均方中趋于 $(\sqrt{v_j}\,Z_j)_j$。对任意有界 Lipschitz 测试函数，均方收敛使期望收敛，故两种极限的测试期望相同。这些测试足以确定分布，例如对任意闭集 $F$，$\max(1-k\,\operatorname{dist}(\cdot,F),0)$ 递减到其指标。于是极限增量互相独立，且第 $j$ 个是 $N(0,v_j)$（$v_j=0$ 时恒为零）。令 $q(t)=\int_0^t h(s)^2\,ds$，相邻增量方差恰是 $q(t_j)-q(t_{j-1})$，而 $M^h_0=0$。因此 $M^h$ 的有限维分布与标准 Brownian 运动 $\widetilde B_{q(t)}$ 相同，这不要求 $\widetilde B$ 是构造积分时的同一条 Brownian 运动。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 固定一条连续且有限总变差的路径。在 $[0,t]$ 上，
$$
Q_\pi(A)\le\Big(\max_i|\Delta_i A|\Big)\operatorname{Var}_{[0,t]}(A).
$$
由路径一致连续性，第一因子随网格趋零而趋零，第二因子有限，所以 $Q_\pi(A)\to0$ 几乎必然。对交叉项用 Cauchy–Schwarz，
$$
\left|\sum_i\Delta_i A\,\Delta_i M^H\right|
\le \sqrt{Q_\pi(A)Q_\pi(M^H)} .
$$
$Q_\pi(M^H)$ 由分段等距在期望上统一有界，因此在概率上统一有界；$Q_\pi(A)\to0$ 于概率。对乘积可先把前者限制在一个足够大的上界内，再用后者趋零，得到交叉项趋零于概率。故展开 $Q_\pi(A+M^H)$ 后，极限与 $M^H$ 的相同，即 $\int_0^t H_s^2ds$。整个证明只用了 $A$ 的逐路径有限总变差。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 对 $X=B$，$b=0,H=1$，应用公式得到
$$
\cos(\theta B_t)=1-\theta\int_0^t\sin(\theta B_s)\,dB_s
-\tfrac12\theta^2\int_0^t\cos(\theta B_s)\,ds .
$$
随机积分的系数模不超过 $|\theta|$，故在有限时域上平方可积，且连续适应系数属于 $\mathcal H_T$（引理 7.1 取 $H=1$）。因此这是普通平方可积积分，其期望为零；时间积分可由余弦有界交换顺序。取期望得到 $m(t)=1-\tfrac12\theta^2\int_0^t m(s)\,ds$。$m$ 连续，由 Brownian 路径连续性与支配收敛可见；故可求导得到 $m'=-(\theta^2/2)m$、$m(0)=1$。解为 $e^{-\theta^2t/2}$，包含 $\theta=0$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 令 $X_s=B_s-\lambda s/2$、$f(z)=e^{\lambda z}$，则 $f'(X_s)=\lambda Z_s$、$f''(X_s)=\lambda^2 Z_s$、$b=-\lambda/2,H=1$。Itô 公式中的一阶时间项与二阶修正恰好抵消，故 $Z_t=1+\int_0^t\lambda Z_s\,dB_s$。先由公式将其理解为局部积分，再用高斯矩检查。由 $B_s\sim N(0,s)$，配方得 $\mathbb E e^{uB_s}=e^{u^2s/2}$，所以
$$
\mathbb E Z_s^2=e^{-\lambda^2s}\,\mathbb E e^{2\lambda B_s}=e^{\lambda^2s}.
$$
因此 $\mathbb E\int_0^T \lambda^2 Z_s^2ds<\infty$，公式中的积分可用平方可积构造，$Z$ 为鞅且 $\mathbb E Z_t=1$。等距给出
$$
\operatorname{Var}(Z_t)=\lambda^2\int_0^t e^{\lambda^2s}\,ds=e^{\lambda^2t}-1 .
$$
当 $\lambda=0$ 时，积分与方差均为零，同一最终公式仍成立。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 写 $c(t)=e^{-at}$、$U_t=x+\sigma\int_0^t e^{as}\,dB_s$，故 $X_t=c(t)U_t$。在任一确定网格上，乘积之差可以精确写成
$$
c(t_{i+1})U_{t_{i+1}}-c(t_i)U_{t_i}
=c(t_i)(U_{t_{i+1}}-U_{t_i})+U_{t_{i+1}}(c(t_{i+1})-c(t_i)).
$$
第一项求和后按引理 7.1（取积分系数 $H_s=\sigma e^{as}$，乘确定权重 $Y=c$）在 $L^2$ 中趋向 $\sigma\int_0^t e^{-as}e^{as}dB_s=\sigma B_t$。第二项是把 $U_s$ 在每段内替换为其右端值后，对 $c'(s)$ 作普通积分；由 $U$ 路径连续与 $c'$ 可积，它几乎必然趋于 $\int_0^t U_s c'(s)ds=-a\int_0^t X_s\,ds$。乘积差求和给出 $X_t-x$；取极限得所需等式。两端路径连续，所以可从确定时刻的等式推广到全体时刻同时成立。

积分均值为零且满足等距，因此
$$
\mathbb E X_t=e^{-at}x,\qquad
\operatorname{Var}(X_t)=\sigma^2 e^{-2at}\int_0^t e^{2as}\,ds
=\frac{\sigma^2}{2a}(1-e^{-2at}).
$$

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 对 $\varepsilon>0$，$f_\varepsilon'(z)=z/\sqrt{z^2+\varepsilon^2}$ 有界且连续，$f_\varepsilon'(B_s)$ 属于 $\mathcal H_T$。它逐点趋向 $\operatorname{sgn}(B_s)$（在零处也成立），且模不超过 $1$，故由支配收敛在过程范数下趋向 $\operatorname{sgn}(B_s)$。由闭包性，这个极限属于 $\mathcal H_T$。定理 6.2 给出相应积分在平方上确界范数下收敛。

Itô 公式给出
$$
L_t^\varepsilon=f_\varepsilon(B_t)-\varepsilon-\int_0^t f_\varepsilon'(B_s)\,dB_s
=\tfrac12\int_0^t\frac{\varepsilon^2}{(B_s^2+\varepsilon^2)^{3/2}}\,ds .
$$
右端是连续的非负非减过程。而 $|f_\varepsilon(z)-\varepsilon-|z||\le\varepsilon$ 对任意 $z$ 成立，故结合积分的极大估计，$L^\varepsilon$ 在平方上确界范数下趋于题给的 $L$。可选 $\varepsilon_k\downarrow0$ 使 $\mathbb E\sup_{t\le T}|L_t^{\varepsilon_k}-L_t|^2\le2^{-3k}$，用 Chebyshev 不等式及可求和的例外概率得到该子列几乎必然关于全时段一致收敛。非负、非减及连续性都保留到此极限。最后，普通平方可积的 Itô 积分均值为零，所以 $\mathbb E L_t=\mathbb E|B_t|=\sqrt{2t/\pi}$；对 $t>0$ 由正态密度直接积分，$t=0$ 时也成立。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 对 $f(X)$ 与 $g(X)$ 各用定理 7.4。除起始常数外，二者分别是有限变差的连续过程加上 $M^{f'(X)H}$、$M^{g'(X)H}$。时间项确实有限变差：$f',g'$ 有界，而 $f'',g''$ 在每条路径所占的紧值域内有界，且 $\int|b|$、$\int H^2$ 沿路径都有限。两个随机积分的被积过程属于 $\mathcal H_T$ 是引理 7.1 的结论。

展开乘积和，含任一有限变差过程增量的项都趋于零于概率：其各自的平方和趋零，另一过程的平方和在概率上有界，使用练习 6.5 的 Cauchy–Schwarz 控制即可。这包含两项都是有限变差的情形。剩余乘积和由推论 6.4 在 $L^1$ 中趋向 $\int_0^t f'(X_s)g'(X_s)H_s^2ds$。故总和有题述的概率极限。若 $X=B$，则 $H=1$；$f=\sin$、$g=\cos$ 时，该极限是 $-\int_0^t \sin B_s\cos B_s\,ds=-\tfrac12\int_0^t\sin(2B_s)\,ds$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 由式（8.1），$B_{t\wedge\tau}=\int_0^t\mathbf1_{\{s\le\tau\}}\,dB_s$，该积分平方可积且均值为零。对未停止的 $B^2$ 用 Itô 公式再停止，得
$$
B_{t\wedge\tau}^2
=2\int_0^t B_s\mathbf1_{\{s\le\tau\}}\,dB_s+(t\wedge\tau).
$$
在被保留的时段内 $|B_s|\le b$，积分均值为零，所以 $\mathbb E B_{t\wedge\tau}^2=\mathbb E(t\wedge\tau)\le b^2$。令 $t$ 增大，单调收敛推出 $\mathbb E\tau\le b^2$，因此停时有限几乎必然。连续性给出 $|B_\tau|=b$，再对左边用有界收敛，得到 $\mathbb E\tau=b^2$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 能量是 $\int_0^t e^{2s}ds=(e^{2t}-1)/2$，达到 $n$ 的第一次为 $\tfrac12\log(1+2n)$，故 $\tau_n=\min(n,\tfrac12\log(1+2n))$。在任一有限时段上，这是连续的确定函数，其平方时间积分有限；左端简单近似在 $L^2(ds\,d\mathbb P)$ 中收敛。因此普通积分已经存在，和能量局部化构造相合。等距给均值零，方差为 $(e^{2t}-1)/2$。方差随时间可以无界，不妨碍每个固定有限时段上的平方可积性。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 对任何有限 $T$，连续的 $B_s$ 沿路径在 $[0,T]$ 有界，所以 $e^{2B_s^2}$ 沿路径也有界。对 $s>0$，若对 $N(0,s)$ 的密度积分，则
$$
\mathbb E e^{2B_s^2}=(2\pi s)^{-1/2}\int_{\mathbb R}
                 \exp\big((2-1/(2s))x^2\big)\,dx .
$$
它在 $s<1/4$ 时为 $(1-4s)^{-1/2}$，而在 $s\ge1/4$ 时发散。$T>1/4$ 时无限的时刻构成正长度区间，由 Tonelli 得期望能量无穷。不过仍可在能量刚达到 $n$ 时停止，分别使用平方可积积分，再在相容路径上拼接。这里失去的是全窗口的普通平方可积构造；没有因此证明所构造的局部鞅不是真鞅。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 此时 $Z_t=\exp(\int_0^t s\,dB_s-t^3/6)$。确定性函数的布朗积分为正态变量，其均值为零、方差为 $\int_0^t s^2ds=t^3/3$；这由简单近似的独立高斯和及平方可积极限得到。高斯指数矩给出 $\mathbb E Z_t=1$、$\mathbb EZ_t^2=e^{t^3/3}$，故方差为 $e^{t^3/3}-1$。虽然 $s$ 在无限时域无界，但在每个先选定的 $[0,T]$ 都有界于 $T$，因此命题 8.6 可分别应用。任意确定的 $s<t<\infty$ 均落在一个这样的窗口里，故鞅条件在整个半轴成立。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 停止后的鞅在时刻 $1$ 仍保持均值 $1$。若 $\rho_n<1$，连续性使停止值恰为 $n$；若此前未达到 $n$，时刻 $1$ 的值已是零。所以 $M_{1\wedge\rho_n}=n\mathbf1_{\{\rho_n<1\}}$，从均值得 $\mathbb P(\rho_n<1)=1/n$，二阶矩则为 $n^2/n=n$。对任意 $K>0$，选 $n>K$，便有 $\mathbb E[M_{1\wedge\rho_n}\mathbf1_{\{M_{1\wedge\rho_n}>K\}}]=1$。因此一致可积性失败，不能把逐路径极限带进期望；极限 $M_1=0$ 正好展示了这点。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 初始近似 $X_t^{(0)}=x$。若 $X_t^{(j)}=x\sum_{i=0}^j(a t)^i/i!$，则
$$
X_t^{(j+1)}=x+\int_0^t a x\sum_{i=0}^j\frac{(a s)^i}{i!}ds
=x\sum_{i=0}^{j+1}\frac{(a t)^i}{i!}.
$$
所以这个表达由归纳对所有 $j$ 成立。在每个有界时间区间，指数级数一致收敛到 $x e^{at}$。直接微分得导数为 $a x e^{at}$，且在零时刻取值 $x$，因此它也满足已知的常微分初值方程。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 由式（9.3）的高斯积分，$\mathbb E X_t=e^{-2t}$，$\operatorname{Var}(X_t)=(9/4)(1-e^{-4t})$。从 $s$ 往 $t$，新积分独立于 $X_s$，故
$$
\operatorname{Cov}(X_s,X_t)=e^{-2(t-s)}\operatorname{Var}(X_s)
=\frac94e^{-2(t-s)}(1-e^{-4s}).
$$
起点确定使初始方差为零；平稳方差 $9/4$ 是当 $t$ 增大时由噪声逐步积起的极限。若在时刻零便用平稳高斯分布抽取初值，衰减下来的初始方差正好填补式中缺少的 $(9/4)e^{-4t}$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 平稳方差 $\sigma^2/(2\kappa)=1$。对采样间隔 $\Delta=1$，式（9.3）给递推系数 $e^{-\log2}=1/2$，创新方差为 $1-(1/2)^2=3/4$。相隔两次读数意味着相隔两个时间单位，按式（9.4）相关系数为 $e^{-2\log2}=1/4$。$\Delta=2$ 时新的递推系数也变成 $1/4$，创新方差为 $1-(1/4)^2=15/16$。较长采样间隔之间，保留下来的旧读数更少，在同样平稳方差下，变化中来自新噪声的比例更大。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 写 $Z_t=\exp(\gamma B_t-\gamma^2t/2)$，第七章或命题 8.6 给出 $dZ_t=\gamma Z_t\,dB_t$。令 $X_t=x e^{at}Z_t$，用带确定因子 $e^{at}$ 的乘积公式即得 $dX_t=aX_t\,dt+\gamma X_t\,dB_t$，初值也是 $x$。每个有限时段内，指数鞅有有限的上确界二阶矩，故这确在定理 9.1 的唯一解类中。对同一噪声，
$$
X_t-\widetilde X_t=(x-y)e^{at}Z_t,\qquad
\mathbb E|X_t-\widetilde X_t|^2=(x-y)^2 e^{(2a+\gamma^2)t}.
$$
最后一步用 $\mathbb E Z_t^2=e^{\gamma^2t}$。当 $x\ne y$，这个均方差恰在 $2a+\gamma^2<0$ 时衰减到零，等号时保持不变。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 对 $t<c$，$X_t=(t-c)_+^2=0$，漂移为零。对 $t>c$，导数为 $2(t-c)$，恰等于 $2\sqrt{|X_t|}$。在 $c$ 本身两边导数也都为零，因此积分式在所有时刻成立。同理恒零过程满足积分等式。因为 $(\sqrt{|x|}-1)^2\ge0$，有 $2\sqrt{|x|}\le1+|x|$，满足线性增长。可是 $x>0$ 时 $(b(x)-b(0))/x=2/\sqrt x$ 随 $x\downarrow0$ 无界，故全局 Lipschitz 的假设失效。这里并非布朗积分带来了不唯一性，停在零处等多久就已经由漂移本身留出了自由度。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 当 $x_0\ne0$ 时，分离变量给出 $1/X_t=1/x_0-t$；或者直接对 $X_t=x_0/(1-x_0t)$ 微分以检验原方程及初始值。对 $x_0=1$，最大前向路径是 $X_t=1/(1-t)$，定义在 $[0,1)$，到 $1$ 前趋于正无穷，不能续为有限连续解。对 $x_0=-1$，$X_t=-1/(1+t)$ 对所有 $t\ge0$ 定义且趋于 $0$，最大寿命为 $\infty$。两种情况的唯一性都是由漂移在紧区间内的 Lipschitz 性保证的。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 系数都在每个紧区间上 Lipschitz。取 $V(y)=y^2$，有 $V'=2y$、$V''=2$，从而
$$
LV(y)=-2y^4+1+y^2\le 1+y^2=1+V(y).
$$
$V$ 非负且在无穷远发散，定理 10.3 可用，取 $C=1$ 得 $\mathbb P(\tau_R\le T)\le e^T(1+x_0^2)/(1+R^2)$。这是退出概率的上界，并非声称达到等号。右侧随 $R\to\infty$ 消失，因此非爆炸。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 直接微分得 $V'(y)=2y/(1+y^2)$，$V''(y)=2(1-y^2)/(1+y^2)^2$，所以
$$
LV(y)=\frac{2y^2}{1+y^2}+\frac{y^2(1-y^2)}{(1+y^2)^2}\le 2+1=3.
$$
第二项不超过 $y^2/(1+y^2)$。$V$ 非负且趋向无穷，所以可取 $C=3$。独立地，令 $X_t=x_0 e^{W_t+t/2}$，Itô 公式给 $dX_t=X_t\,dW_t+X_t(\tfrac12+\tfrac12)\,dt$，并且 $X_0=x_0$；在每个有限时刻路径有限连续。即使 $x_0=0$，这个写法也给出正确的恒零解。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 计算 $LV(y)=2y(1+y^3)+y^2=2y^4+y^2+2y$。其与 $1+y^2$ 的比值随 $|y|\to\infty$ 趋于正无穷，所以不存在这样的全局常数 $C$。不过定理 10.3 只是防爆炸的充分条件；这个计算只排除了用当前 $V$ 和该不等式证明非爆炸，不能证明爆炸或排除其他方法。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 因为 $\pi_R$ 是 $1$-Lipschitz 且值域在 $[-R,R]$，
$$
|b_R(y)-b_R(z)|
=|\pi_R(y)-\pi_R(z)|\,|\pi_R(y)+\pi_R(z)|
\le 2R|y-z|.
$$
到边界之前解仍为 $X_t=x_0/(1-x_0t)$，严格递增，故只会从 $R$ 端退出。解方程 $x_0/(1-x_0\tau_R)=R$，得到 $\tau_R=1/x_0-1/R$。该时刻严格早于 $1/x_0$，且之前路径在 $(-R,R)$，因此它确是截断解的首次退出时刻。取整数 $R\to\infty$，寿命为 $1/x_0$。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** $Z_T=e^{\nu W_T-\nu^2T/2}$，而 $\mathcal F_t$ 上的密度是 $Z_t=e^{\nu W_t-\nu^2t/2}$。乘入 $W_t$ 的原密度，指数部分为
$$
-\frac{w^2}{2t}+\nu w-\frac{\nu^2t}{2}=-\frac{(w-\nu t)^2}{2t}.
$$
正态归一化因子未变，所以 $\mathbb Q$ 下 $W_t\sim N(\nu t,t)$。该结果也确定了倾斜参数的符号。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** 写 $v=\kappa\,\mathrm{sgn}(W_m)$。由可预测阶梯积分，
$$
Z_T=\exp\!\left(v(W_T-W_m)-v^2(T-m)/2\right).
$$
因 $Z_m=1$，$\mathbb Q$ 与 $\mathbb P$ 在整个 $\mathcal F_m$ 上相等；这包括到 $m$ 为止的联合路径律，而不限于 $W_m$ 的边缘分布。按定理 11.2，$W_T-W_m=(W_T^{\mathbb Q}-W_m^{\mathbb Q})+v(T-m)$，第一项在 $\mathbb Q$ 下独立于 $\mathcal F_m$，故所求条件分布为 $N(v(T-m),T-m)$。也可以给定 $\mathcal F_m$ 后对旧增量的正态密度乘以 $Z_T$ 配方得到同一结论。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** 写 $\theta_s=\theta_j$ 于 $(t_j,t_{j+1}]$，用截到时间 $t$ 的各段，记其长度为 $\Delta t_j$。在每段上，$\Delta W_j=\Delta W_j^{\mathbb Q}+\theta_j\Delta t_j$，因此
$$
\sum_j \theta_j\Delta W_j
=\sum_j\theta_j\Delta W_j^{\mathbb Q}+\sum_j\theta_j^2\Delta t_j.
$$
把它代入 $-\log Z_t=-\sum_j\theta_j\Delta W_j+\tfrac12\sum_j\theta_j^2\Delta t_j$，所求公式立得。对每个 $A\in\mathcal F_t$，由 $\mathbb Q$ 的密度为 $Z_t>0$ 可得 $\mathbb E_{\mathbb Q}[\mathbf 1_A/Z_t]=\mathbb P(A)$。所以 $1/Z_t$ 是用新概率表达旧概率时的密度。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 取 $\theta=2$，使 $-4+2\theta=0$。此时 $Z_T=e^{2W_T-2T}$，而 $X_t=3+2W_t^{\mathbb Q}$，故 $X_T$ 在 $\mathbb P$ 下服从 $N(3-4T,4T)$，在 $\mathbb Q$ 下服从 $N(3,4T)$。对端点值 $u$，两种密度之比 $q(u)/p(u)$ 的对数为
$$
\frac{(u-3+4T)^2-(u-3)^2}{8T}=u-3+2T.
$$
沿旧的坐标等式 $u=3-4T+2W_T$ 代回，这个对数恰为 $2W_T-2T$，与路径权重一致。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** 对坐标 $\omega$，事件 $A=\{\lim_{n\to\infty}\omega(n)/n=0\}$ 可测，因为只用可数个时刻。标准布朗运动的单位时间增量独立同分布、均值 $0$；强大数定律给 $A$ 的概率为 $1$。带漂移 $\nu$ 时，单位增量仍独立同分布但均值为 $\nu\ne0$，因此 $A$ 的概率为 $0$。一个测度集中在 $A$ 而另一个集中在其补集，故互相奇异。$A$ 依赖无界未来，不是任一固定有限 $T$ 内的判定事件；定理 11.2 的有限时域等价并不延伸到整个路径空间。

</div>

## 第十二章　从极短时间的平均读出扩散生成元

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解。** 由 $\mathbb E e^{ik\eta B_t}=e^{-k^2\eta^2 t/2}$，取虚部得
$$
P_t f(x)=e^{-k^2\eta^2t/2}\sin(kx+kct).
$$
右导数在 $t=0$ 为 $ck\cos(kx)-\tfrac12\eta^2k^2\sin(kx)$。这等于 $cf'(x)+\frac12\eta^2f''(x)$。当 $\eta=0$ 或 $k=0$ 时相应项消失，公式仍成立。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解。** 若 $0\le s<t$，$B_t-B_s$ 独立于 $\mathcal F_s$ 且服从 $N(0,t-s)$，所以
$$
\mathbb E[\cos(kB_t)\mid\mathcal F_s]=e^{-k^2(t-s)/2}\cos(kB_s).
$$
乘以 $e^{k^2t/2}$ 即得条件鞅等式。这一路径用的是**独立的平稳增量**，不仅是每个时刻 $B_t$ 的边际正态。另一方面，应用伊藤公式，时间因子产生 $+\frac{k^2}{2}e^{k^2t/2}\cos(kB_t)dt$，空间的二阶导数产生其相反数，剩下 $-ke^{k^2t/2}\sin(kB_t)dB_t$。在任一有限区间内被积函数有界，所以得到真鞅而非仅局部鞅。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解。** 令 $Z\sim N(0,1)$。布朗缩放给
$$
\frac{P_t f(0)}{\sqrt t}
=\mathbb E\min(|Z|,1/\sqrt t)\longrightarrow\mathbb E|Z|
=\sqrt{2/\pi}.
$$
可用 $|Z|$ 作可积支配，也可用单调收敛。由于 $f(0)=0$，在 $0$ 点的生成元差商等于 $t^{-1/2}$ 乘以上式，趋于正无穷，故不可能在一致范数下收敛到有界函数。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解。** 取 $x_n=\sqrt{\pi/2+2\pi n}$、$y_n=\sqrt{3\pi/2+2\pi n}$，则 $\sin(x_n^2)=1$、$\sin(y_n^2)=-1$。令 $t_n=y_n-x_n=\pi/(y_n+x_n)$，便有 $t_n\downarrow0$。然而 $|P_{t_n}f(x_n)-f(x_n)|=2$，并且 $2$ 已是这两个函数差的最大可能绝对值。因此 $\|P_{t_n}f-f\|_\infty=2$，尽管对每个固定的 $x$ 有逐点连续性。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解。** $u''=-2$。在 $t\wedge\tau$ 前，路径在闭区间 $[-a,b]$ 内，$u'$ 有界，故停止后的随机积分有零期望。伊藤公式给出
$$
\mathbb E_x (t\wedge\tau)=u(x)-\mathbb E_xu(X_{t\wedge\tau})\le u(x),
$$
因为 $u$ 在闭区间非负。单调收敛得 $\mathbb E_x\tau\le u(x)<\infty$，进而 $\tau<\infty$ 几乎必然。连续路径到达端点时 $u(X_\tau)=0$，最后一项由闭区间上的有界性可使用支配收敛，得到 $\mathbb E_x\tau=(x+a)(b-x)$。

</div>

## 第十三章　路径中途扣掉的权重如何进入微分方程

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解。** 设 $\Delta=T-t$。当 $\lambda>0$，
$$
u(t,x)=e^{-\lambda\Delta}f_0+
c\int_0^\Delta e^{-\lambda r}\,dr
=e^{-\lambda\Delta}f_0+\frac{c}{\lambda}(1-e^{-\lambda\Delta}).
$$
它与 $x$ 无关，$u_t=\lambda u-c$，终点为 $f_0$；这就是 $u_t-\lambda u+c=0$。当 $\lambda=0$，$u=f_0+c\Delta$，有 $u_t=-c$，是上一式令 $\lambda\downarrow0$ 的极限。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解。** 写 $q=k^2/2>0$。对每个 $s\ge t$，$\mathbb E_{t,x}\cos(kX_s)=e^{-q(s-t)}\cos(kx)$。因此
$$
u(t,x)=\frac{1-e^{-q(T-t)}}q\,\cos(kx).
$$
时间导数是 $-e^{-q(T-t)}\cos(kx)$；生成元项 $\frac12u_{xx}$ 是 $-(1-e^{-q(T-t)})\cos(kx)$。两者相加恰为 $-g(t,x)$（这里 $g$ 与时间无关），并且 $u(T,x)=0$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解。** 设 $\kappa=\sqrt{2\lambda}$，取
$$
u(x)=\frac{\sinh(\kappa(x+a))}{\sinh(2\kappa a)}.
$$
它满足 $\frac12u''-\lambda u=0$，左端值 $0$、右端值 $1$。由练习 12.5 有有限平均退出时间，定理 13.2 给出所求。令 $\lambda$ 降到零，随机端由有界收敛趋向 $\Pr_x(X_\tau=a)$，解析端由 $\sinh z/z\to1$ 趋向 $(x+a)/(2a)$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解。** 记 $D_1,D_2$ 为相应的路径权重。逐条路径有 $D_{2,t,s}\le e^{-\eta(s-t)}D_{1,t,s}$，所以非负的收益项变小或不变。终点部分的减少至少为
$$
c_0\bigl(1-e^{-\eta(T-t)}\bigr)\mathbb E_{t,x}D_{1,t,T}>0
$$
（$V_1$ 有界、$T-t>0$）。故两个值严格有序。取 $g=0$、$f=-1$ 和两个相差 $\eta$ 的常数势，值为负的指数；势更高反而使值更接近零，显示非负数据在方向判断中确实有用。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解。** 路径上 $\int_0^\tau e^{-\lambda s}\,ds=(1-e^{-\lambda\tau})/\lambda$。利用本章的折扣退出值，答案为
$$
u(x)=\frac1\lambda\!\left(1-\frac{\cosh(\sqrt{2\lambda}\,x)}{\cosh(\sqrt{2\lambda}\,a)}\right).
$$
端点处括号为零。记双曲余弦比为 $C(x)$，有 $\frac12C''=\lambda C$，所以 $\frac12u''-\lambda u+1=-C-(1-C)+1=0$，与非齐次边值问题完全一致。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**14.1** Tanaka 公式中的随机积分是均值为零的平方可积鞅，故 $\mathbb E L_t^0=\mathbb E|W_t|=\sqrt{2t/\pi}$。实际零点占据时间的期望为 $\int_0^t P(W_s=0)\,ds=0$，因为每个 $s>0$ 的正态分布无原子。局部时从越来越窄的带中取近似，再除以带宽；带内时间趋零不妨碍这个比值趋于正量。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**14.2** 令 $Z=W_1$。$\mathbb E L_1^1=\mathbb E|Z-1|-1$，因为随机积分期望为零。使用 $|Z-1|=(1-Z)+2(Z-1)^+$，所求为 $2\int_1^\infty(z-1)\phi(z)\,dz$。由 $\phi'=-z\phi$，第一项积分是 $\phi(1)$；第二项是 $1-\Phi(1)$，故答案 $2\phi(1)-2[1-\Phi(1)]$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**14.3** 用 $u^+=(|u|+u)/2$，加上 $B_t-a=x-a+W_t$，可得
$(B_t-a)^+=(x-a)^++\int_0^t\frac12(1+\operatorname{sgn}(B_s-a))\,dW_s+\frac12L_t^a$。
这个被积函数与 $\mathbf1_{\{B_s>a\}}$ 只在 $B_s=a$ 处不同。其差的随机积分二阶矩按伊藤等距为 $\frac14\mathbb E\int_0^t\mathbf1_{\{B_s=a\}}ds=0$，连续性使两个积分过程可取相同版本。故所列正部公式成立。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**14.4** 有 $d\langle X\rangle_s=\sigma^2ds$ 且 $\rho_\epsilon(\sigma u)=\sigma^{-1}\rho_{\epsilon/\sigma}(u)$。代入近似得 $\int_0^t\rho_\epsilon(X_s-\sigma a)d\langle X\rangle_s=\sigma\int_0^t\rho_{\epsilon/\sigma}(W_s-a)ds$，极限是 $\sigma L_t^a(W)$。若改用普通时间 $ds$，就少了 $\sigma^2$，极限为 $L_t^a(W)/\sigma$，这是关于空间的普通占据时间密度。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**14.5** 取 $f_m(y)=\min\{1,m(y-a)_+,m(b-y)_+\}$。它连续、支撑在 $[a,b]$，并从下方递增到 $\mathbf1_{(a,b)}$。对可数列各应用占据公式，在共同概率一事件上，用单调收敛令 $m\to\infty$，得到区间式；左边端点对 Lebesgue 积分没有影响。再取 $a=-n,b=n$，两边都单调递增，左边趋于全空间积分，右边趋于 $\int_0^t1\,ds=t$。证明对每个固定区间成立，并可使用连续时间版本使恒等在同一事件上对全部时间成立。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1** 前四个顶点的运行负部最大值为 $0,2,2,4$，所以反射位置依次为 $1,0,2,0$。第一段有 $z(t)=1-3t$，在 $t=1/3$ 到底线，此后到 $1$ 正在创造负的运行最小值；第二段输入上升，推力恒为二。第三段是 $z(t)=-4(t-2)$，到 $t=5/2$ 才触及旧最小值 $-2$，此后到 $3$ 推力继续增加。因此推力的增量支撑是 $[1/3,1]\cup[5/2,3]$，没有端点原子。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2** 推力为零等价于反向布朗的运行最大值未超过 $1$。最大值在正数处无原子，故概率为 $1-2[1-\Phi(1)]=2\Phi(1)-1$。推力至少二等价于运行最大值至少为 $x+2=3$，概率为 $2[1-\Phi(3)]$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3** 从零起步时推力等于驱动 $\beta$ 的负运行最小值。反射原理表明它与 $|W_t|$ 同分布，二阶矩为 $t$、均值为 $\sqrt{2t/\pi}$，故方差 $t(1-2/\pi)$。这是分布意义的比较；同一原始路径上，$L^0$ 连续不减，而 $|W|$ 随时间可升可降，不能是同一个过程。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4** 对平方用伊藤公式，有限变差项是 $\int_0^t2Y_s\,dK_s=0$，因 $K$ 只在 $Y=0$ 时增加。故 $Y_t^2=x^2+t+2\int_0^tY_s\,d\beta_s$。虽然导数 $2Y_s$ 不有界，折叠正态律给 $\mathbb E Y_s^2=\mathbb E(x+W_s)^2=x^2+s$，所以 $\mathbb E\int_0^t4Y_s^2ds<\infty$，随机积分是平方可积鞅。于是 $Y_t^2-x^2-t$ 是鞅，其期望为零，等式也给出了所求二阶矩。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5** 记 $c=x/\sqrt t$。从折叠正态分布，
$\mathbb E Y_t=\mathbb E|x+W_t|=x+2\mathbb E(-x-W_t)^+$。
把正态变量标准化并积分，$\mathbb E(-x-W_t)^+=\sqrt t\,\phi(c)-x[1-\Phi(c)]$。所以 $\mathbb E Y_t=2\sqrt t\,\phi(c)+x(2\Phi(c)-1)$；进一步 $\mathbb E K_t=\mathbb E Y_t-x=2\sqrt t\,\phi(c)-2x[1-\Phi(c)]$。令 $x=0$，得到 $2\sqrt t\,\phi(0)=\sqrt{2t/\pi}$，吻合局部时期望。

</div>

## 第十六章　警报是一跳一跳来的，怎样扣掉它的平均节拍

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1** $N_3$ 服从 $\operatorname{Pois}(3/2)$，$M_3=2N_3-3$。每次实际跳幅为二，故 $[M]_3=4N_3$；可预测括号为 $4\cdot(1/2)\cdot3=6$，由等距式也是 $\operatorname{Var}(M_3)=6$。实际平方和不是常数，虽然它的期望是六。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2** 记 $N_+(t),N_-(t)$ 为两类计数。原加权和为 $N_+(t)-N_-(t)$，平均漂移速率 $2-1=1$，所以 $M_t=N_+(t)-N_-(t)-t$。每跳的平方幅度不论正负都是一，故 $[M]_t=N_+(t)+N_-(t)$；可预测括号为 $(2+1)t=3t$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3** 写法为 $M=\mathbf1_{\{N_1=0\}}(N_2-N_1-\lambda)$。第一段事件在时刻一已知，第二段增量独立，中心化后均值为零、方差为 $\lambda$。因此 $\mathbb EM=0$，$\mathbb EM^2=\Pr(N_1=0)\lambda=\lambda e^{-\lambda}$，也等于 (16.1) 中该段平方预算的期望。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4** 时间积分 $\int_0^t H(s)\,ds$ 为零，因为有限窗口内的跳跃时刻组成有限集；而 $\int_{(0,t]}H(s)\,dN_s=N_t$，因为每个真跳都记一。若 $H$ 真可预测，非负补偿公式会推出 $\mathbb EN_t=\lambda\mathbb E\int_0^tH(s)\,ds=0$，与 $t>0$ 时 $\mathbb EN_t=\lambda t$ 矛盾。错误就是使用了本时刻的跳来决定其自身的权重。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5** 在首次跳前 $N_{s-}=0$，首次跳也被记一，后续跳都不计。故 $M_t=\mathbf1_{\{T_1\le t\}}-\lambda(t\wedge T_1)$，实际括号为 $\mathbf1_{\{T_1\le t\}}$，可预测括号为 $\lambda(t\wedge T_1)$。由等距及 $T_1\sim\operatorname{Exp}(\lambda)$，
$$
\mathbb E M_t^2=\lambda\int_0^t\Pr(T_1>s)\,ds
=1-e^{-\lambda t}.
$$
它也等于实际括号的期望。

</div>

## 第十七章　路径一跳跨过一段，伊藤公式还能只算导数吗

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1** 对平方函数，跳差是 $(X_{s-}+a)^2-X_{s-}^2=2aX_{s-}+a^2$。补偿形式的漂移系数为零，所以漂移只剩 $\lambda[(2aX_{s-}+a^2)-2aX_{s-}]=\lambda a^2$。在任一有限窗口，Poisson 计数的二阶矩有限，故跳差被积函数平方可积，补偿随机项期望零。于是 $\mathbb E X_t^2=x^2+\lambda a^2t$。直接用 $N_t-\lambda t$ 的均值零及方差 $\lambda t$ 展开，得到同一结果。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2** 原跳写法的生成元为 $\mu f'+\tfrac12\sigma^2 f''+\lambda[f(x+a)-f(x)]$，补偿写法（其漂移仍写作 $\mu$）则为 $\mu f'+\tfrac12\sigma^2 f''+\lambda[f(x+a)-f(x)-a f'(x)]$。对 $f(x)=x$，前者是 $\mu+\lambda a$，后者是 $\mu$；直接取期望也分别得到 $x+(\mu+\lambda a)t$ 与 $x+\mu t$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3** 对 $f(w)=e^{iuw}$，实部虚部分别满足正文假设。生成元为 $\mathcal Af=\kappa f$，其中
$$
\kappa=-\tfrac12\sigma^2u^2+\lambda(e^{iua}-1-iua).
$$
因此 $G(t)=\mathbb E[e^{iu(X_t-x)}]$ 满足 $G(t)=1+\kappa\int_0^tG(s)\,ds$，唯一解 $e^{t\kappa}$。若 Brownian 与时钟独立，Brownian 部分的变换为 $\exp(-\sigma^2u^2t/2)$，Poisson 部分为 $\exp[\lambda t(e^{iua}-1)-iua\lambda t]$；乘起恰好相同。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4** 正负跳的线性补偿抵消，生成元是 $\tfrac\lambda2[f(x+a)+f(x-a)-2f(x)]$。代入余弦得 $\lambda(\cos(ua)-1)\cos(ux)$。单位时间方差为 $\lambda a^2$ 的 Brownian 替代则给 $-\lambda a^2u^2\cos(ux)/2$。二者一般不同，例如 $ua=\pi$ 时前式的系数为 $-2\lambda$，后式为 $-\pi^2\lambda/2$；只有作小幅度展开时两者的领先二阶项一致。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5** 写成原跳过程，生成元为
$$
(\mathcal Af)(x)=-cx f'(x)+\lambda[f(0)-f(x)] .
$$
最后一项比较起点和重置点的函数值，不含局部导数。第一次重置前 $X_t=xe^{-ct}$，之后为零，所以 $\mathbb E_x X_t=xe^{-ct}\Pr(N_t=0)=xe^{-(c+\lambda)t}$。也可用 $f(x)=x$，生成元为 $-(c+\lambda)x$，得到相同的一阶矩方程。

</div>


## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

条件 (18.1) 的小跳积分是 $\int_0^1 z^{1-\gamma}\,dz=1/(2-\gamma)$，大跳积分为零。截断漂移中
$$
\int_\epsilon^1 z\,\nu(dz)=
\begin{cases}
\log(1/\epsilon),&\gamma=1,\\
(\epsilon^{1-\gamma}-1)/(\gamma-1),&1<\gamma<2.
\end{cases}
$$
它在两种情形都发散；但每次截断先扣去其确定漂移，剩余的独立增量平方和以 $\int_0^1 z^2\nu(dz)$ 为尺度。由 (18.3)，$\operatorname{Var}(M_t)=t/(2-\gamma)$，有限。无限小跳的线性均值不能分别求和与中心化后可求平方均值，是两个不同的积分条件。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

平方尾部预算为 $2c\int_0^\epsilon z^{-1/2}dz=4c\sqrt\epsilon$；乘 Doob 因子 $4T$ 得 $\mathbb E\sup_{t\le T}|M_t-M_t^\epsilon|^2\le16cT\sqrt\epsilon$。若 $T>0$，可以取 $\epsilon=\min\{1/2,(r^2/(32cT))^2\}$，使该界至多 $r^2/2<r^2$。当 $T=0$ 两者都为零，无需选截断。注意这控制的是路径上确界的均方，不是路径逐点的确定误差界。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

令
$$
b_R=b+\int_E z\big(\mathbf1_{\{|z|\le R\}}-\mathbf1_{\{|z|\le1\}}\big)\nu(dz).
$$
该积分只在离开零的有界环带上，绝对有限。代回新指数时，漂移增加的相位与补偿范围变化的相位完全抵消。若 $R>1$，$b_R=b+\int_{1<|z|\le R}z\,\nu(dz)$，因为更多原始跳改成了补偿跳；若 $R<1$，$b_R=b-\int_{R<|z|\le1}z\,\nu(dz)$，对应把这一层改回原始跳。这里各积分可带符号，不能简单地把“漂移增加”理解为一定向正方向移。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

大跳率为 $\int_1^\infty z^{-2}dz=1$，所以在 $[0,t]$ 内其计数是 $\operatorname{Pois}(t)$，几乎必然有限；每个标记是有限实数，故 $X_t$ 几乎必然有限。在 $t>0$ 时，恰一次大跳的概率 $te^{-t}$ 为正，而该次条件标记的期望 $\int_1^\infty z\cdot z^{-2}dz$ 为无穷。由于所有跳均为正，$\mathbb E X_t=\infty$。$t=0$ 时没有跳，过程及其期望均为零。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

若 $s\le t$，由鞅性质 $\mathbb E[M_s(M_t-M_s)]=0$，且两个均值都为零。于是
$$
\operatorname{Cov}(M_s,M_t)=\mathbb E M_s^2
=(s\wedge t)\int_{0<|z|\le1}z^2\,\nu(dz).
$$
大跳区域与小跳独立，但独立不意味着第二矩存在。若大跳的平方积分无穷，强度必正；对 $t>0$，恰一次大跳的事件有正概率。条件于该事件与同一时刻的其余有限项，一跳标记仍有无限二阶矩；加一个固定有限数也保不住二阶矩（在标记绝对值超过该固定数两倍时，平方仍至少原来的四分之一）。所以 $X_t$ 本身没有有限方差，不能直接沿用小跳协方差式。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

$q>0$，特征函数可积，故 Fourier 反演给
$$
p_t(x)=\frac1{\pi}\int_0^\infty e^{-q u}\cos(ux)\,du
=\frac{q}{\pi(q^2+x^2)}.
$$
最后一步取 $\int_0^\infty e^{-(q-ix)u}\,du=1/(q-ix)$ 的实部。它是尺度为 $q$ 的 Cauchy 密度，因 $|x|p_t(x)$ 在尾部与 $q/(\pi|x|)$ 同阶，所以其绝对一阶矩发散。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

当 $\alpha=3/4$，只有三个候选中的 $1/2$ 阶矩小于 $\alpha$，所以一阶与 $7/4$ 阶绝对矩发散；当 $\alpha=3/2$，前两个矩有限，$7/4$ 阶矩仍发散。按定理 19.4，$\alpha=3/4$ 的路径在 $[0,1]$ 上几乎必然有限变差，而 $\alpha=3/2$ 的路径几乎必然无穷变差。后者虽有终点有限的一阶绝对矩，却有无穷的路径变差；这里分别衡量的是终点与累积位移。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

把 (19.3) 的右边设为 $1/2$，解得中位数 $(2ct/(\alpha\log2))^{1/\alpha}$，时间变成 $2t$ 时乘 $2^{1/\alpha}$。不能拿它直接代替终点绝对值的中位数。例如 $\alpha=1$ 时，用 $u^{-2}=\int_0^\infty s e^{-su}ds$ 与 Tonelli 定理，可算
$$
\int_0^\infty\frac{1-\cos u}{u^2}du
=\int_0^\infty s\left(\frac1s-\frac{s}{s^2+1}\right)ds=\frac\pi2 .
$$
所以 $K_1=\pi c$，而练习 19.1 的 Cauchy 分布给 $\mathbb P(|X_t|\le q)=(2/\pi)\arctan(q/(tK_1))$，终点绝对值的中位数是 $\pi ct$。它与最大跳的中位数 $2ct/\log2$ 不同。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

相乘独立随机变量的特征函数，$\sum_iY_i$ 的特征函数是 $\exp(-mK_\alpha|\xi|^\alpha)$，因此缩放 $m^{-1/\alpha}$ 得与 $X_1$ 同一特征函数。若改用 $m^{-1/2}$，律变为 $m^{1/\alpha-1/2}X_1$，因 $\alpha<2$，系数趋于无穷。$e^{-K_\alpha|\xi|^\alpha}$ 在整条实线上可积，所以 $X_1$ 有连续密度（由 Fourier 反演），尤其在零没有原子。因此 $\mathbb P(|X_1|\le Rm^{1/2-1/\alpha})\to\mathbb P(X_1=0)=0$，即得结果。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

小跳绝对和期望为 $2ct\int_0^1 z^{-1/2}dz=4ct$。大跳率是 $2c\int_1^\infty z^{-3/2}dz=4c$，有限时段内大跳数几乎必然有限，所有标记都有限，故大跳绝对和几乎必然有限。其期望为 $2ct\int_1^\infty z^{-1/2}dz=\infty$；这可以先对 $1<|z|\le L$ 算有限标记和，再让 $L\to\infty$。几乎每条记录的总和都有限，允许不同记录中极少出现的极大跳让总体平均发散，两者并不矛盾。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

小跳平方预算为 $2c\int_0^\epsilon z^{1-\alpha}\,dz=2c\epsilon^{2-\alpha}/(2-\alpha)$。等距加 Doob 界给 $\mathbb E\sup_{t\le T}|X_t-X_t^{(\epsilon)}|^2\le8cT\epsilon^{2-\alpha}/(2-\alpha)$，若开平方则是 $O(\epsilon^{1-\alpha/2})$ 的均方根界。Taylor 二阶余项最多 $\|f''\|_\infty z^2/2$，所以漂移算子的截断误差上界为 $c\|f''\|_\infty\epsilon^{2-\alpha}/(2-\alpha)$；再积分一个时段才额外乘 $T$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

环带 $(1,2]$ 上只有幅度 $2$、强度 $\lambda$ 的跳，故 $b_2=b+2\lambda$。原来这部分生成项为 $\lambda[f(x+2)-f(x)]$，改写后为 $\lambda[f(x+2)-f(x)-2f'(x)]$。后者少掉的 $2\lambda f'(x)$ 由新漂移中同一项补上，所有其余积分项不改，算子完全一致。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

$f(0)=0,f'(0)=u$。在零附近 $\sin(uz)\ge uz/2$，所以未补偿积分至少含一个正的常数乘 $\int_0^\eta z^{-\alpha}dz$，发散。补偿核变为 $\sin(uz)-uz$，其绝对值可界成 $C_u z^3$，乘 $cz^{-1-\alpha}$ 后按 $z^{2-\alpha}$ 可积；因此 (20.1) 中的这一项有限。此处不能靠正负跳抵消，因为没有负跳。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

大跳总强度是 $\lambda\sum_{m\ge2} m^{-2}<\infty$，但幅度的一阶积分是 $\lambda\sum_{m\ge2}m^{-1}=\infty$。改看函数差，不论跳有多大，它绝对值都至多二；故补偿积分的终时二阶矩由等距界为 $4T\lambda\sum_{m\ge2}m^{-2}=4T\lambda(\pi^2/6-1)$。每个有限时段上都可用这个界建立真鞅，而不需要原幅度有均值。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

三角函数的实虚部分都适用定理，将它们合在一起有 $Lf=\psi(u)f$，其中
$$
\psi(u)=ibu-\sigma^2u^2/2+
\int \bigl(e^{iuz}-1-iuz\mathbf1_{\{|z|\le1\}}\bigr)\,\nu(dz).
$$
对 $P_t f$ 用 (20.3) 的积分式，在 $X_0=x$ 时给 $\varphi(t)=1+\psi(u)\int_0^t\varphi(s)ds$，其中 $\varphi(t)=\mathbb E_x e^{iu(X_t-x)}$。解得 $\varphi(t)=e^{t\psi(u)}$。减掉的线性项只含 $|z|\le1$；大跳积分仍仅是 $e^{iuz}-1$，无需 $\int_{|z|>1}|z|\nu(dz)$ 有限。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

$\cos(u(x+z))+\cos(u(x-z))=2\cos(ux)\cos(uz)$，所以对称差的积分是 $-K_\alpha |u|^\alpha\cos(ux)$。布朗扩散系数为 $\sigma$ 时，相应项是 $-(\sigma^2/2)u^2\cos(ux)$。在一个 $u\ne0$ 处可取 $\sigma^2/2=K_\alpha|u|^{\alpha-2}$；因 $\alpha<2$，该值随 $|u|$ 变化，不可能一次匹配所有频率。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

对称 Cauchy 密度的积分给 $P(|X_t|>R)=1-\frac2\pi\arctan(R/(K_1t))=\frac2\pi\arctan(K_1t/R)$。因此它等价于 $2K_1t/(\pi R)$。对 $R$ 积分得 $\mathbb E|X_t|$；无穷远的 $1/R$ 尾积分发散，所以绝对一阶矩不有限。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

此处 $f(0)=f(-z)=0$ 对 $z>0$，故 $Lf(0)=c\int_1^2 f(z)z^{-1-\alpha}dz>0$。强生成元极限 (20.3) 给 $[P_t f(0)-f(0)]/t\to Lf(0)$，就是所求右导数。布朗生成元值为 $\sigma^2 f''(0)/2=0$，因为 $f$ 在零附近恒为零。两者差异在于一次跳跃就可跨出该邻域。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

由缩放，$\lambda X_t$ 与 $X_{\lambda^\alpha t}$ 同分布，故 $P_t[f(\lambda\,\cdot)](x)=\mathbb E f(\lambda x+\lambda X_t)=u(\lambda^\alpha t,\lambda x)$。在频率域中，空间缩放 $x\mapsto\lambda x$ 把 $\widehat u$ 变成 $\lambda^{-1}\widehat u(\xi/\lambda)$；同时将时间变成 $\lambda^\alpha t$ 使因子 $e^{-K_\alpha\lambda^\alpha t|\xi/\lambda|^\alpha}$ 化为 $e^{-K_\alpha t|\xi|^\alpha}$，初值也正好变成 $\lambda^{-1}\widehat f(\xi/\lambda)$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

对称差的 $L^1$ 范数分别受 $z^2\|f''\|_1$ 与 $4\|f\|_1$ 约束，可以先对 $x$ 积分；两个平移各自积分仍为 $\int f$，与减掉的 $2f$ 相消，故 $\int Lf=0$。若 $P_t f=f$，则 $(1-e^{-tK_\alpha|\xi|^\alpha})\widehat f(\xi)=0$，所以 $\widehat f$ 在每个非零频率为零；$f\in L^1$ 使 $\widehat f$ 连续，零频率也为零，遂 $f=0$。保持总质量不表示原形状保持，整条实轴上可以一直扩散而不停止。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

二次变差是 $A_t=\int_0^t4s^2\,ds=4t^3/3$，无平段且无界，故 $\tau_u=(3u/4)^{1/3}$。表示 (22.2) 给 $M_t\sim N(0,4t^3/3)$。于不同原时段取增量，对应布朗路径在由 $A_t$ 决定的互不重叠确定区间上取增量，因而独立。关键是本题的时钟确定；一般的随机积分不能仅凭二次变差公式推断原时间的增量独立。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

在 $t\le1$ 时 $A_t=t$，在 $1\le t\le2$ 时 $A_t=1$，在 $t\ge2$ 时 $A_t=t-1$。严格超出一的时间下确界为 $2$，所以 $\tau_1=2$。但在原时间 $[1,2]$ 的被积函数几乎处处为零，随机积分保持常值，故 $M_1=M_2$。如果用第一次等于一的原时刻一来读同一个值，结果不会不同；这是因为鞅沿时钟平段不动，而不是两个广义逆在原时间上相同。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

$C_t=t$ 当且仅当旧布朗运动的首达一时刻 $T\ge t$。由反射原理，$T$ 的分布在 $t>0$ 无原子，$\Pr(C_t=t)=1-2\Pr(B_t>1)=2\Phi(1/\sqrt t)-1>0$。在该事件上 $M_t=B_t\le1$，所以 $(1,\infty)$ 的条件概率为零；而声明的 $N(0,t)$ 对 $(1,\infty)$ 给正概率。条件时钟的取值泄露了旧路径此前是否触及一，不能与那条布朗路径独立。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

乘常数后 $\widetilde A_t=\langle cM\rangle_t=c^2 A_t$，其右反时间为 $\widetilde\tau_u=\tau_{u/c^2}$。故 $\widetilde\beta_u=c\beta_{u/c^2}$。对 $v>u$，它的增量为原增量的 $c$ 倍，方差是 $c^2(v-u)/c^2=v-u$，中心正态且不同时间增量仍独立；连续性也不变。$c<0$ 只翻转符号，不改变标准布朗律。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

二次变差是 $A_t=t\wedge1$。当 $0\le u<1$，时钟在 $u$ 处仍继续严格增加，故 $\tau_u=u$；当 $u\ge1$，集合 $\{t:A_t>u\}$ 为空，故 $\tau_u=+\infty$。反时钟公式只直接给出 $\beta_u=B_u$ 对 $u<1$，在 $u=1$ 可取左极限 $B_1$ 作为连续端点。$u>1$ 的部分没有任何额外鞅波动可读，不能靠 (22.1) 得到；若要延长，必须另有后续的布朗增量。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

由 (23.3)，密度为 $2e^{-2/t}/(\sqrt{2\pi}\,t^{3/2})$（$t>0$）。分布函数 $2\Phi(-2/\sqrt t)$ 随 $t$ 增大趋于一，因此等待几乎处处有限。但在大 $t$ 时 $t f_2(t)$ 与一个正数乘 $t^{-1/2}$ 渐近相等，后者在无穷端不可积，故 $\mathbb E T_2=+\infty$。长平段非常少见，但它们对平均时间所占的权重极大。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

$T_3-T_1$ 独立于截至 $T_1$ 的过去，其律是 $T_{3-1}=T_2$。所以分离两个 Laplace 变换，得到
$$
\mathbb E\exp[-aT_1-b(T_3-T_1)]
=e^{-\sqrt{2a}}\,e^{-2\sqrt{2b}}.
$$
第二段从局部时一开始、到三结束，长度为二；应用强 Markov 性以后，局部时本身也从停止时刻重新以零计增量，不能对第二段仍用最后的绝对编号三。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

积分在 $t\downarrow0$ 时由 $e^{-\ell^2/(2t)}$ 控制，而在无穷端的幂次是 $t^{p-3/2}$，所以恰在 $p<1/2$ 时有限。此时令 $u=\ell^2/(2t)$，得到
$$
\mathbb E T_\ell^p
=\frac{(\ell^2/2)^p}{\sqrt{\pi}}
\int_0^\infty u^{-p-1/2}e^{-u}\,du
=\frac{(\ell^2/2)^p}{\sqrt{\pi}}\Gamma(1/2-p).
$$
等号 $p=1/2$ 时在无穷端留下 $t^{-1}$，因此不属于有限矩范围。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

计数区域为 $(0,\ell]\times(b,\infty)$，其 Poisson 参数是
$$
\ell\int_b^\infty\frac{ds}{\sqrt{2\pi}s^{3/2}}
=\ell\sqrt{\frac{2}{\pi b}}.
$$
因此没有这种跳的概率为 $\exp[-\ell\sqrt{2/(\pi b)}]$。第一坐标 $\ell$ 是累计的局部时，不是实际经过的布朗时间；把前 $\ell$ 单位局部时换成原时钟，要用同一个随机量 $T_\ell$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

由反射原理 (23.1) 给 $\Pr(L_t\ge\ell)=2\Pr(B_t\ge\ell)=2\Phi(-\ell/\sqrt t)$ 对 $\ell>0$ 成立。因此 $L_t\overset d=|N(0,t)|$，积分折半正态密度得 $\mathbb EL_t=\sqrt{2t/\pi}$。然而 $L_t$ 的整条路径非减，而 $|B_t|$ 有严格正概率在某两个确定时刻之间下降，例如 $B_1\in(1,2)$ 且 $B_2\in(0,1/2)$ 的事件有正概率。固定时刻的分布相同并未确定这些跨时刻的联合分布。

</div>


## 第二十四章

[返回本章](24_malliavin_derivative_and_gaussian_duality.md)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$D_k F=2aB_T$，$D_kG=a$，故左边 $E[GD_kF]=2aT$。联合高斯给 $E[B_T W(k)]=a$，且除去 $W(k)$ 的线性预测 $(a/T)B_T$ 后剩余中心变量与 $B_T$ 独立。因此 $E[B_T^3W(k)]=(a/T)E B_T^4=3aT$。右边 $(3aT)-a E B_T^2=2aT$，与左边相等。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

若 $F\in\mathbb D^{1,2}$，用柱函数逼近即可把 (24.1) 对此 $F$ 与固定柱函数 $G$ 传到极限。令 $G=g(B_T)$、$k=1_{[0,T]}$，则 $W(k)=B_T$、$D_kG=Tg'(B_T)$。记方差 $T$ 的中心高斯密度为 $\phi_T$。右边为
$$
 \int_0^\infty [xg(x)-Tg'(x)]\phi_T(x)\,dx
   =-T\int_0^\infty(g\phi_T)'(x)\,dx
   =T\phi_T(0)g(0)
$$
当 $g$ 有紧支撑。取同一个光滑紧支撑函数的缩放 $g_\epsilon$，满足 $g_\epsilon(0)=1$、支撑缩到零、且一致有界，则 $\|g_\epsilon(B_T)\|_2\to0$。左边的绝对值不超过 $\|D_kF\|_2\|g_\epsilon(B_T)\|_2\to0$，右边保持正数 $T\phi_T(0)$，矛盾。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

用 $f_\epsilon(u,v)=(u+v+\sqrt{(u-v)^2+\epsilon^2})/2$。它与 $\max(u,v)$ 一致相差至多 $\epsilon/2$。它对 $u,v$ 的导数分别为 $\tfrac12(1+(u-v)/\sqrt{(u-v)^2+\epsilon^2})$、$\tfrac12(1-(u-v)/\sqrt{(u-v)^2+\epsilon^2})$。由于 $B_t-B_s$ 是方差 $t-s>0$ 的正态，二者相等事件概率为零；极限导数为
$$
 D_r\max(B_s,B_t)=1_{\{B_s>B_t\}}\,1_{[0,s]}(r)
                +1_{\{B_t>B_s\}}\,1_{[0,t]}(r).
$$
偏导在 $[0,1]$ 内，故有界收敛给导数的平方范数收敛，闭包定义给出所求。相等事件上的版本取值不影响导数。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

$D_r\sin B_T=\cos B_T1_{[0,T]}(r)$。正态特征函数给 $E\cos(2B_T)=e^{-2T}$，且 $E\sin B_T=0$，故导数能量为 $T(1+e^{-2T})/2$、方差为 $(1-e^{-2T})/2$。两者之比为 $T/\tanh T>1$：$\tanh(0)=0$ 且 $t>0$ 时导数 $\cosh(t)^{-2}<1$。所以能量界严格大于该方差。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

对 $\int B_tdt$ 的 Riemann 和，导数是对应的 $\sum 1_{[0,t]}(r)\,\Delta t$，于 $H$ 中趋于 $T-r$。同时原 Riemann 和就是这些确定方向的 $W$ 值，由等距趋于 $W(r\mapsto T-r)$。因此 $A=\int_0^T(T-r)\,dB_r$、$D_r A=T-r$。两种平方量都等于 $\int_0^T(T-r)^2dr=T^3/3$，这里导数本身确定，未损失任何适应成分。

</div>

## 第二十五章

[返回本章](25_clark_ocone_adapted_gradient_representation.md)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

$EF=3T^2$，$D_tF=4B_T^3$。把 $B_T=B_t+Z$ 展开，独立的 $Z$ 中心正态、方差 $T-t$，给 $E[B_T^3\mid\mathcal F_t]=B_t^3+3(T-t)B_t$，故 $\psi_t=4(B_t^3+3(T-t)B_t)$。高斯八阶矩是 $105T^4$，所以 $\operatorname{Var}(F)=(105-9)T^4=96T^4$。该值也等于适应系数的积分能量。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

$D_tF=B_T1_{\{t\le s\}}+B_s$ 对 $t\le T$。若 $t\le s$，两读数的当前条件期望均为 $B_t$，所以 $\psi_t=2B_t$；若 $t>s$，$D_tF$ 只剩已经观察到的 $B_s$，故 $\psi_t=B_s$。等距给 $\operatorname{Var}(F)=4\int_0^s t\,dt+\int_s^T s\,dt=sT+s^2$。若在后段也写 $2B_t$，就把对已经固定的早期读数的导数仍当作存在，并错误地换成新的读数。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

由未来独立增量，$M_t=\Phi(B_t/\sqrt{T-t})$。该函数的时间导数与半个空间二阶导相消，故在任意截止 $t<T$ 的区间用 Itô，得到
$$
 M_t=\tfrac12+\int_0^t \frac{\phi(B_r/\sqrt{T-r})}{\sqrt{T-r}}\,dB_r .
$$
平方后取期望，标准正态积分给 $E\psi_r^2=1/(2\pi\sqrt{(T-r)(T+r)})$，于是积分为 $\arcsin(1)/(2\pi)=1/4$。因此积分可由等距延到 $T$。另一方面 $B_T\ne0$ 几乎必然，连续性给 $M_t\to1_{\{B_T>0\}}$，且 $M_t$ 有界，故于 $L^2$ 也收敛。传入积分等式即可。这一证明不是把该指标硬放进 Malliavin 导数域。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

上一章给 $D_r F=2\int_r^T B_t\,dt$。由条件 Fubini 与 $E[B_t\mid\mathcal F_r]=B_r$ 对 $t\ge r$，$\psi_r=2(T-r)B_r$，故
$$
 \operatorname{Var}(F)=4\int_0^T (T-r)^2r\,dr=T^4/3 .
$$
另用协方差 $\min(t,s)$ 得导数能量
$$
 4\int_0^T\int_r^T\int_r^T\min(t,s)\,dt\,ds\,dr
 =4\int_0^T\int_0^T\min(t,s)^2\,dt\,ds=2T^4/3 .
$$
因此本例方差恰好是导数能量的一半；未适应的导数分量也占另一半。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

对 $f(x)=e^{x-\|h\|^2/2}$ 乘一个光滑截断 $\chi(x/m)$，其中 $\chi=1$ 于 $[-1,1]$、有紧支撑且有界。$f(W(h))$ 与其一阶导均平方可积（高斯的任意实指数矩有限），主项由支配收敛逼近；截断额外导数由 $m^{-1}\|\chi'\|_\infty |f(W(h))|\|h\|$ 控制并趋零。因此 $F\in\mathbb D^{1,2}$、$D_tF=h(t)F$。独立的未来积分因子为均值一的指数，故
$$
 \psi_t=h(t)\exp\left(\int_0^t h(r)\,dB_r-\tfrac12\int_0^t h(r)^2\,dr\right).
$$
Itô 公式直接验证相同指数过程的微分是 $\psi_t\,dB_t$；二次变差项与显式的负半方差项正好抵消。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

由 $c_+=4,c_-=1$ 得 $u_0=1/2$。右导数是 $-\sqrt8(1/2-1/4)=-1/\sqrt2$，左导数是 $\sqrt2(1/2-1)=-1/\sqrt2$。在指定点，$e^{x\sqrt2}=1/2$，所以 $u(x)=1-(1/2)(1/2)=3/4$。当 $x\to-\infty$ 时指数项消失，也就是只按负侧费率 $1$ 折算的极限。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

令 $\Theta$ 在 $[0,\pi/2]$ 上均匀，由密度换元可把 $A_t^+/t$ 写成与 $\sin^2\Theta=(1-\cos(2\Theta))/2$ 同律。余弦在 $[0,\pi]$ 均匀角度下的均值为零，平方均值为 $1/2$。因此正占据均值 $t/2$、方差 $t^2/8$。固定窗下 $A_t^-=t-A_t^+$，协方差为 $-t^2/8$；独立指数窗下两项独立且有有限二阶矩，协方差为零。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

条件于观察时长后 $\mathbb E_xe^{-aA_T^+}=q\,u(x)$，其中 (26.2) 要取 $c_+=q+a,c_-=q$。当 $a\to\infty$，$u_0\to0$，故对 $x<0$ 有 $q\,u(x)\to1-e^{x\sqrt{2q}}$。另一方面 $e^{-aA_T^+}$ 有界收敛至 $\mathbf1_{\{A_T^+=0\}}$，所以这就是所求概率。负起点越远，时钟响前没积累任何正时间的机会越高。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

条件于 $T=t$，布朗缩放使 $U$ 的律恒为反正弦，与 $t$ 无关，故条件律和边际律相同，得到独立性。也可直接看证明中 $U$ 与 $v=X+Y=T$ 的联合密度分解。事件 $A_T^+>A_T^-$ 等价于 $U>1/2$，由对称性和无原子其概率为 $1/2$。指数时钟的 $\mathbb P(T>2/q)=e^{-2}$，故交事件为 $e^{-2}/2$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

$F(3/4)=\frac2\pi\arcsin(\sqrt3/2)=2/3$，而 $F(1/4)=1/3$，故所求概率为 $1/3$。若误用独立抛硬币，大数律会把比例集中到 $1/2$，使预测概率趋于 $1$，这误差不会因为观察时间点变密而消失。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

较短的弧为 $[3/4,7/8)$，较长的弧是 $[3/4,1)\cup[0,1/4)$，交长为 $1/8$。扣除桥的终点分量后协方差是 $1/8-(1/8)(1/2)=1/16$，而不是取未受闭合约束的布朗协方差 $1/8$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

桥的占据时间是 $T$ 乘均匀变量，故方差为 $T^2/12$，超 $4T/5$ 的概率为 $1/5$。普通布朗运动的方差为 $T^2/8$，超界概率 $1-F(4/5)=\frac2\pi\arcsin(1/\sqrt5)$，约 $0.295$。二者期望虽同为 $T/2$，在某一侧待很久的概率并不一样。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

将每个小区间的桥增量写成普通布朗增量减去 $B_1/m$。前者独立同分布，减去共同样本均值后仍交换不变，且总和为零。任意两个不同格点之差有正方差，因此以概率一无平手；用命题 27.3 得离散均匀计数。桥连续，$\mathbf1_{\{b_t>0\}}$ 的不连续点只能落在 $\{b_t=0\}$。各内点 $b_t$ 有密度，故由 Tonelli，零点集时间长度几乎必然为零。于是指标函数几乎必然 Riemann 可积，均匀网格的左端点和收敛到积分。有限均匀表的比例分布也弱收敛到 $[0,1]$ 上均匀律。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

条件于总和零，六条含两个向上步的路径等概率。对 $\texttt{++--},\texttt{+-+-},\texttt{+--+},\texttt{-++-},\texttt{-+-+},\texttt{--++}$，正值计数依次为 $3,2,1,1,0,0$。故 $0,1,2,3$ 的概率依次为 $1/3,1/3,1/6,1/6$。有高度重复，例如 $\texttt{+-+-}$ 的四个被观察高度为 $0,1,0,1$；在随机切口处选中两个同高度的顶点时严格较高数相同。循环不变性本身没有坏，坏的是无平手。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

将 $a=d=0,\ell=1,z=1$ 代入 (27.4)，得最高高度超过 $1$ 的概率 $e^{-2}$；连续性保证不用再区分等号。振幅 $D$ 至少是 $\max b$（因为桥端点为零，$\min b\le0$），所以 $D>1$ 的概率为正。最高点时刻 $M$ 与振幅独立且均匀，故给定 $D>1$ 后落入所给区间的概率仍为 $1/4$。反射比较碰线和不碰线的端点密度，回答的是高度；循环变换保留振幅、平移的是时刻，回答后一问。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

环域公式给 $(\log4-\log2)/(\log4-\log1)=1/2$。若不设置外球，令 $b\uparrow\infty$，这个比值趋于一；所以半径一最终会被到达，却不表示原点也会被访问。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

三维用 $f_3(r)=1/r$，先到一的概率为 $(1/4-1/2)/(1/4-1)=1/3$。没有外球限制时，最终到半径一的概率是 $1/2$；其中允许先越到四、后来再返回一，这部分不属于前一个事件。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

五维的命中概率为 $(a/r)^3$，所以 $a=1,r=3$ 时为 $1/27$；$a=1/10$ 时为 $(1/30)^3=1/27000$，恰缩为千分之一。指数是 $d-2$，不是球体积的维数指数 $d$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

对变换取对数，在零点的一阶导为 $-(r^2+dt)$，二阶导为 $2dt^2+4r^2t$，分别是均值的负和方差。因此 $r=0,d=3$ 给均值 $3t$、方差 $6t^2$，与三项各自的均值 $t$、方差 $2t^2$ 直接相加一致。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

(28.2) 通过对绝对值使用远离零的 Itô 公式得到，只能用到下一次碰零前。一维零点会被碰到，而绝对值在零处不光滑，Tanaka 公式补上了保持非负的局部时。平方函数在零点的导数和二阶导数都良好，可以直接全时使用 Itô 公式；其随机噪声系数 $2\sqrt Q$ 在零处也为零。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

要算 $\int_0^\infty y[g_t(y-x)-g_t(y+x)]\,dy$。第二项令 $z=-y$，由 $g_t$ 是偶函数，它正好补成第一项在 $z<0$ 的带符号积分。合起来为 $\int_{\mathbb R} z g_t(z-x)\,dz=x$。除以 $x$ 后，$q_t$ 的质量为一。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

普通布朗从二起步，先到一而不是四的概率是 $(4-2)/(4-1)=2/3$。在该事件上，停后的权重为终点一除以初值二，所以变换后为 $(1/2)(2/3)=1/3$。若将两端出界时刻记为 $\zeta$，先在事件 $\{\zeta\le t,\tau_1<\tau_4\}$ 上使用时刻 $t$ 的密度，再对停止信息取条件期望，权重即为 $D_\zeta$。出界前位置在 $[1,4]$，可令窗口 $t$ 趋于无穷。数值和三维环域公式一致。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

Rayleigh 极限密度为 $y e^{-y^2/(2T)}/T$，令 $v=y^2/(2T)$ 可知 $v$ 是均值一的指数，故平方均值为 $2T$。三维半径从零出发时，平方是三个方差为 $T$ 的正态坐标平方之和，均值为 $3T$。两个极限都有有限平方均值而均值不同，故不是同一个分布。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

$D_u=X_{u\wedge\tau_0}/x$，因为触零后停值是零。停止后的标准布朗位置在有限时域仍是可积鞅，所以 $\mathbb E_x[D_t\mid\mathcal F_s]=D_s$。用 $D_t$ 在长窗口重加权，再只保留短窗口事件，得到的概率正好等于直接用 $D_s$ 重加权所得概率；不同窗口因此拼成同一条路径律。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

两种终点密度分别是 $p_s^+(x,y)/S_s(x)$ 与 $yp_s^+(x,y)/x$，后一律相对前一律的密度比是 $yS_s(x)/x$。它随 $y$ 成正比并且平均为一，因存活到 $s$ 的终点均值为 $x/S_s(x)$。继续要求远期存活时，较大的正位置得到更多权重，而不是仅仅取消已经触零的路径。

</div>


## 第三十章

[返回本章](30_euler_maruyama_strong_error_and_sharpness.md)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

系数固定为一、不含漂移时，插值积分就是原布朗运动 $W_t$，真实与数值路径相同。若二者使用独立布朗运动，终点差为两个独立 $N(0,T)$ 的差，均方误差为 $2T$，完全不随步长缩小。单独看两条终点的分布仍相同，这正说明分布近不等于同路径误差小。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

真解为 $e^{-aT}x_0+\sigma\int_0^T e^{-a(T-s)}dW_s$；欧拉解为 $(1-ah)^N x_0+\sigma\sum_{k=0}^{N-1}(1-ah)^{N-1-k}\Delta W_k$。当 $h$ 足够小时，$\log(1-ah)=-ah+O(h^2)$，对 $0\le j\le N$ 得 $(1-ah)^j=e^{-ajh}+O_T(h)$，且对一段 $s\in[t_k,t_{k+1})$，$T-s$ 与 $(N-1-k)h$ 相差不超过 $h$。所以确定项误差为 $O(h)$，随机积分的核差一致为 $O(h)$；Itô 等距给均方 $O(h^2)$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

总二次变差 $\sum_k(\Delta W_k)^2$ 同分布于 $h\chi_N^2$，故误差与 $(h/2)(\chi_N^2-N)$ 同分布，均方根 $\sqrt{Th/2}=T/\sqrt{2N}$。要不超过 $\delta$，需 $N\ge T^2/(2\delta^2)$，且至少一步。把容差减半要求大约四倍的步数，整数取整除外。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

证明中只用 $s-\eta(s)\le h$，换成 $h_*$ 保留所有矩与 Gronwall 估计。锐例的独立括号变为 $(\Delta W_k)^2-h_k$，各方差 $2h_k^2$，故终点均方为 $\tfrac12\sum_k h_k^2$。和为固定的 $T$、共 $N$ 段时，Cauchy–Schwarz 给 $\sum_kh_k^2\ge T^2/N$，均匀才取等。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

若两个阈值事件的指示量不同，则 $|X_T-c|\le\varepsilon$ 或 $|X_T-\widetilde Y_T|>\varepsilon$。第一事件在密度上界 $M$ 下概率至多 $2M\varepsilon$，第二个由 Markov 和 30.1 至多 $Ch/\varepsilon^2$。取 $\varepsilon=h^{1/3}$ 即得。指示函数在 $c$ 跳跃，误差很小也可能改变取值，不能直接用 Lipschitz 常数。

</div>

## 第三十一章

[返回本章](31_scalar_milstein_and_missing_levy_area.md)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

$\mathbb E(\Delta W)^2=h$，四阶矩 $3h^2$，故中心平方的均值零、方差 $2h^2$。乘上 $\Delta W$ 后期望由标准高斯奇数矩为零。它们并不独立：中心平方是 $\Delta W$ 的非恒定可测函数，若又独立，便须与自身独立，和其正方差矛盾。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

乘数为 $1+\mu h+\sigma\Delta W+\tfrac12\sigma^2[(\Delta W)^2-h]$。真解乘数是 $\exp[(\mu-\sigma^2/2)h+\sigma\Delta W]$，保留常数、一次布朗增量、一次 $h$ 和二次布朗增量，恰同前式。混合的 $h\Delta W$ 以及布朗增量三次项的均方根属于更高量级 $O(h^{3/2})$；这里核对的是局部展开，不是将有界系数定理照搬到线性乘性噪声。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

$\sigma'=0$ 让修正为零。所以在有界光滑漂移、常数扩散的这一更窄类上，欧拉在网格点的均方根误差至多 $C_T h$。上一章只给全局 Lipschitz 下通用的半阶上界，最坏例子的扩散并非常数；特殊类更快不矛盾。且这里只直接得到网格点估计，不是全程最大误差结论。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

两个局部布朗分量的交叉二次变差为零，故乘积公式给 $I_k+I_{21}=\Delta W^1_k\Delta W^2_k$。差的一半便是 $I_k-\Delta W^1_k\Delta W^2_k/2$。由命题 31.3，它给定端点均值零、无条件二阶矩 $h^2/4$。可计算的是对称和，失去的是反对称部分。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

把 $h/q$ 视作现在可见的步长，应用命题 31.3，最小均方为 $T(h/q)/4$，而最小均方根是 $(T/(4q))^{1/2}h^{1/2}$。固定 $q$ 只减常数，仍是半阶。要仅凭细分网格把这个下界降到 $O(h^2)$ 的均方，需要 $q$ 至少与 $1/h$ 同阶；这不是在宏步内增加固定次数的小采样就能做到的。

</div>


## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

$2b/a=1$，因此 $\rho(x)=e^x/2$，归一化密度为 $\pi(x)=e^x/(e-1)$。$a\pi=2e^x/(e-1)$ 的导数仍是 $2e^x/(e-1)$，恰等于 $2b\pi$。正漂移使不变密度向右端增加。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

$b=0$ 使指数积分为一，故 $\rho(x)=1/(1+x)$。积分为 $\log2$，所以 $\pi(x)=1/[(1+x)\log2]$。位置依赖的扩散系数使不变密度与 $a$ 成反比；零漂移不意味着不变密度均匀。此时 $a\pi$ 常数，恰满足零通量条件 $(a\pi)'=0$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

平衡平均 $\pi(f)=\int_0^1 x^2dx=1/3$。所以 $g=x^2-1/3$，累积函数 $F(x)=(x^3-x)/3$。取 $u'(x)=2(x^3-x)/3$，再积分得 $u(x)=x^4/6-x^2/3$。检验 $u'(0)=u'(1)=0$，且 $\frac12 u''=x^2-1/3$，符合方程。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

$u(x)=x$ 的导数在两端都为一，而二阶导数为零，故（32.2）的边界项为 $K_t^0-K_t^1$。完整有限变差部分包括 $\int_0^t b(X_s)ds+K_t^0-K_t^1$，不只是内部算子贡献。因为 $u$ 不满足 Neumann 条件，反射推动不会消失。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

取（32.5）中 $v=u$，由于 $Lu=0$，得 $0=-\frac12\int_0^1 a(x)\pi(x)(u'(x))^2dx$。其中 $a\pi$ 严格正且 $u'$ 连续，所以 $u'$ 必须处处为零，否则某个开区间会给严格正积分。因此 $u$ 为常数。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

常数扩散系数且零漂移时不变密度仍为一。观测的中心化累积 $F=(x^2-x)/2$，由（33.2），

$$
 v_f=4\int_0^1\frac{(x^2-x)^2/4}{A}\,dx
 =\frac1{30A}.
$$

与 $A=1$ 时相比乘 $1/A$，即扩散系数平方增大使该位置时间平均的长时波动系数减小。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

由第三十二章练习 32.3，$u'=2(x^3-x)/3$。因此方差

$$
 v_f=\frac49\int_0^1(x^3-x)^2\,dx
 =\frac49\left(\frac17-\frac25+\frac13\right)
 =\frac{32}{945}.
$$

极限中心为平衡均值 $1/3$，这与线性位置观测的方差 $1/30$ 不同。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

两个累积函数分别是 $\sin(\pi_{\rm c}x)/\pi_{\rm c}$ 与 $\sin(2\pi_{\rm c}x)/(2\pi_{\rm c})$，由例题 33.3，方差分别为 $2/\pi_{\rm c}^2$ 与 $1/(2\pi_{\rm c}^2)$。交叉协方差由公式为 $4\int_0^1F_1F_2\,dx$，两正弦频率在 $[0,1]$ 上正交，故为零。联合极限为两坐标独立的中心正态。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

上一章练习 32.2 得 $\pi(x)=1/[(1+x)\log2]$，因此 $a\pi=1/\log2$ 在区间上恒定。由（33.4），两推动速率同为 $1/(2\log2)$，差为零。平衡平均漂移 $\pi(b)=0$，符合两端推动差等于平均内部漂移的恒等式。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

设 $f$ 的渐近方差为 $v>0$，严格正来自非恒定性。第二个观测中心化后恰为第一个的三倍，所以对应累积函数和 Poisson 解导数也都是三倍。因此极限协方差矩阵为

$$
 v\begin{pmatrix}1&3\\3&9\end{pmatrix}.
$$

它等于 $v(1,3)^\top(1,3)$，秩一。事实上每个有限时间的两个中心化时间平均也严格满足第二个为第一个的三倍，两者没有独立的涨落方向。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

原能量是 $(a+b)^2/\Delta$，分成两半后是 $2(a^2+b^2)/\Delta$。相减得到 $(a-b)^2/\Delta$，只有在两半增量相等，即在两半的平均斜率相同时不增加。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

每格增量为 $c\Delta_n$，所以 $E_n=c^2\sum_i\Delta_n=c^2T$，而 $S_n=c\sum_i(X_{t_i}-X_{t_{i-1}})=cX_T$。所有网格上的密度都已经等于 $e^{cX_T-c^2T/2}$，也就是整条路径密度。在第十一章的指数鞅中取倾斜系数为 $c$，原坐标在新律下增加正漂移 $ct$，符号一致。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

第一格趋势增量为 $2^{-n\alpha}$，贡献为 $2^{n(1-2\alpha)}$。当 $\alpha=1/2$ 时这一格贡献为 1，但 $f'(t)=\tfrac12t^{-1/2}$ 的平方积分发散，故定理 34.1 的总能量无界。也可直接验算：第 $i$ 格的能量为 $(\sqrt i-\sqrt{i-1})^2=1/(\sqrt i+\sqrt{i-1})^2\ge1/(4i)$，加到 $2^n$ 产生发散的调和和。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

导数是 $c1_{\{t>T/2\}}$，能量为 $c^2T/2$，随机积分为 $c(X_T-X_{T/2})$。所以密度为 $\exp\{c(X_T-X_{T/2})-c^2T/4\}$，只使用最后半段的总增量。前半段两种律相同；最后半段的中间形状在给定总增量后无需再调整权重。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

$\mathbb P$ 下标准化为 $S_n/\sqrt{E_n}\sim N(0,1)$，错误概率 $\Pr(N(0,1)>\sqrt{E_n}/2)=\Phi(-\sqrt{E_n}/2)$。$\mathbb Q_f$ 下先减去均值 $E_n$，得到相同的左尾概率。若 $E_n\to\infty$，两种错误概率都趋零，但趋零不是说对一条固定路径只错有限多次。证明用能量至少为 $k^2$ 的确定子列，使误差界可求和，再用 Borel–Cantelli 得到几乎必然的路径事件。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

旧密度为 $p_{1/2}(x)$，乘 $p_{1/2}(-x)/p_1(0)$ 后为 $\sqrt{2/\pi}\exp(-2x^2)$，即均值零、方差 $1/4$ 的正态密度。方差比未条件化时的 $1/2$ 小。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

均值是 $(t/T)y=t$，所以两个均值分别为 $1/2$、$3/2$。协方差为 $\min(s,t)-st/T=1/2-(1/2)(3/2)/2=1/8$。指定终点改变的是原布朗读数间的共同随机波动，不只改变均值。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

置 $u=T-t$。由 $\log h=-\tfrac12\log(2\pi u)-(y-x)^2/(2u)$ 得
$$
 \frac{\partial_t h}{h}=\frac1{2u}-\frac{(y-x)^2}{2u^2},
 \qquad
 \frac{\partial_x^2h}{h}=\frac{(y-x)^2}{u^2}-\frac1u .
$$
两项按反向热方程相消。空间对数导数为 $(y-x)/u$，故 $dZ_t$ 中 $dW_t$ 的系数是 $Z_t(y-W_t)/(T-t)$。当前位置在终点左边时它为正，与桥漂移向右一致。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

若一致可积，则沿任意 $t_k\uparrow T$，几乎必然趋零会连同一致可积推出 $L^1$ 趋零，于是期望趋零，与恒为一矛盾。等价只对每个 $t<T$ 的前缀分别成立，不能自动传到增加至终点的事件族；整条路径能判断的事件 $\{X_T=y\}$ 在桥律下必真、在原布朗律下概率零。事实上它也可由前缀逼近，正因为密度没有可用的 $L^1$ 极限，不能把前缀结论直接交换到这个极限事件上。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

两种过程均值都是 $(t/T)y$，但确定平移保留方差 $t$；桥的方差是 $t(1-t/T)$，在 $T$ 变为零。线性趋势的斜率 $y/T$ 平方可积，由定理 34.1，确定平移在全时域有严格正的密度。桥对原律则在全时域奇异，只有不含终点的各段前缀可用（35.2）赋权。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

常漂移的导数为零，且 $X_t^x=x+b_0t+\sigma B_t$。式（36.1）给
$$
 \partial_x P_t f(x)=\frac1{\sigma t}\mathbb E[B_t1_{\{B_t>-(x+b_0t)/\sigma\}}]
 =\frac1{\sigma\sqrt t}\varphi\!\left(\frac{x+b_0t}{\sigma\sqrt t}\right),
$$
其中 $\varphi$ 是标准正态密度；后一等号积分用 $\int_z^\infty u\varphi(u)\,du=\varphi(z)$ 及偶对称。直接对 $\Phi((x+b_0t)/(\sigma\sqrt t))$ 求导也得到相同答案。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

用 $\widetilde X_s=X_s^x+\epsilon\gamma_s v$，得到
$u_s^\epsilon=\sigma^{-1}[b(X_s^x)-b(\widetilde X_s)+\epsilon\gamma_s'v]$。
由于 $\gamma$ 和 $\gamma'$ 有界，换测度条件仍满足。$-u_s^\epsilon/\epsilon$ 收敛到 $\sigma^{-1}[\gamma_s Db(X_s^x)v-\gamma_s'v]$，故一阶权重是以此为被积函数的 Itô 积分。取 $\gamma_s=1-s/t$ 便回到（36.1）。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

边界条件给 $\int_0^t\gamma_s'ds=-1$，Cauchy–Schwarz 给 $1\le t\int_0^t|\gamma_s'|^2ds$。等号恰在 $\gamma'$ 几乎处处恒为 $-1/t$ 时成立，此时 $\gamma_s=1-s/t$。常漂移时没有 $Db$ 项，权重方差为 $\|\sigma^{-1}v\|^2\int_0^t|\gamma_s'|^2ds$，所以这条直线实现最小方差（$v=0$ 时各种权重均为零）。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

随机积分权重的期望为零，所以减任一确定常数不会改变（36.1）。取 $a=P_t f(x)$，用 Cauchy–Schwarz 及原证明的随机积分均方界，得到
$|\partial_v P_t f(x)|\le\sqrt{\operatorname{Var}(f(X_t^x))}\|\sigma^{-1}\|\|v\|(t^{-1/2}+L\sqrt{t/3})$。
权重与 $f(X_t^x)$ 不必相互独立。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

令 $g(s)=P_t f(x+s(y-x))$，$0\le s\le1$。定理给它在这一方向可微，而导数绝对值至多 $\|f\|_\infty\|\sigma^{-1}\|\|y-x\|(t^{-1/2}+L\sqrt{t/3})$。一元均值定理给 $|g(1)-g(0)|$ 的同一上界，得到全空间 Lipschitz 常数去掉 $\|y-x\|$ 的因子。不要求 $f$ 连续，因为一开始微分的是概率权重。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

$Q_t=\sigma^2\int_0^t e^{-2\lambda(t-s)}ds=\sigma^2(1-e^{-2\lambda t})/(2\lambda)$，单位初始方向的终点移位为 $e^{-\lambda t}$。由（37.3），最小平方能量是
$2\lambda e^{-2\lambda t}/[\sigma^2(1-e^{-2\lambda t})]$，在 $t\downarrow0$ 时渐近于 $1/(\sigma^2t)$，因此导数最大值的尺度为 $t^{-1/2}$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

终点均值的位移为 $w=(a+tb,b)^{\mathsf T}$。代入例 37.2 的矩阵逆，得到
$$
 w^{\mathsf T}Q_t^{-1}w
 =\frac{12(a+tb)^2}{t^3}-\frac{12(a+tb)b}{t^2}
       +\frac{4b^2}{t}
 =\frac{12a^2}{t^3}+\frac{12ab}{t^2}+\frac{4b^2}{t}.
$$
不能把位置与速度的两个单独能量直接相加；传播后的两个终点方向在 $Q_t^{-1}$ 标定下不正交。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

末端核为 $(t-s,1)^{\mathsf T}$，且 $Q_t^{-1}(1,0)^{\mathsf T}=(12/t^3,-6/t^2)^{\mathsf T}$。所以 $u_*(s)=6/t^2-12s/t^3$。速度位移为 $\int_0^t u_*(s)\,ds=6/t-6/t=0$；位置位移为
$\int_0^t(t-s)u_*(s)\,ds=(6/t^2)(t^2/2)-(12/t^3)(t^3/6)=1$。前半段的正推力累积了位置变化，后半段负推力撤回了速度偏差。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

终点随机差只有 $(0,B_t)$，故 $Q_t=\operatorname{diag}(0,t)$，值域是速度轴。取 $f(x,v)=1_{\{x>0\}}$，因为 $X_t=x$ 恒成立，$P_t f(x,v)=1_{\{x>0\}}$ 仍在 $x=0$ 跳跃。布朗噪声没有借由漂移传入位置。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

固定基点均值 $\mu=e^{At}x$，取 $f(z)=\operatorname{sgn}[w^{\mathsf T}Q_t^{-1}(z-\mu)]$。式（37.2）中的乘积于是变成 $|w^{\mathsf T}Q_t^{-1}G_t|$。括号中为中心高斯，方差 $w^{\mathsf T}Q_t^{-1}w$，故绝对值期望为 $\sqrt{2/\pi}\sqrt{w^{\mathsf T}Q_t^{-1}w}$。使 $\mu$ 跟着初值改动会改变被测试的函数；那计算的是一族不同函数沿不同概率律变化，而不是 $P_t$ 对固定 $f$ 的初值偏导。

</div>


## 第三十八章　布朗桥的反射与越界概率

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

两端到上界的距离都是 1，且 $\sigma^2h=1$，故条件概率为 $e^{-2}$。只看这两个读数不会看到任何一个达到 1，按网格判为未越界；这漏掉了中间上穿后又回零的路径。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

式（38.1）的指数为 $-2\cdot1\cdot(1/2)/2=-1/2$，所以概率 $e^{-1/2}$。若仍条件于相同端点，加常漂移不会改变概率：它影响终点出现的概率，但在给定终点后已被同段的线性插值扣除。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

将过程取相反数，碰下界 $a$ 变成碰上界 $-a$。交换后两端到上界的距离分别是 $x-a,y-a$，故概率为 $\exp[-2(x-a)(y-a)/(\sigma^2h)]$。用的是标准布朗运动的符号对称，或给定两端时桥残差的符号对称。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

要求 $\exp[-2d_1d_2/(\sigma^2h)]\le1/20$，取对数后得到
$$
 h\le\frac{2d_1d_2}{\sigma^2\log20}.
$$
如果端点未固定，则 $d_1,d_2$ 本身随机，也可能有端点已越界。此式只是在给定这一对在界内端点时的约束，不是对它们所有可能值的无条件界。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

此时 $y-x=0$、$y+x-2a=L$。除以自由密度 $p_h(0)$，得
$$
 \sum_{k\in\mathbb Z}\left[
 e^{-(2kL)^2/(2\sigma^2h)}
 -e^{-((2k+1)L)^2/(2\sigma^2h)}
 \right].
$$
每个高斯项的归一化常数都相消。这是留在区间的条件概率；越两面中任一面的概率应当用 1 减去它。

</div>

## 第三十九章　有限网格桥修正与条件模拟

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

每段长 $1/2$，两端离上界都是 $1/2$，故两个 $q_i$ 同为 $\exp[-2(1/2)^2/(1/2)]=e^{-1}$。给定读数后桥段独立，整体越界概率是 $1-(1-e^{-1})^2=2e^{-1}-e^{-2}$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

该中间点与相邻两段的读数都属于条件资料。其一侧的区间已有在界外的端点，至少这一段的 $q_i=1$，所以“不越界概率”的乘积为零。只给定起终点时没有这个信息，中间点仍随机，并未确定一定越界。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

令整体真实越界概率为 $p$。带额外抽签的输出是独立伯努利变量，平均值的方差是 $p(1-p)/n$；平均 $Q_i$ 的方差是 $\operatorname{Var}(Q)/n$。两者差为 $\mathbb E[Q(1-Q)]/n$，当且仅当网格下存在正概率的真正不确定情形 $0<Q<1$ 时严格大于零。两者的均值都是 $p$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

第三段首次越界须前两段都没越界，条件概率为 $(9/10)(2/3)(1/2)=3/10$。整段从未越界再乘第三段也不越界的概率；本题第三段越界与否同为 $1/2$，结果也是 $3/10$。两个事件不同，只是数值碰巧相同。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

中点为 $B_{1/2}-(1/2)B_1$，中心为零，方差为 $1/2-(1/2)^2=1/4$，故服从 $N(0,1/4)$。加入中点后，（39.1）给条件于这个更细网格的越界概率；再用全期望对中点积分，就恢复只给定端点时的越界概率。按（38.1）它是 $e^{-2}$，与计算时有无先引入中点无关。

</div>


## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

精确一步为 $x+bh+\sigma(W_h-W_0)$，布朗增量服从 $\sqrt h G$，所以两种一步分布相同。在常系数下 $L=b\partial_x+(\sigma^2/2)\partial_x^2$，可直接相乘得到 $L^2f=b^2 f''+b\sigma^2 f'''+(\sigma^4/4)f^{(4)}$，恰为 $2\mathcal Af$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

在 0 处 $b(0)=0$，只剩 $\mathcal Af(0)=f^{(4)}(0)/8=1/8$。又 $Lf(x)=-\sin^2 x-\cos x/2$，故 $(Lf)''(0)=-2+1/2=-3/2$；从而 $L^2f(0)=(Lf)''(0)/2=-3/4$，$\tfrac12L^2f(0)=-3/8$。局部差是 $(1/8+3/8)h^2+O(h^3)=h^2/2+O(h^3)$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

两项为 $(Q_h-P_h)P_h+Q_h(Q_h-P_h)$，展开得 $Q_hP_h-P_h^2+Q_h^2-Q_hP_h=Q_h^2-P_h^2$。中间项以相同顺序出现并抵消，不需要交换。每一步的算子差都作用于不同的函数和状态分布；即使算子碰巧交换，也一般要保留转移因子，不能把第一步差直接乘以 $n$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

不能直接套用：函数 $f(x)=\mathbf1\{x>a\}$ 不连续，Euler 一步的六阶导数余项无从使用，精确步的 $L^3f$ 也没有这里假设的有界导数意义。若要控制这种尾概率，可另加平滑性与反集中条件，或用平滑上下包络分析；本章的命题本身不保证同样的一阶。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

四次展开后偶数个 $G$ 的项才保留；$\mathbb E G^2=1,\mathbb E G^4=3$，所以四阶矩为 $b^4h^4+6b^2\sigma^2h^3+3\sigma^4h^2$。若含一个或三个 $G$，会产生半整数次幂，但这些项的期望都是零。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

连续平稳方差 $v=4/(2\cdot2)=1$。显式递推系数 $1-\alpha h=1/2$，平稳方差 $v_h=v/(1-\alpha h/2)=4/3$。若 $h=1$，递推系数为 $-1$，位于稳定边界，噪声方差逐步累加，没有平稳分布。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

方差是非负项的部分和 $\sigma^2h\sum_{\ell=0}^{j-1}a^{2\ell}$。当 $|a|<1$ 时，部分和单调趋于 $\sigma^2h/(1-a^2)=v_h$；在 $a=0$ 时第一步即达到极限，未必严格单调。对固定的正步长，$v_h>v$，所以把步数增加并不能消除这份离散偏差。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

梯形格式的系数为 $(1-3/2)/(1+3/2)=-1/5$，而精确采样为 $e^{-3}>0$。两者平稳时都是 $\mathcal N(0,v)$，所以只比较单点直方图会看不出这种相邻相关的符号差异。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

对充分小的 $h$，有 $j\log(1-\alpha h)=-\alpha T-\alpha^2Th/2+O(h^2)$，故 $a^j=e^{-\alpha T}(1-\alpha^2Th/2+O(h^2))$。将其乘相同初始均值，再减 $e^{-\alpha T}$ 乘该均值，差为 $O(h)$。若初始均值为零，两边均值始终为零，实际差精确是零。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

置 $x_h=\alpha h/2$。共同分母 $(1-x_h/2)(1-x_h)$ 下，$2/(1-x_h/2)-1/(1-x_h)-1$ 的分子为
$2(1-x_h)-(1-x_h/2)-(1-x_h/2)(1-x_h)=-x_h^2/2$。
故 $2v_{h/2}-v_h-v=-v x_h^2/[2(1-x_h/2)(1-x_h)]$。首项为 $-v\alpha^2 h^2/8$，在稳定的正步长区间内严格偏低。

</div>


## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

(42.2) 给变换坐标的误差上界 $e^{L_gT}\epsilon$，再用 $\Phi$ 的 Lipschitz 常数 $C$ 得原坐标上界 $Ce^{L_gT}\epsilon$。若 $b=0$，$g=0$，变换坐标就是原驱动加同一个初值，故指数因子可换成 1。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

扩散项为 $(2+\sin X_t)dW_t$，Itô 漂移为 $(2+\sin X_t)\cos X_t/2$，在 0 等于 1。普通方程的漂移是 Stratonovich 记法下的漂移；换成 Itô 表达式时，二次变差给了额外项。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

$W_t\sim N(0,t)$，$\mathbb E e^{W_t}=e^{t/2}$，两者的期望分别为 $x_0e^{t/2}$、$x_0$。第二个是零漂移的 Itô 解；$t>0,x_0>0$ 时两期望不同。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

每段长 $h_i$，独立高斯增量的平方方差是 $2h_i^2$，总方差为 $2\sum_i h_i^2\le2T|\pi|$；总均值为 $\sum_i h_i=T$，所以平方和均方收敛到 $T$。有限和的精确差是平方和的一半，故极限为 $T/2$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

普通链式意义的 Stratonovich 写法是 $df(X)=f'(X)b(X)\,dt+f'(X)\sigma(X)\circ dW$。Itô 写法的同一漂移须加 $[f'(X)\sigma(X),W]_t$ 的半个密度，即 $\tfrac12(f''(X)\sigma(X)+f'(X)\sigma'(X))\sigma(X)$。直接用 (42.3) 的 Itô 公式也给相同结果。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

两条水平边的 $dy=0$；右边向上贡献 $(a+u)v$，左边向下贡献 $-av$，故总和为 $uv$。先竖后横会反过来沿同一矩形，故积分变成 $-uv$。平移 $(a,b)$ 不影响这两种带符号的答案。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

每段两个分量独立零均值，增量积的均值为零、平方期望为两个长度方差的乘积 $h_i^2$。不同段独立，交叉项期望为零，故末端方差为 $\sum_i h_i^2$。某个过程可能中途偏离很大最后又回去，仅控末端不能直接控制最大偏离；利用部分和是鞅，Doob 均方最大不等式给网格最大平方期望至多末端方差的四倍。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

每圈边长 $\sqrt{T/n}$，周长 $4\sqrt{T/n}$；总周长 $4\sqrt{nT}$ 发散，但每圈的最大位移仍趋零。每圈面积为 $T/n$，总面积增量为 $T$。所以一致路径误差、总变差和积分面积各有自己的尺度。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

$V_1V_2f=f_{xy}+f_z+xf_{xz}$，而 $V_2V_1f=f_{yx}+xf_{zx}$；二阶偏导可交换，差为 $f_z$。所有圈反向会使 $\alpha(t_{i+1}-t_i)$ 逐段换成相反数，故漂移修正从 $\alpha t$ 变成 $-\alpha t$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

写 $\Delta W_i^1=A_i,\Delta V_i=B_i$，两个独立 $N(0,h_i)$ 增量使交叉积为 $\rho A_i^2+\sqrt{1-\rho^2}A_iB_i$。均值 $\rho h_i$，中心化后方差为 $2\rho^2h_i^2+(1-\rho^2)h_i^2=(1+\rho^2)h_i^2$，两个中心项的交叉期望为零。网格中心部分和是鞅，其最大值依概率趋零；故式 (43.1) 第二项趋于 $\rho t/2$，第一项仍趋于 Itô 积分。直线极限为 $\int_0^t W^1_s\,dW^2_s+\rho t/2$。小圈贡献的 $\alpha t$ 不变，新极限再加 $\alpha t$。

</div>


## 第四十四章　看着一段没碰零的布朗路径，前后两个零点在哪里

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

按定义换序（非负被积函数），
$$
\int_0^\infty e^{-s g}U(dg)
=\int_0^\infty \mathbb E e^{-s T_\ell}\,d\ell
=\int_0^\infty e^{-\ell\sqrt{2s}}\,d\ell
=\frac1{\sqrt{2s}}.
$$
而 $\int_0^\infty e^{-sg}(2\pi g)^{-1/2}dg=1/\sqrt{2s}$，由伽马积分 $\Gamma(1/2)=\sqrt\pi$。二者相符。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

$\operatorname{Beta}(1/2,1/2)$ 的均值为 $1/2$、方差为 $1/8$（也可代 $x=\sin^2 u$ 积分），故 $\mathbb E G_t=t/2$、$\operatorname{Var}(G_t)=t^2/8$。$\Pr(G_t\le t/4)=(2/\pi)\arcsin(1/2)=1/3$。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

固定 $d>t$，对 $g\in(0,t)$ 积分，令 $w=\sqrt{g/(d-g)}$，则 $g^{-1/2}(d-g)^{-3/2}dg=2\,dw/d$，故
$$
p_{D_t}(d)=\frac{\sqrt{t}}{\pi d\sqrt{d-t}},\quad d>t.
$$
以 $x=t/d$ 换元得到 $1/[\pi\sqrt{x(1-x)}]$，$0<x<1$。所以 $t/D_t$ 与 $G_t/t$ 同为弧正弦分布，但彼此并不独立。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

$D_t>t+h$ 等价于 $t/D_t<t/(t+h)$，故概率为 $(2/\pi)\arcsin\sqrt{t/(t+h)}$。当 $h$ 大时为 $2\sqrt t/(\pi\sqrt h)$ 的首项，积分于 $h$ 发散，因此 $\mathbb E(D_t-t)=\infty$；这也与对每个年龄固定的余量尾律相符。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

给定 $G_t=g$、$a=t-g$，比例 $V=a/(a+R)$。对 $0<v<1$，事件 $V\le v$ 等价于 $R\ge a(1/v-1)$，条件概率为 $\sqrt v$。这是 $\operatorname{Beta}(1/2,1)$，均值 $1/3$，而且条件分布不含 $g$，所以 $V$ 与 $G_t$ 独立。原来的时间余量 $R$ 并没有因此与 $G_t$ 独立。

</div>

## 第四十五章　只知道最后零点，与知道前后零点，看到的高度不同

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

Rayleigh 标准高度的平方是均值二的指数变量，所以 $\mathbb E[B_t^2\mid G_t=g]=2(t-g)$。而 $\mathbb EG_t=t/2$，平均得 $2(t-t/2)=t$，与标准布朗运动的二阶矩一致。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

取反整条布朗轨迹不改律，保留全部零点及高度绝对值，却把符号反转。对 $(G_t,D_t,|B_t|)$ 的任何可测事件 $A$，与正号、负号相交的概率相同；因为 $B_t=0$ 概率为零，两者都等于 $\Pr(A)/2$，故独立且两号各半。单有总体均值零只提供一个平均约束，并没有比较每个此类事件内部的两种符号权重。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

该高度平方是三个独立、方差 $v=(t-g)(d-t)/(d-g)$ 的中心高斯平方之和，故条件期望为 $3v$。若 $t$ 取游程中点，则 $v=(d-g)/4$，所求为 $3(d-g)/4$。这是由密度取出的条件版本，不是对概率为零的精确端点事件直接取比值。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

令 $a=t-g$。相乘后对 $x>0$ 积分，
$$
p_{R\mid g}(r)
=\frac1{a\sqrt{2\pi}\,r^{3/2}}\int_0^\infty
x^2 e^{-x^2(1/a+1/r)/2}\,dx
=\frac{\sqrt a}{2(a+r)^{3/2}}.
$$
最后用 $\int_0^\infty x^2 e^{-x^2/(2v)}\,dx=\sqrt{\pi/2}\,v^{3/2}$。从 $r$ 积到无穷给 $\sqrt{a/(a+r)}$，与按游程跳长得到的结果相同。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

给定两个确定零端点、没有吸收约束的桥在中间为 $\mathcal N(0,v)$，故绝对值二阶矩为 $v$。若已知是同一段游程，两端之外的内部不能再有零点，条件绝对值才有 Maxwell 型密度，二阶矩 $3v$。任意内部时刻 $v>0$，两个矩不同，已足以排除把两种条件律混用。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

正半轴的密度为 $2p\varphi_t(y)$，所以正号概率为 $p$，而 $EX_t=(p-q)E|W_t|=(2p-1)\sqrt{2t/\pi}$。$p=1/2$ 给对称普通布朗分布，零均值；$p=1$ 全为正（正时刻零概率处除外），均值是反射过程的半正态均值。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

在 $x>0,y<0$ 时，尚未到零不可能到达终点，这一侧密度为 $2q\varphi_t(x+|y|)$。积分得 $2q[1-\Phi(x/\sqrt t)]$。普通反射原理给时间 $t$ 内碰零概率 $2[1-\Phi(x/\sqrt t)]$；若碰过零，给包含终点的新游程赋负号的条件概率为 $q$，两者相乘即上述结果。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

（46.2）的一阶根号项系数为 $p a_+-q a_-$，若非零，除以 $t$ 后发散；若为零，局部本来线性，两侧二阶导数均零，故商趋零。$f(x)=x$ 附近的斜率都是一，只在 $p=q=1/2$ 时配平。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

共享同一个反射路径，每段游程用同一个均匀数 $U$，在 $U\le p_i$ 的模型给正号，否则给负号。阈值有序，因而两条路径在每段都按所述顺序排列；零点和初始不碰零段也一致。无符号路径的体积与时间全被保留，所以各自的游程区间长度律没有任何变化。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

令 $w(x)$ 为给定测度的分段密度。两点同侧时，核由 $y-x$ 的偶函数及 $|x|+|y|$ 的项构成，交换对称，$w$ 也同值。若 $x>0>y$，两个方向的核分别为 $2q\varphi_t(x+|y|)$ 和 $2p\varphi_t(x+|y|)$；乘起点的权重后均为 $2pq\varphi_t(x+|y|)$。故 $w(x)k_t(x,y)=w(y)k_t(y,x)$，积分且用核总质量一得测度不变。但该测度在实轴上质量无穷，不能据此归一化得到平稳概率分布。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

此时 $c_+=c_-=\lambda+s$，式（47.2）分子的因子为 $(\lambda+s)^{-1/2}$，分母为 $(\lambda+s)^{1/2}$，结果 $\lambda/(\lambda+s)$。指数时钟的拉普拉斯变换也是此值，因为指数中的占用量正好 $sT$。两侧加同样的罚率看不见 $p$。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

（47.4）左边为 $1-sER+s^2 ER^2+O(s^3)$。右边分子为 $1-ps/2+3ps^2/8+O(s^3)$、分母为 $1+ps/2-ps^2/8+O(s^3)$，相除得 $1-ps+(p+p^2)s^2/2+O(s^3)$，故方差 $pq/2$。另外每个正时刻在正侧概率为 $p$，把指示量积分后再取均值得 $E A_t^+=pt$，也可独立求均值。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

$P(H\le h)=2\arctan(h)/\pi$，其唯一中位数是一。$R=p^2/(p^2+q^2 H^2)$ 是 $H$ 的单调递减函数，故中位数为 $p^2/(p^2+q^2)$。在 $p=3/4$ 时，该值是 $9/10$，均值为 $3/4$。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

给所有游程改号，把 $p$ 改成 $q$，固定时长正侧比例也变为旧负侧比例 $1-R$。公式中 $f_q(r)=f_p(1-r)$，验证了同一变换。$p=0$ 时只取负侧，$R=0$；$p=1$ 时只取正侧，$R=1$，都是退化分布。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

由密度，$r\downarrow0$ 时 $f_p(r)\sim(q/(\pi p))r^{-1/2}$，$r\uparrow1$ 时 $f_p(r)\sim(p/(\pi q))(1-r)^{-1/2}$。积分给
$$
 P(R\le\epsilon)\sim\frac{2q}{\pi p}\sqrt\epsilon,\qquad
 P(R\ge1-\epsilon)\sim\frac{2p}{\pi q}\sqrt\epsilon.
$$
正侧近乎全占与负侧近乎全占的概率之比趋于 $(p/q)^2$。两边都有平方根尾，偏斜改变的是常数及其比例，而非尾指数。

</div>


## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

对 $x>0$，
$E_{\mathbb Q_x}[1/R_T]=\int_0^\infty y^{-1}q_T(x,y)\,dy=x^{-1}\int_0^\infty p_T^+(x,y)\,dy=S_T(x)/x$。
其极限为 $\sqrt{2/(\pi T)}$。直接在 $q_T(0,y)$ 上积掉一个 $y$ 也得到这个值，乘 $\sqrt{\pi T/2}$ 正好为 1。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

令 $t=T$，把 $S_0(y)=1$ 代入，入口密度成为 $y e^{-y^2/(2T)}/T$。因此 $P(M_T<a)=1-e^{-a^2/(2T)}$；等价地 $M_T^2/(2T)$ 是均值为一的指数变量，所以 $E M_T^2=2T$。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

事件“路径的零时刻值为零”在 $\mathcal M_T$ 下概率 1，在任一正初值条件律下为 0，故 $\sup_A|P(A)-Q(A)|=1$。弱收敛只要求有界连续路径函数的期望收敛，这个事件的指示函数不连续；固定正时刻是连续的坐标映射，其边缘弱收敛完全相容。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

$\bigl(T^{-1/2}R_{Ts}\bigr)$ 在 $\mathbb Q_0$ 下是单位时间尺度的同一个三维 Bessel。权重 $\sqrt{\pi T/2}/R_T$ 在新尺度上写成 $\sqrt{\pi/2}/(R_T/\sqrt T)$，恰等于单位长度的 Imhof 权重。因此缩放后得到 $\mathcal M_1$。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

记 $\phi$ 为标准正态密度、$v=T-s$。漂移为
$2\phi(x/\sqrt v)/[\sqrt v\{2\Phi(x/\sqrt v)-1\}]$。
当 $v\to\infty$、$x$ 固定，分子与分母中的正态函数可在零点展开，漂移趋于 $1/x$。这是三维 Bessel 的漂移，符合第 29 章的长期存活条件极限；只要要求还活很久，中间高度便继续被加权。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

每个高斯桥坐标的方差为 $s(1-s/T)$，只有第一个坐标的均值是 $(s/T)y$。所以条件均值为
$3s(1-s/T)+(s/T)^2y^2$。用 $E Y^2=2T$ 平均，得 $3s(1-s/T)+2s^2/T=3s-s^2/T$。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

两点的共同协方差矩阵为 $(T/9)\begin{pmatrix}2&1\\1&2\end{pmatrix}$，因为对角线 $s(1-s/T)$ 为 $2T/9$，且 $T/3-(T/3)(2T/3)/T=T/9$。对第一个坐标加均值 $(y/3,2y/3)$，另两个坐标均值为零，三组独立地抽取；各时刻把三分量取欧氏范数即可。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

抽截断的 Rayleigh 变量 $Y$，即按 $Y\le\epsilon$ 条件取样，再用一个独立的三维桥做（49.1）。同一个桥的范数给正游程；两条路径的一致差至多 $Y\le\epsilon$。该端点事件本身的概率为 $1-e^{-\epsilon^2/(2T)}$。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

给定 $M_T=Y$，$M_T^2=Y^2$ 是常数，故条件协方差确为零。但无条件协方差还含 $E[M_s^2\mid Y]$ 与 $Y^2$ 的协方差，它等于 $(s/T)^2\operatorname{Var}(Y^2)=(s/T)^2(2T)^2=4s^2$。遗漏的是共同随机端点导致的相关性。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

固定 $s>0$ 时，轴向确定距离 $(s/T)y$ 趋于无穷，范数相对此距离的一阶波动是轴上的桥坐标，故极限为 $N(0,s(1-s/T))$。在全区间上该确定距离在 $s=0$ 恒为零，不能以同一个正下界展开。证明分别在离开零点的紧时间段展开、在靠近零点的一段用桥路径的连续性控制，才能得到一致路径极限。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

$dA=(XdY-YdX)/2$，故 $d[X,A]=-Y\,ds/2$、$d[Y,A]=X\,ds/2$，因 $d[X,Y]=0$。平方得到 $d[A]=(X^2+Y^2)\,ds/4$。两个交叉导数项 $\partial_{xa}$ 与 $\partial_{ya}$ 在提出 $e^{i\lambda a}$ 后给 $-i\lambda y\partial_x/2+i\lambda x\partial_y/2$，即旋转项。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

两个交叉积分的协变差为零，由等距
$$
\mathbb E A_t^2=\tfrac14\int_0^t (s+s)\,ds=t^2/4.
$$
均值为零。特征函数展开为 $1-\lambda^2t^2/8+O(\lambda^4)$，负的二阶导数也是 $t^2/4$。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

布朗缩放令 $A_t$ 同分布于 $tA_1$。两个坐标都乘 $\sigma$ 时，位置和增量各乘一次，故面积同分布于 $\sigma^2t A_1$。特征函数为 $1/\cosh(\lambda\sigma^2t/2)$。端点是一个坐标值，尺度为 $\sigma\sqrt t$，不含两次乘积。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

反射保留 $|B_t|$、保持布朗运动的律，却将 $A_t$ 变为 $-A_t$，故变换等于其复共轭。积分终点密度相当于令径向参数 $a=0$，得总质量 $1/\cosh(kt)$；也可直接对方差为 $\tanh(kt)/k$ 的高斯密度积分。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

分母为 $1+at+k^2(t^2/2+at^3/6)+O(k^4)$，其中 $k^2=\lambda^2/4$。倒数后取负的二阶导数，得到
$$
\mathbb E[A_t^2e^{-a|B_t|^2/2}]
=\frac{t^2/4+at^3/12}{(1+at)^2}.
$$
交换微分和期望可用平方可积性，因为径向权重不超过一。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

$|z|^2=5$，给终点的方差为 $(4+10)/12=7/6$；终点零时是 $4/12=1/3$；无条件时是 $4/4=1$。这些差别不能用面积条件均值不同来解释，三个均值都是零。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

要使均方根不超过 $0.1$，均方上界须不超过 $0.01$。当 $|z|=2$，要求 $m\ge 5/(0.02\pi^2)$，最小整数为 $26$。$z=0$ 时改为 $m\ge1/(0.02\pi^2)$，最小整数为 $6$。这是用积分上界选出的最小整数，不一定是精确尾和条件下的最小整数。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

$G\mapsto-G$ 保持桥律和面积 $A_t^0$，但将附加线性量翻号，故乘积期望为零。每个坐标的时间积分方差为
$$
\int_0^t\int_0^t(\min(u,v)-uv/t)\,du\,dv=t^3/3-t^3/4=t^3/12.
$$
两坐标独立，权重为 $z_2/t,-z_1/t$，故线性量方差为 $t|z|^2/12$。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

$|B_t|^2/t$ 为 $\chi_2^2$，所以指数项对终点平均为 $1/[1+(b\coth b-1)]=1/(b\coth b)$。再乘 $b/\sinh b$ 得 $1/\cosh b$；$b=0$ 时由连续性得一。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

逐段将位置写为 $B_{t_j}$ 加从零开始的相对路径，常量项的面积贡献为 $B_{t_j}\wedge\Delta B_j/2$，另有该段相对面积。给定网格，各段剩余是独立的布朗桥（各段增量原本独立，段内桥与该段末增量独立）。每段相对面积的条件均值为零，故条件均值只剩网格多边形式。每段相对面积的条件方差为 $(h_j^2+h_j|\Delta B_j|^2)/12$，独立相加即得全程条件方差。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**解 52.1。** 由 $A_{T_t}=t$ 得 $t-T_t=\theta L_{T_t}^0(B)$，而钟的变量替换把右项认作 $\int_0^t\mathbf1\{X_v=0\}\,dv$。正测度的点集并不必然含区间。若 $X$ 在一段开时间内始终为零，严格递增且连续的 $T$ 会把它映成原时间中的开区间，布朗路径不能在整个区间恒为零。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**解 52.2。** 右出口概率分别为 $1/2$ 与 $3/4$。平均时间从 $x=0$ 出发为 $4+(1/2)\cdot2=5$；从 $x=1$ 出发为 $4-1+(1/2)\cdot(2-1)=7/2$。出口概率没有受时钟加时影响，平均出界时间却包含正的局部时项。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**解 52.3。** 零点两侧斜率分别为 $f'(0+)=-b,f'(0-)=b$，故 $Gf(0)=-b/\theta$。零点之外二阶导数为 $b^2e^{-b|x|}$，故 $Gf(x)=b^2e^{-b|x|}/2$。局部鞅公式允许这些有界分段项及斜率跳跃；但两侧的生成元极限为正的 $b^2/2$，不等于负的零点值，因此不满足用于连续生成元值的接口条件。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**解 52.4。** 离开零点时 $f''=2$；零点的斜率差为 $2\theta$，除以 $2\theta$ 同样为一。若 $\tau$ 是有界区间的首次退出时间，则
$$
X_{t\wedge\tau}^2+\theta|X_{t\wedge\tau}|-x^2-\theta|x|-(t\wedge\tau)
$$
是鞅。局部鞅在这里可以取期望，因为停止在有界区间后随机积分系数有界，而 $t$ 有限。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**解 52.5。** 用停止的布朗鞅有 $2p-(1-p)=0$，故右出口概率 $p=1/3$。原钟的平均出口时间等于 $\mathbb E B_\rho^2=(1/3)4+(2/3)1=2$；由 Tanaka，$\mathbb E L_\rho^0(B)=\mathbb E|B_\rho|=(1/3)2+(2/3)1=4/3$。因此新钟上的平均时间为 $2+4\theta/3$。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**解 53.1。** $\kappa=\sqrt{2\lambda}=2$。指数时刻值为 $\lambda\theta e^{-\kappa|x|}/(\kappa+\theta\lambda)=e^{-2|x|}/2$，所以从零出发为 $1/2$，而从一出发为 $e^{-2}/2$。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**解 53.2。** 对 Lebesgue 部分，第一项积分为 $2/\kappa^2=1/\lambda$，第二项扣去 $(2/\kappa^2)[\theta\lambda/(\kappa+\theta\lambda)]e^{-\kappa|x|}=\theta e^{-\kappa|x|}/(\kappa+\theta\lambda)$。原子贡献恰是这里扣掉的数，所以总积分为 $1/\lambda$；若忽略原子，缺失的正是零点的折扣占用。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**解 53.3。** 记 $g=R_\lambda^{\,B}f$。由正的布朗 resolvent 核和 $f$ 非负且不恒零，有 $g(0)>0$。由于 $f(0)=0$，第 53.2 节的修正为 $-\theta\lambda g(0)e^{-\kappa|x|}/(\kappa+\theta\lambda)$，对任何有限 $x$ 都严格为负。即便从远处出发，也仍有在折扣时间尺度内到达零点的正机会，所以只在零点加时会影响随后的得分。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**解 53.4。** 由 $\operatorname{erfc}(z)=1-2z/\sqrt\pi+O(z^3)$，有 $1-p_0(t)\sim(2b/\sqrt\pi)\sqrt t$。在定理的积分表示中令 $s=y/\sqrt t$，得
$$
\sqrt t\,p_0(t)=\frac2{\sqrt\pi}\int_0^\infty e^{-y^2/t-2b y}\,dy
\longrightarrow\frac1{b\sqrt\pi}.
$$
支配函数可取 $e^{-2by}$，代入 $b=\sqrt2/\theta$ 即 $p_0(t)\sim\theta/\sqrt{2\pi t}$。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**解 53.5。** 分两侧积分分部，$-\frac12\int_{\mathbb R\setminus\{0\}}g f''$ 等于 $\frac12\int f'g'+\frac12 g(0)(f'(0+)-f'(0-))$。而零点原子给 $-\theta g(0)Gf(0)=-\frac12g(0)(f'(0+)-f'(0-))$，恰抵消该边界项。剩下的二次型没有对零点另计导数，且对换 $f,g$ 不变。

</div>

## 第五十四章

[返回第五十四章习题](54_continuous_local_martingale_bracket_and_ito_formula.md#习题)

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**解 54.1。** 布朗运动的括号为 $[B]_t=t$，所以定理 54.1 的停止公式给出 $[M]_t=t\wedge\tau$。对 $f(x)=x^2$ 用定理 54.5，
$$
(M\cdot M)_t=\frac12\big(M_t^2-t\wedge\tau\big).
$$
因 $|M_s|\le1$，$\mathbb E\int_0^t M_s^2\,\mathrm d[M]_s\le t$，故这个积分是真鞅，其期望为零。于是 $\mathbb E M_t^2=\mathbb E(t\wedge\tau)$。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**解 54.2。** 因 $M$ 的独立高斯增量均值为零、在 $[s,t]$ 上的方差为 $t^2-s^2$，$M^2-t^2$ 是鞅。故 $[M]_t=t^2$。括号等式给出
$$
[Y]_t=\int_0^t s^2\,\mathrm d(s^2)=\frac{t^4}{2}.
$$
对确定的阶梯权重，积分是独立正态增量的确定线性组合，均值为零，方差为相应的加权方差和。以阶梯逼近 $s$，在 $L^2$ 中取极限可得到特征函数的收敛，因此 $Y_t$ 服从 $N(0,t^4/2)$，$t=0$ 时是零点质量。对等距用极化，用常值一的积分表示 $M_t$，得到
$$
\operatorname{Cov}(Y_t,M_t)=\int_0^t s\,\mathrm d(s^2)=\frac{2t^3}{3}.
$$

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**解 54.3。** $K$ 的 Lebesgue 测度为零，故按长度看 $H$ 几乎处处为 $7$。而 $[M]=C$，$C$ 对应的 Stieltjes 测度全部集中在 $K$ 上，故 $\mu_{[M]}$ 下 $H$ 几乎处处为 $3$。停止后应用积分等距知，$H-3$ 的积分二阶矩为零，再让停止界趋于无穷，得到 $H\cdot M=3M$。其括号为 $\int_0^t H_s^2\,\mathrm dC(s)=9C(t)$。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**解 54.4。** $H$ 可写成 $\mathbf1_{\{0<s\le\sigma\}}-\mathbf1_{\{0<s\le\tau\}}$，两项都左连续适应，因而可预测。两项分别用推论 54.3 的停止等式，得到 $H\cdot M=M^\sigma-M^\tau$。因 $H^2=H$，其括号为
$$
\int_0^t\mathbf1_{\{\tau<s\le\sigma\}}\,\mathrm d[M]_s
=[M]_{t\wedge\sigma}-[M]_{t\wedge\tau}.
$$
若两个停止括号相同，则结果为零起点零括号的连续局部鞅，故 $M^\sigma=M^\tau$ 不可区分。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**解 54.5。** 令 $f(x,y)=e^{x-3y/2}$，题中过程 $Z_t=f(X_t,D_t)$。有 $f_x=f_{xx}=f$ 及 $f_y=-3f/2$。因为三份有限变差测度 $\mathrm dV,\mathrm dD,\mathrm d[M]$ 都是 $\mathrm dC$，式（54.3）的有限变差系数为 $1-3/2+1/2=0$，故 $Z_t=1+\int_0^t Z_s\,\mathrm dM_s$。要确认真鞅，用 $Z_t=e^{B_{C(t)}-C(t)/2}$。对 $s\le t$，$B_{C(t)}-B_{C(s)}$ 独立于 $\mathcal F^B_{C(s)}$，服从方差为 $C(t)-C(s)$ 的中心正态（方差为零时等于零）。其指数减半方差后的期望为一，所以 $\mathbb E[Z_t\mid\mathcal F^B_{C(s)}]=Z_s$，且 $\mathbb E Z_t=1$。

</div>
