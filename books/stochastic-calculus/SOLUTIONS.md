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
