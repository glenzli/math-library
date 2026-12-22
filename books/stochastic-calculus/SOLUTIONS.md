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
