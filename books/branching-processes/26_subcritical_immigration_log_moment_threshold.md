# 第二十六章　亚临界移民过程的对数矩门槛

每一代新到的人数可以很少，也可能偶尔大到连平均数都没有。虽然单个谱系迟早消失，一批足够大的输入仍可能在很久以后留下后代。要判断当前人数有没有平稳分布，关键不是问全部旧批次贡献了多少期望人数，而是问会不会有无限多个旧批次留下任何后代。本章先按到达年龄把这些事件分开，再由它们的概率之和推出平稳性、收敛和逃离有限集合三件不同的事。

## 单个谱系的生存率夹在两个几何序列之间

设 $X_0$ 取有限非负整数值，之后每代满足
$$
X_{t+1}=I_{t+1}+\sum_{i=1}^{X_t}\xi_{t+1,i}.
$$
两组随机变量分别独立同分布，彼此独立，并与 $X_0$ 独立。子代数 $\xi$ 和移民数 $I$ 都取有限非负整数值，但只要求子代均值满足 $0<m=\mathbb E\xi<1$。令 $Z_j$ 是一个祖先在第 $j$ 代的后代数，$Z_0=1$；写 $q_j=\mathbb P(Z_j>0)$、$a=\mathbb P(\xi\ge1)$。条件期望递推得 $\mathbb EZ_j=m^j$，故 $q_j\le m^j$。若每次都在有子代时沿着预先指定的第一个子代走，则能走过 $j$ 代的概率是 $a^j$。这是一条足以存活的路径，所以
$$
a^j\le q_j\le m^j,\qquad 0<a\le m<1.
\tag{26.1}
$$
不需要知道 $q_j$ 的精确渐近式。上下界纵使有不同的衰减率，也足以判断出现无限多个旧批次的可能性。

## 到达批次的年龄与对数矩

在一组彼此独立的批次上构造 $I_j$（各与 $I$ 同分布），令
$$
B_j=\sum_{i=1}^{I_j} Z_j^{(i,j)},\quad
r_j=\mathbb P(B_j>0)=\mathbb E[1-(1-q_j)^I],\quad
W_n=\sum_{j=0}^{n-1} B_j.
\tag{26.2}
$$
$Z_j^{(i,j)}$ 是独立谱系，且都与到达数独立。$B_j$ 表示一个已到达 $j$ 代的批次今天的贡献。按谱系展开更新式，从 $X_0=0$ 出发时 $X_n$ 与 $W_n$ 同分布。不同终点的 $W_n$ 在这里共用的是年龄标签，不是原过程里的日历标签。

对任意整数 $k\ge0$、$0\le q\le1$，联合界与 $(1-q)^k\le e^{-kq}$ 给出
$$
(1-e^{-1})\min(1,kq)\le 1-(1-q)^k\le\min(1,kq).
\tag{26.3}
$$
左界用到 $1-e^{-u}\ge(1-e^{-1})u$ 在 $0\le u\le1$ 的凹性和在 $u\ge1$ 的单调性。再固定 $0<b<1$。对 $k\ge1$，设 $J=\lfloor\log k/|\log b|\rfloor$，则
$$
\sum_{j=0}^{\infty}\min(1,kb^j)=J+1+\frac{kb^{J+1}}{1-b}.
\tag{26.4}
$$
前 $J+1$ 项都是一，之后是等比级数；末项不超过 $1/(1-b)$。因此该和有只依赖 $b$ 的正常数上下界乘 $\log(1+k)$，对 $k=0$ 两边也都为零。结合 (26.1)–(26.3)，可先用 $b=a$ 作下界、$b=m$ 作上界，再以 Tonelli 定理对 $I$ 积分。结果是
$$
\sum_{j=0}^{\infty}r_j<\infty
\quad\Longleftrightarrow\quad \mathbb E\log(1+I)<\infty.
\tag{26.5}
$$
一个大小为 $k$ 的输入无须让当前人数一直很高，只要能让大约 $\log k$ 个年龄层各有显著存活机会，就会出现在这个判据里。

**定理 26.1（平稳分布、收敛与逃离）。** 在 $0<m<1$ 下，过程存在平稳概率分布，当且仅当 $\mathbb E\log(1+I)<\infty$。存在时它唯一，等于 $W=\sum_{j\ge0}B_j$ 的分布，从任一初始概率分布出发在全变差中收敛。不存在时，对每个有限 $K$ 有 $\mathbb P(X_n\le K)\to0$。

**证明。** 当 $\sum_j r_j<\infty$ 时，第一 Borel–Cantelli 引理给出几乎处处只有有限多个 $B_j>0$。每个批次贡献都有限，因此 $W$ 有限。令 $f(z)=\mathbb E z^\xi$、$G(z)=\mathbb E z^I$。独立批次的概率生成函数相乘，取 $n\to\infty$ 得
$$
H(z)=\mathbb E z^W=\prod_{j=0}^{\infty}G\big(f^{\circ j}(z)\big),
\qquad 0\le z\le1,\quad f^{\circ 0}(z)=z.
$$
从该分布走一步的生成函数为 $G(z)H(f(z))$，按上式移位就是 $H(z)$，所以它平稳。

从 $x$ 个祖先起步的第 $n$ 代总数可耦合为 $W_n+Z_n^{(x)}$，其中 $\mathbb P(Z_n^{(x)}>0)\le\min(1,xm^n)$。只要这一支为空且 $B_j=0$ 对所有 $j\ge n$ 成立，它就与 $W$ 相等。全变差距离按所有事件的概率之差取上确界，故
$$
d_{\mathrm{TV}}\big(\mathcal L(X_n\mid X_0=x),\mathcal L(W)\big)
\le\min(1,xm^n)+\sum_{j=n}^{\infty}r_j.
\tag{26.6}
$$
对随机初值，将右端第一项改为 $\mathbb E\min(1,X_0m^n)$，它由有界收敛趋零，无须假定 $\mathbb EX_0<\infty$。若初值本来服从另一平稳分布，全变差收敛迫使它等于 $\mathcal L(W)$。

若 $\sum_j r_j=\infty$，年龄批次相互独立，第二 Borel–Cantelli 引理给出无限多个 $B_j>0$。每个正贡献至少为一，所以 $W_n\uparrow\infty$ 几乎处处成立。任意初值的第 $n$ 代还有非负的初始谱系贡献，因而 $\mathbb P(X_n\le K)\le\mathbb P(W_n\le K)\to0$。平稳概率分布不可能在每个有限集合上都给零质量。以上耦合只为比较分布；第一种情况不能据此断言日历时间上的 $X_n$ 几乎处处收敛。

## 有平稳分布，不等于有平稳均值

用 Tonelli 定理先按年龄把期望加起来，可得 $\mathbb EW=\mathbb E I/(1-m)$，允许等号两边都是无穷。当 $\mathbb E I$ 无穷但对数矩有限时，人数仍然几乎处处有限。若另有 $\mathbb E I^\gamma<\infty$ 且 $0<\gamma\le1$，由 $\min(1,Iq_j)\le(Iq_j)^\gamma$ 得
$$
\sum_{j=n}^{\infty}r_j\le\frac{\mathbb E I^\gamma}{1-m^\gamma}m^{\gamma n}.
\tag{26.7}
$$
这给出截断旧批次的误差界；反过来，只有对数矩时不能用此式假定一个不存在的正阶矩。边界 $m=0$ 则完全不一样：子代数恒为零，第一步以后 $X_n=I_n$，平稳分布不需要任何矩条件。若关心平稳分布的尾而不只是其存在性，[下一章](27_bernoulli_branching_and_heavy_immigration_tails.md) 在伯努利子代模型里计算旧批次各占多少。

## 习题

<div data-mb-exercise="ch26-ex01">

设 $\mathbb P(\xi=2)=1/4$、$\mathbb P(\xi=0)=3/4$。计算 $q_2$，并和 (26.1) 在 $j=2$ 的两端比较。

</div>

<div data-mb-exercise="ch26-ex02">

令 $\mathbb P(I\ge k)=k^{-1/2}$，$k\ge1$。判断平稳分布、平稳均值分别是否存在；给出从空态出发的一个几何型全变差上界。

</div>

<div data-mb-exercise="ch26-ex03">

令 $\mathbb P(I=\lceil e^k\rceil)=C/k^2$，$k=1,2,\ldots$，$C$ 使概率和为一。比较 $m=1/3$ 与 $m=0$ 时的结论。

</div>

<div data-mb-exercise="ch26-ex04">

设子代数服从参数 $m$ 的伯努利分布、移民数服从参数 $\beta>0$ 的 Poisson 分布。求从空态出发第 $n$ 代和平稳状态的分布。

</div>

<div data-mb-exercise="ch26-ex05">

设 $I=1$、$m=1/3$，从 $x=2$ 起步。在不指定整个子代分布时，算出 (26.6) 给出的界。若子代恰好是伯努利分布，再求空态第 $n$ 代和平稳状态均值之差。

</div>

## 延伸阅读

[《Limit theorems for the simple branching process allowing immigration, I. The case of finite offspring mean》](https://doi.org/10.2307/1426767) 给出有限子代均值下移民分支过程的极限定理。第十五章的有限均值情形可用均值递推读出不同模型的尺度；本章的年龄分解先解决没有这个递推可用时的存在性问题。
