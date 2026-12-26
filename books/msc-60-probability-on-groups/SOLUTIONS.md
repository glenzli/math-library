# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1。** 在第一个卷积中只有 $h=a$ 的项非零，所以 $(\delta_a*\nu)(g)=\nu(a^{-1}g)$。在第二个卷积中，$\delta_a(h^{-1}g)$ 等于 $1$ 的条件是 $h=ga^{-1}$，所以 $(\nu*\delta_a)(g)=\nu(ga^{-1})$。在 $S_3$ 中令 $a=(12)$、$\nu=\delta_{(23)}$，按由右向左复合，第一份卷积为 $\delta_{(123)}$，第二份为 $\delta_{(132)}$。例如它们在 $g=(123)$ 的取值分别为 $1$ 和 $0$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2。** 两步总和为 $0$ 的路径有 $(0,0)$ 和 $(2,2)$，概率之和为 $1/16+9/16=5/8$。总和为 $2$ 的路径有 $(0,2)$ 和 $(2,0)$，各有概率 $3/16$。因此第二步后的律为 $\frac58\delta_0+\frac38\delta_2$。

步长支持本身是子群 $H=\{0,2\}$，另外一个陪集是 $\{1,3\}$。由定理 1.5，全部不变概率为

$$
\pi(0)=\pi(2)=t/2,\qquad
\pi(1)=\pi(3)=(1-t)/2,\qquad 0\le t\le1.
$$

步长 $0,2$ 都等于自己的逆元，剩余两个步长的概率同为零，故满足均匀律下的详细平衡。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3。** 每一个满足 $\mu(s)>0$ 的 $s$ 都在 $H$ 内，因而 $x$ 与 $xs$ 属于同一左陪集。对给定陪集 $C$，有 $P(x,C)=1_C(x)$。所以任意概率 $\lambda$ 经一次转移后给予 $C$ 的质量为

$$
\sum_{x\in G}\lambda(x)P(x,C)=\sum_{x\in C}\lambda(x)=\lambda(C).
$$

反复迭代得到每个时刻的结论。给定非负且和为 $1$ 的陪集质量向量 $(w_C)$，定理 1.5 强制每个陪集内的质量为 $w_C/|H|$，故恰有一份不变概率具有这个向量，即 $\sum_C w_Cu_C$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4。** $C=\{1,5\}$ 的四条有序两步路径等可能，$1+1$、$5+5$ 都模 $8$ 等于 $2$，$1+5$、$5+1$ 都等于 $6$。因此 $u_C*u_C=(\delta_2+\delta_6)/2$。

在一般有限交换群中，独立的两个 $u_{x+K}$ 样本可写成 $x+U,x+V$，其中 $U,V$ 在 $K$ 上独立均匀。给定 $V$ 后，$U+V$ 仍在 $K$ 上均匀，所以卷积为 $u_{2x+K}$。两份均匀律相同，当且仅当它们的支持陪集相同。$2x+K=x+K$ 等价于 $2x-x=x$ 属于 $K$。当 $x\in K$ 时原陪集就是 $K$，与定理 1.6 的分类一致。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5。** 两步的和是两次 Bernoulli 成功数，它在模 $3$ 下仍区分 $0,1,2$，故

$$
\mu^{*2}=(1-p)^2\delta_0+2p(1-p)\delta_1+p^2\delta_2.
$$

设 $a=\min\{(1-p)^2,2p(1-p),p^2\}>0$。两步核 $P^2(x,y)=\mu^{*2}(y-x)$ 的每项均至少为 $a$。若 $3a=1$，各行当即为均匀概率。否则置 $Q(x,y)=(P^2(x,y)-a)/(1-3a)$，它非负且各行和为 $1$。每行 $P^2(x,\cdot)$ 于是可以写成 $3a\,u_G+(1-3a)Q(x,\cdot)$。

对两份概率 $\alpha,\beta$，均匀部分从 $\alpha P^2-\beta P^2$ 中抵消。对任意行随机核 $Q$，三角不等式和行和为 $1$ 给出

$$
\sum_y\left|\sum_x(\alpha(x)-\beta(x))Q(x,y)\right|
\le\sum_x|\alpha(x)-\beta(x)|.
$$

因此每两步总变差收缩一个因子 $1-3a$。全群均匀律在每一步都不变。再用同一行核不增总变差的性质处理任意剩下的一步，得到

$$
\|\lambda*\mu^{*n}-u_G\|_{\mathrm{TV}}
\le (1-3a)^{\lfloor n/2\rfloor}\|\lambda-u_G\|_{\mathrm{TV}}.
$$

对于从点 $x$ 出发的律，末因子为 $2/3$，因为两处不同的非初始点各少 $1/3$，初始点多 $2/3$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1。** 有 $\widehat\mu(k)=(3+i^k)/4$，故三处所求系数依次为 $(3+i)/4,1/2,1$。每当 $4$ 不整除 $k$，$1$ 与 $i^k$ 是不同的单位复数，这个严格的凸组合的模长小于 $1$。当 $4$ 整除 $k$，系数为 $1$。因此卷积幂的频率极限为 $1_{\{4\mid k\}}$。

把概率均匀放在 $\{0,\pi/2,\pi,3\pi/2\}$ 上。其第 $k$ 个系数是 $\frac14\sum_{j=0}^3 i^{jk}$，由有限几何和可知它恰等于 $1_{\{4\mid k\}}$。用定理 2.4 识别出弱极限就是此四点均匀概率。每个点质量为 $1/4$，支集正是这四个方向。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2。** 密度非负，因为 $|a\cos x+b\sin(2x)|\le |a|+|b|\le1$，而两项的积分均为零。按 $\widehat\mu(k)=\int e^{ikx}\,d\mu$ 的符号约定，$\widehat\mu(1)=a/2$，$\widehat\mu(2)=ib/2$。负频率取共轭，其余非零频率的系数为零。取 $n\ge1$，合成转化为取幂，从而所求密度为

$$
1+2\operatorname{Re}\!\left[(a/2)^n e^{-ix}+(ib/2)^n e^{-2ix}\right].
$$

这是真正的概率密度。其变动部分的绝对值至多为 $2(|a/2|^n+|b/2|^n)\le1$，且积分为零。它的系数和 $\mu^{*n}$ 相同，定理 2.4 因而确认两份概率相同。二倍频率的相位随 $n$ 乘入 $i^n$。$n$ 为偶数时 $i^n$ 为实数，此项实部成为带符号的余弦。$n$ 为奇数时它成为带符号的正弦。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3。** 第 $k$ 个系数为 $\widehat\lambda(k)\widehat\mu(k)^n$。若 $|\widehat\mu(k)|<1$，则它趋于零。若 $|\widehat\mu(k)|=1$，它的模长是常数 $|\widehat\lambda(k)|$，故趋零等价于 $\widehat\lambda(k)=0$。按定理 2.4 在所有非零频率上应用这一点，得到充要条件。

指定的步长将所有奇数频率乘以零，其偶数频率系数为 $1$。给定初态的非零频率只可能出现在 $k=\pm1$，在一步之后都被消去。所得概率的系数和 $m$ 相同，故一步后的概率就是 $m$。用密度也可以核对。角度平移 $\pi$ 使余弦项变号，和原密度取等权平均得到常数 $1$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4。** 引理 2.3 给出核的展开。对 $e^{ikx}$ 积分只留下展开式中编号 $-k$ 的一项，故

$$
\widehat{\nu_N}(k)=
\begin{cases}
1-|k|/N,& |k|<N,\\
0,& |k|\ge N.
\end{cases}
$$

对固定 $k$，此式趋于 $1=\widehat{\delta_0}(k)$，所以 $\nu_N\Rightarrow\delta_0$。由于 $\nu_N$ 对 $m$ 有密度，它给予单点 $\{0\}$ 的质量是零，而 $\delta_0$ 给此点的质量为 $1$。总变差因此达到 $1$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5。** 在 $k=0$ 时平均律的系数为 $1$。固定 $k\ne0$。由无理性，$z=e^{ik\theta}\ne1$，所以

$$
\left|\frac1n\sum_{j=0}^{n-1}e^{ikj\theta}\right|
=\frac{|1-z^n|}{n|1-z|}
\le\frac{2}{n|1-z|}\longrightarrow0.
$$

这是一份向 $m$ 收敛的系数序列，按定理 2.4 即得平均律弱收敛。逐日点质量在 $k=1$ 的系数始终为 $e^{in\theta}$，模长是 $1$。它无法趋于 $m$ 在该频率上的系数 $0$。

</div>
