# 第十四章　每次回到同一个状态，能否重新计算抽样误差

一条很长的链只有一份轨迹，怎样从中估计长期方差，而不必先算转移矩阵的整套谱？若链每到同一个状态，就会按同样的规则独立地继续走，那么相邻回返之间可以切成真正独立的行程。困难在于每段行程的长短不一，走得长的行程本来就贡献更多读数，不能给每段内部均值同样的权重。本章以累计读数除以累计步数，分别推导固定行程次数和固定模拟步数的误差，并检验最后那段尚未走完的行程该怎么处理。

## 14.1 从回返处分段，得到独立同分布的长度和报酬

设 $P$ 是有限不可约转移矩阵，目标为 $\mu=\pi f$；无需可逆。固定一状态 $a$，先令 $X_0=a$。以 $\tau_0=0$、$\tau_j=\inf\{t>\tau_{j-1}:X_t=a\}$ 为相邻回返时刻，定义
$$
L_j=\tau_j-\tau_{j-1},\qquad
Y_j=\sum_{t=\tau_{j-1}}^{\tau_j-1} f(X_t).
$$
每段包含出发处，不包含下次返回处，不会把同一时刻计两遍。强马尔可夫性质使 $(L_j,Y_j)$ 为独立同分布的对，同一对内部却不要求独立。有限不可约性给出从任一点在固定长的时间块内命中 $a$ 的概率下界；对回返先走一步，再以这样的块估计。因此有常数 $C<\infty,0<\rho<1$ 使 $\Pr(L_j>m)\le C\rho^m$，且 $f$ 有界时行程报酬有各有限阶矩。

**命题 14.1（长期均值是两种行程期望的比）。** 写 $\ell=\mathbb E L_1$，则 $\mu=\mathbb EY_1/\ell$。

**证明。** 对每状态 $x$ 记 $m(x)=\mathbb E_a\sum_{t=0}^{\tau_1-1}\mathbf1_{\{X_t=x\}}$，总和是 $\ell$。对任意测试函数 $q$，
$$
\sum_x m(x)Pq(x)=\mathbb E_a\sum_{t=0}^{\tau_1-1}q(X_{t+1})
=\mathbb E_a\sum_{t=0}^{\tau_1-1}q(X_t)=\sum_x m(x)q(x).
$$
第一步用到 $\{t<\tau_1\}$ 在时刻 $t$ 已知及 $\tau_1$ 可积；第二步利用 $X_0=X_{\tau_1}=a$。所以 $m/\ell$ 是平稳分布，由有限不可约链的平稳分布唯一性知它等于 $\pi$。取 $q=f$ 即得。 $\square$

## 14.2 固定多少段时，分母也有随机性

用前 $m$ 段的估计量 $\widehat\mu_m^{\,\mathrm{cyc}}=\sum_jY_j/\sum_jL_j$。设 $U_j=Y_j-\mu L_j$，由命题 14.1 知 $U_j$ 的均值为零。写 $v=\mathbb EU_1^2$，则
$$
\sqrt m(\widehat\mu_m^{\,\mathrm{cyc}}-\mu)
 =\frac{m^{-1/2}\sum_jU_j}{\overline L_m}
 \ \Rightarrow\ N(0,v/\ell^2).
$$
这是独立中心极限定理与 $\overline L_m\to\ell>0$ 的直接组合，分子里不能只减去 $\mathbb EY_j$，因为长度也在波动。一个一致的估计量是
$$
\widehat v_m=\frac1m\sum_{j=1}^m(Y_j-\widehat\mu_m^{\,\mathrm{cyc}}L_j)^2.
$$
展开成 $\overline{Y^2}_m-2\widehat\mu_m^{\,\mathrm{cyc}}\overline{YL}_m+(\widehat\mu_m^{\,\mathrm{cyc}})^2\overline{L^2}_m$ 后，每项都按大数律收敛，故 $\widehat v_m\to v$ 几乎必然。若 $v>0$，含 $m$ 段的比值估计可报告渐近标准误 $\sqrt{\widehat v_m/(m\overline L_m^2)}$；当 $v=0$ 时根号尺度的正态区间不再描述下一阶误差。

## 14.3 固定步数不等于固定行程数

**定理 14.2（固定 $n$ 步的再生误差）。** 设 $K(n)=\max\{m:\tau_m\le n\}$，用全部 $n$ 个读数 $\widehat\mu_n=n^{-1}\sum_{t=0}^{n-1}f(X_t)$。则
$$
\sqrt n(\widehat\mu_n-\mu)\ \Rightarrow\ N(0,v/\ell).
$$
只用已走完的 $K(n)$ 段也有同一极限；若 $v>0$，可用 $\sqrt{\widehat v_{K(n)}/(n\overline L_{K(n)})}$ 估计渐近标准误。

**证明。** 由行程长度的大数律和 $\tau_{K(n)}\le n<\tau_{K(n)+1}$，有 $K(n)/n\to1/\ell$ 几乎必然。令 $m_n=\lfloor n/\ell\rfloor$，$S_m=\sum_{j=1}^mU_j$。这里不能假设 $K(n)$ 与 $U_j$ 独立。对足够小的固定 $\gamma>0$，以趋于一的概率，$K(n)$ 在 $m_n$ 左右各 $\lceil \gamma n\rceil$ 步的窗口内。差 $|S_{K(n)}-S_{m_n}|$ 在此事件上至多为两个窗口内的最大部分和绝对值。向右按原顺序、向左按反序，各窗口都是至多 $\lceil\gamma n\rceil$ 个独立中心增量。其平方鞅最大不等式给任一窗口超过 $\varepsilon\sqrt n$ 的概率至多 $\lceil\gamma n\rceil v/(\varepsilon^2 n)$；这可由首次越界时停住、用终点二阶矩不小于停止点二阶矩得到。先令 $n$ 增大，再令 $\gamma\downarrow0$，得 $(S_{K(n)}-S_{m_n})/\sqrt n\to0$ 依概率。

普通的独立中心极限定理给 $S_{m_n}/\sqrt n\Rightarrow N(0,v/\ell)$，所以 $S_{K(n)}$ 也有相同极限。末段在中心化总和中的贡献绝对值至多 $2\|f\|_\infty L_{K(n)+1}$。因为 $L_j\ge1$，至多需考虑前 $n+1$ 段；由指数尾和并集界，$\Pr(\max_{j\le n+1}L_j>\varepsilon\sqrt n)\to0$。故末段除以 $\sqrt n$ 消失，得到全步估计的极限。只用完整段的中心化分子仍是 $S_{K(n)}$，分母 $\tau_{K(n)}/n\to1$，故极限相同。最后 $K(n)\to\infty$ 几乎必然，将上一节的强一致估计代入这个随机指标仍一致，得到标准误。 $\square$

若从另一状态出发，丢弃首次到 $a$ 之前的片段即可建立以上独立行程；首次命中几乎必然有限，与从命中时刻开始重新取 $n$ 个读数相比，原来的平均只改动两头各至多该长度的有界项，故在根号步数尺度上没有影响。更一般的状态空间未必真有可回返的单个状态，此时往往要扩充转移机制来建立可识别的再生时刻，而不是把任意相邻批当独立。可参阅 [Mykland、Tierney 与 Yu 的原论文](https://doi.org/10.1080/01621459.1995.10476507)。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 从 $0$ 到 $1$ 的转移概率为 $1/2$，从 $1$ 到 $0$ 的概率为 $1/3$；以 $0$ 为行程起点，$f(x)=\mathbf1_{\{x=1\}}$。把单段写成带零点质量的几何随机变量，求 $\ell,\mu,v$ 与按步方差 $v/\ell$。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 已完成的三段 $(L,Y)$ 为 $(1,0),(3,2),(2,1)$。求比值估计、$\widehat v_m$、按步方差估计 $\widehat v_m/\overline L_m$ 与按三段行程报告的标准误。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 从 $a$ 以各半概率一步返回 $a$，或进入路线 $a\to b\to c\to a$；一旦进入该路，其余转移确定。令 $f(a)=0,f(b)=f(c)=1$。求正确的总体均值，再求把每段均值 $Y_j/L_j$ 等权平均会收敛到多少。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 若长度满足统一指数尾，写出最后未走完的行程长度超过 $\varepsilon\sqrt n$ 的显式概率上界。说明为何即使 $K(n)$ 依赖行程长度，也能使用这个上界。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 两状态确定交替链从 $0$ 起步，以 $0$ 为行程起点，仍以访问状态 $1$ 的指示作读数。分别求行程估计和固定偶数、奇数步数时的均值，检查方差为零的情形。

</div>
