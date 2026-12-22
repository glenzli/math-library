# 第八章　很久以后的一个短窗口里会更新几次

换件记录延长到十年之后，平均每天换几次可以从总次数估出来。但若只问十年后下午的半天有没有换件，全年均值就不够：每隔整整两天换一次的设备，在不同半天里的计数可以分别为零和一，哪怕已经运行了几十年。要想把远处的短窗口当成大小与位置无关的观察工具，必须先分辨更新时刻会不会被锁在某个格点上。分辨之后，固定窗口的更新次数还能用来求观察日的剩余寿命，甚至精确到长期平均计数里的常数项。

## 8.1 平均更新率解释不了固定半窗

沿用第六章的记号：$X_1,X_2,\ldots$ 为独立同分布的严格正实随机变量，$0<\mu=\mathbb E X_1<\infty$；$S_0=0$，$S_n=\sum_{i=1}^nX_i$，$N(t)=\max\{n:S_n\le t\}$。更新测度为 $\mathcal U=\sum_{n\ge0}\mathcal L(S_n)$，在 $[0,\infty)$ 之外的质量为零。这里仍把 $S_0$ 算作更新测度的一个原子。

如果存在 $d>0$，使 $\mathbb P(X_1\in d\mathbb Z)=1$，就称间隔律是**格点的**，这样的最大 $d$ 称为格距。否则称它是**非格点的**。若有这样的 $d$，任选分布中的一个正质量点 $x$，所有候选 $d$ 均为 $x/k$（$k$ 为正整数）；最小的可行 $k$ 对应最大格距。更新时刻由各段间隔相加得到，因此格点从 $0$ 起算。间隔能放进某个平移过的网格，并不足以让这些和始终落在同一网格上。例如 $X_1$ 取 $1,\sqrt{2}$ 各有正概率；若二者同为某个 $d$ 的整数倍，其比值必有理，矛盾。因此这是一种没有密度的非格点律。

若 $X_i=d$ 恒定，$N(t)=\lfloor t/d\rfloor$，所以 $N(t)/t\to1/d$。但是令窗口宽 $h=d/2$，则
$$
\mathcal U((nd,nd+h])=0,\qquad
\mathcal U((nd+d/2,(n+1)d])=1 .
\tag{8.1}
$$
这两个相位能一直分别取到 $0,1$；并不存在一个远处半窗的共同极限。这里 $N(t)-t/d$ 始终落在 $(-1,0]$，但这样的偏差界仍不足以消除短窗口的相位差。

## 8.2 Blackwell 定理说的是平移极限

**定理 8.1（Blackwell 局部更新定理，引用）。** 若间隔律非格点，则对每个**固定** $h>0$，
$$
\lim_{t\to\infty}\mathcal U((t,t+h])=\frac{h}{\mu}.
\tag{8.2}
$$
定理使用的是 $\mathbb E[N(t+h)-N(t)]$，不是断言一条路径上每个窗口的计数都会接近 $h/\mu$。定理也没有给出收敛速率，更不允许在未作证明时把固定 $h$ 改成随 $t$ 缩到零的宽度。

**外部输入。** 本章把局部更新定理作为已知结果。来源为 [D. Blackwell, *Extension of a renewal theorem*, Pacific Journal of Mathematics 3 (1953), 315–320，定理 1](https://msp.org/pjm/1953/3-2/pjm-v3-n2-p03-p.pdf#page=2)，其使用左闭右开的窗口。对任意 $\eta>0$，$\mathcal U(\{t\})\le \mathcal U([t,t+\eta))$，故 $\limsup_{t\to\infty}\mathcal U(\{t\})\le\eta/\mu$；令 $\eta\downarrow0$，便得到 $\mathcal U(\{t\})\to0$。两端点的质量都趋零，因此得式（8.2），换成其他开闭端点也不改极限。

若间隔律格距为 $d$，应考虑格点质量。将 $X_i,S_n$ 除以 $d$，应用第四章的离散更新定理，得到 $\mathcal U(\{kd\})\to d/\mu$。任意形如 $(t,t+d]$ 的窗口恰含一个格点，因此这个宽度下极限仍然是 $d/\mu$；固定宽度不是 $d$ 的整数倍时，会看到不同数量的格点，式（8.1）即最直接的反例。

## 8.3 为什么“可积”还挡不住更新时刻专挑尖峰

要把短窗口的结论加权求和，考虑以滞后时间 $u$ 为变量的可测实函数 $g:[0,\infty)\to\mathbb R$。给定网宽 $\delta>0$，令 $I_k=[k\delta,(k+1)\delta)$，并写
$$
M_k=\sup_{u\in I_k}g(u),\qquad m_k=\inf_{u\in I_k}g(u),\qquad
A_k=\sup_{u\in I_k}|g(u)|.
$$
这里取实际的上确界和下确界，而非忽略零测集后的本质上下确界；更新测度可能在一个点上有质量。若对所有充分小的 $\delta>0$，$\delta\sum_{k\ge0} A_k<\infty$，并且
$$
\delta\sum_{k\ge0}(M_k-m_k)\longrightarrow0
\qquad(\delta\downarrow0),
\tag{8.3}
$$
就称 $g$ **直接黎曼可积**。上和、下和夹住 Lebesgue 积分 $\int_0^\infty g(u)\,du$，式（8.3）使二者收敛到同一个值。绝对上和有限也说明该积分绝对收敛。

**引理 8.2（一个容易核对的充分条件）。** 如果 $g$ 在每段紧区间上黎曼可积，而且 $|g(u)|\le b(u)$，其中 $b$ 为有界、可积、单调不增的非负函数，则 $g$ 直接黎曼可积。

**证明。** 对固定 $\delta$，$A_k\le b(k\delta)$，而
$\delta\sum_{k\ge1}b(k\delta)\le\int_0^\infty b(u)\,du$。为证式（8.3），取 $K=\lceil L/\delta\rceil$，先看 $k<K$。当 $0<\delta<1$ 时，这些格子均在 $[0,L+1]$ 内，补上剩余格子后，由该区间上的黎曼可积性，有限部分的上下和差随 $\delta\downarrow0$ 趋零。其余项不超过
$$
2\delta\sum_{k\ge K} b(k\delta)\le 2\int_{(K-1)\delta}^\infty b(u)\,du
\le 2\int_{L-\delta}^\infty b(u)\,du
\qquad(L>1).
$$
把 $L$ 取大即可使尾部统一很小。特别地，有界且单调不增的非负可积函数满足条件；局部连续但总有狭窄高尖峰的函数，只知道普通可积却不够。

## 8.4 从短窗口的权数推出关键更新定理

**定理 8.3（关键更新定理的非格点形式）。** 设间隔律非格点，$g$ 直接黎曼可积。则
$$
(\mathcal U*g)(t):=\int_{[0,t]}g(t-s)\,\mathcal U(ds)
\longrightarrow \frac1\mu\int_0^\infty g(u)\,du .
\tag{8.4}
$$

**证明。** 把 $t-s$ 按 $I_k$ 分块，在更新时刻一侧相应的窗口为
$B_{k,t}=(t-(k+1)\delta,t-k\delta]$；若窗口跨过零点，直接用延拓到 $\mathbb R$ 的 $\mathcal U$。引理 6.3 给出所有 $k,t$ 的同一个上界 $\mathcal U(B_{k,t})\le\mathcal U([0,\delta])$：左端非负时直接用引理，左端为负时窗口在非负轴上的部分包含于 $[0,\delta]$。由定义，$\sum_k A_k<\infty$，因此
$$
\sum_{k\ge0} m_k\mathcal U(B_{k,t})
\ \le\ (\mathcal U*g)(t)\
\le\sum_{k\ge0} M_k\mathcal U(B_{k,t}).
$$
对每个固定 $k$，式（8.2）使 $\mathcal U(B_{k,t})\to\delta/\mu$。在研究上、下界时，先固定 $\delta$；利用 $\mathcal U([0,\delta])A_k$ 这个可求和上界对两边逐项取极限。于是上下极限被 $\delta\sum_k m_k/\mu$ 和 $\delta\sum_k M_k/\mu$ 夹住。最后让网宽 $\delta\downarrow0$，式（8.3）使两界都等于目标积分。这个顺序不能倒过来：Blackwell 定理是对固定窗口给出的。

## 8.5 在很久以后观察一轮寿命

**推论 8.4（年龄与严格剩余寿命）。** 写 $A(t)=t-S_{N(t)}$，$B(t)=S_{N(t)+1}-t$；在非格点假设下，对任意 $a,b\ge0$，
$$
\lim_{t\to\infty}\mathbb P(A(t)>a,B(t)>b)
 = \frac{\mathbb E(X_1-a-b)_+}{\mu}.
\tag{8.5}
$$
单独的剩余寿命满足 $\mathbb P(B(t)>b)\to\mathbb E(X_1-b)_+/\mu$。若另外有 $\mathbb E X_1^2<\infty$，则
$$
\mathbb EB(t)\longrightarrow \frac{\mathbb E X_1^2}{2\mu},
\qquad
\mathbb EN(t)-\frac{t}{\mu}\longrightarrow \frac{\mathbb E X_1^2}{2\mu^2}-1 .
\tag{8.6}
$$

**证明。** 若穿过 $t$ 的周期从 $s$ 开始，要求 $t-s>a$，且该周期长度要大于 $t-s+b$。第 $n+1$ 轮与 $S_n$ 独立，符合条件的周期至多一轮，故联合概率是 $\mathcal U*g$，其中 $g(u)=\mathbf1_{\{u>a\}}\mathbb P(X_1>u+b)$。这个函数局部黎曼可积，并被可积的单调尾函数 $\mathbb P(X_1>u)$ 控制。因此可用式（8.4），把积分写成 $\int_{a+b}^{\infty}\mathbb P(X_1>v)dv=\mathbb E(X_1-a-b)_+$。若只看 $B(t)$，去掉 $u>a$ 即得其边际公式，不需要忽略恰好更新的时刻。

再用第六章式（6.4），有 $\mathbb E B(t)=(\mathcal U*g_1)(t)$，$g_1(u)=\mathbb E(X_1-u)_+$。若二阶矩有限，则这个有界单调函数的积分为 $\mathbb E X_1^2/2$，按式（8.4）得到均值极限。最后代入式（6.2）。这个均值结论并不是把式（8.5）的分布极限直接换成均值极限；控制二阶矩正是为了保证此处输入的直接黎曼可积性。下一章会以同样的滞后加权方式观察一整个周期中的状态，而不只是看它离结束还有多久。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 三种间隔律分别取值于 $\{2,3\}$、$\{1/2,3/2\}$、$\{1,1+\sqrt{2}\}$，各自的两个值均有正概率。判别是否格点并求可能的格距。解释第三种为什么虽然能被一个平移的等距网格容纳，却仍属非格点。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 恒定间隔为 $d$，令窗口宽 $h=qd+r$，其中 $q\ge0$ 是整数、$0\le r<d$。求 $\mathcal U((t,t+h])$ 对 $t\bmod d$ 的依赖，写出所有子列极限，并算其在均匀相位下的平均。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 每个间隔为两个独立的率 $\lambda$ 指数变量之和。由 $S_n$ 的密度直接求更新测度在正半轴上的密度，并计算固定宽 $h>0$ 的精确窗口质量（$t\ge0$）。核对式（8.2）的常数。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 对 $u\ge0$ 令
$g(u)=\sum_{n\ge1}(1-|u-n|/\varepsilon_n)_+$，其中 $\varepsilon_n=2^{-n-2}$。证明 $g$ 连续且普通可积却不直接黎曼可积。再给率 $\lambda$ 的指数间隔，展示 $(\mathcal U*g)(t)$ 不收敛。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 若间隔均匀分布于 $(0,2)$，求 $\mathbb P(B(t)>1/2)$、$\mathbb P(A(t)>1/2,B(t)>1/2)$ 以及 $\mathbb EN(t)-t$ 的极限。比较联合尾概率与两条边际尾概率之积。

</div>
