# 第九十二章 Böttcher 谱分枝小偏差的精确对数周期率

第81章利用连续选择最小后代事件与 Laplace 变换，证明无一次后代的谱分枝极限在近零处具有伸缩指数的双边量级。这一量级仍不能区分不同缩放相位下的精确首项。本章从生成多项式最小幂附近的 Böttcher 型归一化迭代出发，严格控制缩放 Laplace 指数的一、二阶导数，再通过指数倾斜证明精确的对数周期大偏差率。这里只证明对数首项，不把它和更精细的概率前因子混为一谈。

## 92.1 最小后代迭代及归一化极限

沿用第77、79、81章的谱分枝过程。设后代分布非确定、有限支持，最小可能后代数 $k\ge2$，最大数 $m>k$，相应概率为 $p_k,p_m>0$，均值满足 $k<\mu<m$。生成多项式

$$
P(z)=\sum_{j=k}^m p_jz^j.
$$

归一化种群极限 $W$ 满足 $\mathbb EW=1$，有正方差且 $W>0$ 几乎必然：后者由第77章的非退化性和固定点关系 $\mathbb P(W=0)=P(\mathbb P(W=0))$、$P(q)<q$ 对 $0<q<1$ 成立得到。它的 Laplace 变换 $\varphi(v)=\mathbb Ee^{-vW}$ 满足 $\varphi(\mu v)=P(\varphi(v))$。记

$$
\psi(v)=-\log\varphi(v),\qquad
g(s)=-\log P(e^{-s}),\quad s>0.
$$

于是 $\psi(\mu v)=g(\psi(v))$，且 $\psi(v)>0$。展开最小幂可写成

$$
g(s)=ks-\log p_k-\log\left(1+\sum_{j>k}\frac{p_j}{p_k}e^{-(j-k)s}\right).
$$

因为 $p_ke^{-ks}\le P(e^{-s})\le e^{-ks}$，这一式给

$$
0\le g(s)-ks\le-\log p_k.
$$

对任意紧区间 $v\in[A,B]\subset(0,\infty)$，令 $\psi_j(v)=\psi(\mu^jv)$，则 $\psi_{j+1}=g(\psi_j)$，并有 $\psi_j(v)\ge k^j\psi(A)>0$。归一化序列

$$
B_n(v)=k^{-n}\psi(\mu^nv)
$$

逐项非减，且相邻差在0与 $k^{-n-1}|\log p_k|$ 之间。由于几何级数可和，它在所有 $v>0$ 上趋于连续极限 $B(v)>0$，误差甚至统一满足

$$
0\le B(v)-B_n(v)\le\frac{|\log p_k|}{(k-1)k^n}.
$$

基本缩放关系由定义直接给出

$$
B(\mu v)=k B(v).
$$

这与第79章仅比较 Laplace 指数的幂次不同，已经明确了对数周期调制的精确函数。

## 92.2 一、二阶导数的缩放收敛

对任意 $v>0$，使用倾斜概率 $d\mathbb P_v=e^{-vW}d\mathbb P/\varphi(v)$，有

$$
\psi'(v)=\mathbb E_vW>0,\qquad
\psi''(v)=-\operatorname{Var}_v(W)<0.
$$

这些微分由 Laplace 变换局部指数支配合法；倾斜测度与原概率等价，所以非确定的 $W$ 在倾斜后仍具有正方差。对于生成多项式，记 $s$ 倾斜的后代权重

$$
\pi_j(s)=\frac{p_j e^{-js}}{P(e^{-s})}.
$$

直接求导给 $g'(s)=\sum j\pi_j(s)$、$g''(s)=-\operatorname{Var}_{\pi(s)}(N)$。因此 $k\le g'\le m$、$g''\le0$。又对 $j>k$，

$$
\pi_j(s)\le(p_j/p_k)e^{-(j-k)s},
$$

有限支持保证存在常数 $C_1$，使对所有 $s\ge0$，

$$
0\le g'(s)-k\le C_1e^{-s},\qquad |g''(s)|\le C_1e^{-s}.
$$

可用 $\operatorname{Var}(N)\le\mathbb E(N-k)^2$ 验证第二界。

对迭代链求导得到

$$
B_n'(v)=\psi'(v)\prod_{j=0}^{n-1}\frac{g'(\psi_j(v))}{k}.
$$

在固定紧区间 $[A,B]$ 上，乘积各因子与1的距离被 $C_2e^{-k^j\psi(A)}$ 控制，和式有限且尾趋零。因而乘积一致收敛到有限正函数（取对数，$\log(1+u)\le u$）。$B_n$ 的函数值也一致收敛，所以由积分形式的微分基本定理知 $B'$ 存在、连续且 $B_n'\to B'$ 局部一致，并有 $B'(v)>0$。

进一步取导数的对数，

$$
\frac{B_n''(v)}{B_n'(v)}
=\frac{\psi''(v)}{\psi'(v)}
+\sum_{j=0}^{n-1}
\frac{g''(\psi_j(v))}{g'(\psi_j(v))}\psi_j'(v).
$$

因 $g'\le m$，在固定紧区间 $\psi_j'(v)\le m^j\max_{[A,B]}\psi'$；因此级数各项绝对值至多 $C_3m^j e^{-k^j\psi(A)}$，一致可和。结合 $B_n'$ 的一致收敛，得到 $B_n''$ 局部一致收敛及 $B\in C^2(0,\infty)$。上述对数导数第一项严格负，余项非正，故

$$
B''(v)<0\qquad(v>0).
$$

由缩放公式求导，

$$
B'(\mu v)=\frac k\mu B'(v).
$$

由于 $k/\mu<1$ 且 $B'$ 正、严格递减，通过向两端反复缩放即可知 $B'(v)\to\infty$ 当 $v\downarrow0$，$B'(v)\to0$ 当 $v\to\infty$。因此 $B'$ 是从正半轴到正半轴的严格递减连续双射。类似缩放给 $B(v)\to0$ 当 $v\downarrow0$。

## 92.3 倾斜后的浓缩与 Legendre 率

令 $q=k/\mu\in(0,1)$，固定 $w>0$，定义

$$
I_-(w)=\sup_{v>0}\big(B(v)-vw\big).
$$

由上一节，存在唯一 $v_w>0$ 满足 $B'(v_w)=w$。严格凹性保证该点达到唯一最大值。故

$$
I_-(w)=B(v_w)-v_ww>0.
$$

严格正性可由 $B(0+)=0$ 与严格递减导数说明：对任意 $0<u<v_w$，切线在 $u$ 处严格高于函数值；或者积分 $\int_0^{v_w}(B'(t)-B'(v_w))dt$ 得正值（该积分按零点的极限积分定义）。$v_w$ 随 $w$ 连续，故 $I_-$ 连续。它的缩放性质为

$$
I_-(qw)=\sup_{u>0}\big(B(\mu u)-\mu u q w\big)=kI_-(w).
$$

在倾斜 $\mathbb P_{\mu^nv}$ 下，归一化变量 $q^{-n}W$ 的均值和方差由链式求导精确给

$$
\mathbb E_{\mu^nv}(q^{-n}W)=B_n'(v),\qquad
\operatorname{Var}_{\mu^nv}(q^{-n}W)=-k^{-n}B_n''(v).
$$

因为导数收敛，均值趋于 $B'(v)$，方差趋于零。因而对每个固定 $\epsilon>0$，倾斜概率满足 $\mathbb P_{\mu^nv}(|q^{-n}W-B'(v)|\le\epsilon)\to1$。这就是给出匹配小偏差下界所需的浓缩，而非仅凭最优 Chernoff 估计。

## 92.4 阈值概率的离散缩放极限

**定理（小偏差精确率）。** 对每个 $w>0$，

$$
\boxed{
\lim_{n\to\infty}-k^{-n}\log\mathbb P(W\le q^nw)=I_-(w).}
$$

**证明。** 对任意 $v>0$，由 Markov 不等式

$$
\mathbb P(W\le q^nw)
\le e^{\mu^nvq^nw}\varphi(\mu^nv)
=\exp[-k^n(B_n(v)-vw)].
$$

因此左侧下极限至少 $B(v)-vw$，对 $v$ 取上确界给 $I_-(w)$。

反向，取 $v>v_w$，则 $w'=B'(v)<w$。选 $0<\epsilon<\min(w',w-w')$，令 $A_n=\{|q^{-n}W-w'|\le\epsilon\}$。显然 $A_n\subset\{W\le q^nw\}$，且由上一节倾斜浓缩，$\mathbb P_{\mu^nv}(A_n)\to1$。逆倾斜恒等式给

$$
\begin{aligned}
\mathbb P(W\le q^nw)
&\ge\varphi(\mu^nv)\mathbb E_{\mu^nv}
[e^{\mu^nvW}\mathbf1_{A_n}]\\
&\ge\exp[-k^n(B_n(v)-v(w'-\epsilon))]
\mathbb P_{\mu^nv}(A_n).
\end{aligned}
$$

因此负对数的归一化上极限至多 $B(v)-vw'+v\epsilon$。先让 $\epsilon\downarrow0$（每个固定 $\epsilon$ 的浓缩成立），再令 $v\downarrow v_w$，由 $B,B'$ 连续得到 $I_-(w)$，两边匹配。证毕。

这里我们特意把倾斜均值选在阈值以内；若直接使用均值恰在阈值的倾斜，仅依方差趋零未必能保证落在阈值左边的概率趋于1。

## 92.5 对所有小阈值的周期渐近

对每个 $n$，函数 $w\mapsto-k^{-n}\log\mathbb P(W\le q^nw)$ 非增。上一节逐点收敛至连续 $I_-$，因此在任意正紧区间上一致收敛：取有限网格使连续极限在相邻网格点的振荡小，再用单调性把区间内函数夹在两个网格点值之间。

取基本区间 $1\le w<1/q$。任意充分小的 $x>0$ 唯一写成 $x=q^nw$，其中 $n\to\infty$。由于 $I_-$ 正且在基本闭区间有正下界，一致收敛及尺度式给

$$
-\log\mathbb P(W\le x)\sim k^n I_-(w)= I_-(x).
$$

令 $\alpha=\log k/\log(1/q)=\log k/\log(\mu/k)$，定义 $L_-(x)=x^\alpha I_-(x)$，则

$$
L_-(qx)=q^\alpha k L_-(x)=L_-(x).
$$

它是连续严格正的乘法周期函数。因此得到所需的精确对数首项

$$
-\log\mathbb P(W\le x)=x^{-\alpha}L_-(x)(1+o(1)),
\qquad x\downarrow0.
$$

这里没有假设或证明 $L_-$ 非恒定；若碰巧恒定，则公式退化为常数首项。并且 $1+o(1)$ 控制的是负对数的相对误差，不是概率自身的相对误差。要得到概率前因子还需更细的倾斜局部极限定理。

## 习题

<div data-mb-exercise="ch92-ex01">

由最小后代数的生成多项式展开，证明 $0\le g(s)-ks\le-\log p_k$，并推出 $B_n$ 的统一误差及缩放关系。

</div>
<div data-mb-exercise="ch92-ex02">

计算 $g',g''$ 的倾斜后代表示，严格证明两阶导数的指数小尾估计，继而证明 $B_n'$ 和 $B_n''$ 局部一致收敛与 $B''<0$。

</div>
<div data-mb-exercise="ch92-ex03">

从 $B$ 的缩放关系证明 $B'$ 的双射性质，并建立 $I_-(w)$ 的唯一正最大值和尺度式 $I_-(qw)=kI_-(w)$。

</div>
<div data-mb-exercise="ch92-ex04">

推导倾斜变量 $q^{-n}W$ 的均值和方差恒等式，并用倾斜均值留在目标阈值内的方法完成近零概率的匹配对数下界。

</div>
<div data-mb-exercise="ch92-ex05">

证明单调函数的逐点收敛到连续极限在紧区间上是一致的，利用它将离散阈值的极限推广为任意 $x\downarrow0$ 的严格周期对数首项。

</div>

[本章习题解答](SOLUTIONS.md#第九十二章)
