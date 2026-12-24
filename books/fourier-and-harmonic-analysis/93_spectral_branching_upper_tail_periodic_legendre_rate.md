# 第九十三章 谱分枝无穷端尾的精确周期 Legendre 率

上一章用最小可能的后代数控制近零端的精确对数概率。与之相对，无穷端的大值则由最大可能后代数控制。第81章已证明大值尾的伸缩指数双边量级，本章利用整个正矩母函数及最大幂归一化迭代控制倾斜均值与方差，通过与小偏差方向相反的倾斜窗口证明无穷端的精确对数周期率。在有一次后代的 Schröder 情形，这一右尾方法也同样适用，它并不要求最小后代数至少为二。

## 93.1 最大幂归一化的矩母函数

假设后代数 $N\ge1$ 非确定且有限支持，最大数为 $m$，均值 $\mu$ 满足 $1<\mu<m$。记 $M(v)=\mathbb Ee^{vW}$；第81章已证明它对任意 $v\ge0$ 有限。取

$$
\lambda(v)=\log M(v),\qquad
g(s)=\log P(e^s).
$$

两者满足 $\lambda(\mu v)=g(\lambda(v))$，且 $v>0$ 时 $\lambda(v)>0$（$\mathbb EW=1$，Jensen 给 $\lambda(v)\ge v$）。利用最大后代数 $m$，

$$
g(s)=ms+\log p_m+\log\left(1+\sum_{j<m}\frac{p_j}{p_m}e^{-(m-j)s}\right),\qquad s\ge0.
$$

因为 $p_me^{ms}\le P(e^s)\le e^{ms}$，故 $\log p_m\le g(s)-ms\le0$。定义

$$
C_n(v)=m^{-n}\lambda(\mu^nv).
$$

则 $C_n(v)$ 非增，且相邻差的绝对值至多 $m^{-n-1}|\log p_m|$，因此一致趋向连续函数 $C(v)$，有误差界

$$
0\le C_n(v)-C(v)\le\frac{|\log p_m|}{(m-1)m^n}.
$$

极限严格正：令 $\lambda_j=\lambda(\mu^jv)$，由 Jensen，$g(s)\ge\mu s$，故 $\lambda_j\ge\mu^j\lambda(v)\to\infty$。在某个足够大的层级 $J$ 有 $\lambda_J>|\log p_m|/(m-1)$，用 $g(s)\ge ms+\log p_m$ 递推得

$$
C(v)\ge m^{-J}\left(\lambda_J-\frac{|\log p_m|}{m-1}\right)>0.
$$

并且缩放关系由定义给出 $C(\mu v)=mC(v)$。

## 93.2 导数收敛与严格凸性

使用正指数倾斜 $d\mathbb P_v^+=e^{vW}d\mathbb P/M(v)$，由指数矩的全正轴有限性合法求导得

$$
\lambda'(v)=\mathbb E_v^+W>0,\qquad
\lambda''(v)=\operatorname{Var}_v^+(W)>0.
$$

后代倾斜权重为 $\pi_j^+(s)=p_je^{js}/P(e^s)$，直接微分给 $g'(s)=\sum j\pi_j^+(s)$、$g''(s)=\operatorname{Var}_{\pi^+(s)}(N)$。所以 $1\le g'\le m,\ g''\ge0$。对 $j<m$ 有 $\pi_j^+(s)\le(p_j/p_m)e^{-(m-j)s}$，故

$$
0\le m-g'(s)\le K e^{-s},\qquad |g''(s)|\le Ke^{-s}.
$$

利用迭代链式法则，

$$
C_n'(v)=\lambda'(v)\prod_{j=0}^{n-1}\frac{g'(\lambda_j(v))}{m},
\qquad \lambda_j(v)=\lambda(\mu^jv).
$$

在任意 $v\in[A,B]\subset(0,\infty)$ 上，$\lambda_j(v)\ge\mu^j\lambda(A)$。于是乘积的因子与1的距离至多 $K'e^{-\mu^j\lambda(A)}$（把固定因子并入常数），一致可和；所有因子均严格正且至少 $1/m$，因此取对数可证明乘积一致收敛到严格正函数。例如充分大的 $j$ 使因子在 $[1/2,1]$，其负对数至多两倍的因子缺失量。由微分基本定理得到 $C'\!>0$，并有 $C_n'$ 局部一致收敛。

再次求对数导数，

$$
\frac{C_n''(v)}{C_n'(v)}
=\frac{\lambda''(v)}{\lambda'(v)}
+\sum_{j=0}^{n-1}\frac{g''(\lambda_j(v))}{g'(\lambda_j(v))}\lambda_j'(v).
$$

由链式法则 $|\lambda_j'|\le m^j\max_{[A,B]}\lambda'$，结合指数小尾与一致下界 $g'\ge1$，级数在紧区间上一致可和，得到 $C\in C^2$，且 $C_n''$ 局部一致趋于 $C''$。第一项严格正、其余非负，故 $C''(v)>0$。

由 $C(\mu v)=mC(v)$ 可得 $C'(\mu v)=(m/\mu)C'(v)$。因 $m/\mu>1$，$C'$ 是从 $(0,\infty)$ 到 $(0,\infty)$ 的严格递增连续双射：向零点反复缩放使导数趋0，向无穷远反复缩放使导数趋于无穷。函数 $C$ 自身也因缩放在零点趋0。

## 93.3 上尾 Legendre 函数及倾斜集中

置 $r=m/\mu>1$。定义

$$
I_+(w)=\sup_{v>0}(vw-C(v)),\qquad w>0.
$$

由于 $C'$ 严格递增，存在唯一 $v_w>0$ 使 $C'(v_w)=w$，且为唯一最大化参数。于是

$$
I_+(w)=v_ww-C(v_w)>0.
$$

正性来自严格递增导数及 $C(0+)=0$，即 $C(v_w)<v_w C'(v_w)$。最优参数随 $w$ 连续，所以率函数连续。由变量替换 $v=\mu u$ 得

$$
I_+(rw)=\sup_{u>0}(\mu u r w-C(\mu u))=mI_+(w).
$$

对指数倾斜到 $\mathbb P_{\mu^nv}^+$ 的 $r^{-n}W$，直接从 $C_n$ 定义求导可得

$$
\mathbb E_{\mu^nv}^+(r^{-n}W)=C_n'(v),\qquad
\operatorname{Var}_{\mu^nv}^+(r^{-n}W)=m^{-n}C_n''(v).
$$

前者趋 $C'(v)$，后者因 $C_n''(v)$ 收敛而趋零。由 Chebyshev 不等式，

$$
\mathbb P_{\mu^nv}^+\big(|r^{-n}W-C'(v)|\le\epsilon\big)\longrightarrow1
$$

对任何固定 $v,\epsilon>0$ 成立。

## 93.4 离散尺度的精确上尾率

**定理（最大后代尺度的尾率）。** 对每个 $w>0$，

$$
\boxed{\lim_{n\to\infty}-m^{-n}\log\mathbb P(W\ge r^nw)=I_+(w).}
$$

**证明。** 对任意 $v>0$ 使用正指数的 Markov 不等式，

$$
\mathbb P(W\ge r^nw)\le
\exp\big[\lambda(\mu^nv)-\mu^nvr^nw\big]
=\exp[-m^n(vw-C_n(v))].
$$

所以左侧归一化负对数的下极限至少 $vw-C(v)$，取参数上确界得到 $I_+(w)$。

反向，取 $v>v_w$，故 $w'=C'(v)>w$。令 $0<\epsilon<w'-w$，事件 $A_n=\{|r^{-n}W-w'|\le\epsilon\}$ 包含于 $\{W\ge r^nw\}$。利用倾斜浓缩，$\mathbb P_{\mu^nv}^+(A_n)\to1$。逆倾斜公式为

$$
\begin{aligned}
\mathbb P(W\ge r^nw)
&\ge M(\mu^nv)\mathbb E_{\mu^nv}^+
[e^{-\mu^nvW}\mathbf1_{A_n}]\\
&\ge\exp[-m^n(v(w'+\epsilon)-C_n(v))]
\mathbb P_{\mu^nv}^+(A_n).
\end{aligned}
$$

归一化负对数的上极限至多 $vw'+v\epsilon-C(v)$。先令 $\epsilon\downarrow0$，然后 $v\downarrow v_w$，由连续性得到 $I_+(w)$，从而匹配。证毕。

这与上一章的小偏差证明非常相似，但逆倾斜权重由 $e^{tW}$ 改为 $e^{-tW}$，且正倾斜的均值因严格凸性向右移动。不能把小偏差式中 $w'-\epsilon$ 的端点直接照搬到大值事件中：这里必须取窗口的上端点 $w'+\epsilon$ 来控制负指数权重。

## 93.5 乘法周期调制及两尾比较

对于固定 $n$，$-m^{-n}\log\mathbb P(W\ge r^nw)$ 关于 $w$ 非减，逐点趋于连续 $I_+(w)$，所以在固定紧区间一致收敛（同样用有限网格及单调夹逼）。任意足够大的 $x$ 可写作 $x=r^nw$，$1\le w<r$。由 $I_+$ 在基本闭区间上有正下界、尺度关系及一致收敛，

$$
-\log\mathbb P(W\ge x)\sim m^n I_+(w)=I_+(x).
$$

令 $\beta=\log m/\log r=\log m/\log(m/\mu)>1$，定义 $L_+(x)=x^{-\beta}I_+(x)$，有

$$
L_+(rx)=r^{-\beta}m L_+(x)=L_+(x).
$$

因此

$$
-\log\mathbb P(W\ge x)=x^\beta L_+(x)(1+o(1)),\qquad x\to\infty,
$$

$L_+$ 是连续严格正的乘法周期函数。它未必由本章论证保证非恒定。

若同时具有最小后代 $k\ge2$，上一章小尾与本章大尾可以并列写为

$$
\begin{aligned}
-\log\mathbb P(W\le x)&=x^{-\log k/\log(\mu/k)}L_-(x)(1+o(1)),&&x\downarrow0,\\
-\log\mathbb P(W\ge x)&=x^{\log m/\log(m/\mu)}L_+(x)(1+o(1)),&&x\to\infty.
\end{aligned}
$$

前者的乘法周期缩放是 $k/\mu$，后者是 $m/\mu$。这两端都用统一思想由归一化生成迭代、倾斜浓缩和 Legendre 优化得到。它们的指数来自最小或最大后代数，但周期函数来自整个后代生成多项式及 $W$ 的基础变换；本章的构造没有把它简化为只利用 $(k,m,\mu)$ 的显式公式。

## 习题

<div data-mb-exercise="ch93-ex01">

证明最大幂迭代的统一误差界、正极限与函数缩放关系，解释为什么 $g(s)\ge\mu s$ 有助于证明严格正性。

</div>
<div data-mb-exercise="ch93-ex02">

严格证明正倾斜生成函数一、二阶导数的小尾估计以及归一化导数的局部一致收敛，验证 $C''>0$。

</div>
<div data-mb-exercise="ch93-ex03">

证明 $I_+$ 的唯一最优参数、严格正性、连续性及乘法缩放关系；进一步证明 $I_+'(w)=v_w$。

</div>
<div data-mb-exercise="ch93-ex04">

由 $C_n',C_n''$ 证明归一化倾斜变量的浓缩，然后完整推导离散阈值上尾的匹配对数上下界。

</div>
<div data-mb-exercise="ch93-ex05">

对最小、最大后代数分别为 $k=2,m=4$，概率各半的分布，计算平均数与两端伸缩指数及乘法周期缩放；再解释如果最小后代数改为1，为什么右尾论证仍可用而左尾 Böttcher 论证不再适用。

</div>

[本章习题解答](SOLUTIONS.md#第九十三章)
