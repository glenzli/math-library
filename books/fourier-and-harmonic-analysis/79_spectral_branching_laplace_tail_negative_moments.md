# 第七十九章　谱分枝极限的 Laplace 尾、对数周期与负矩

第77章构造了谱分枝过程的正极限 $W$ 与临界噪声过渡函数 $L(t)=\mathbb Ee^{-tW}$；上一章又对生成多项式在零附近反复迭代给出精确归一化。因为过渡函数满足缩放方程 $L(\mu t)=P(L(t))$，这两部分可以结合，进一步描述过渡函数在大参数处的行为。本章推导由一次谱能量或最低谱次数决定的两类衰减，并分析由此得到的 $W$ 近零概率和负矩。

## 79.1 尺度分解与统一迭代

沿用 $P(z)=\sum_{j=1}^m p_jz^j$、$\mu=P'(1)>1$，以及第77章已经证明的 $W>0$ 几乎处处、$\mathbb EW=1$。函数 $L(t)=\mathbb Ee^{-tW}$ 在 $[0,\infty)$ 连续，满足 $L(0)=1$、$0<L(t)<1$（$t>0$），且 $L(t)\to0$ 随 $t\to\infty$。由谱分枝的极限分布恒等式，

$$
L(\mu t)=P(L(t)).
$$

给任意 $t\ge1$，唯一写成 $t=\mu^n v$，其中 $n=\lfloor\log_\mu t\rfloor$、$1\le v<\mu$。于是

$$
L(t)=P^{\circ n}(L(v)),\qquad L(v)\in[L(\mu),L(1)]\subset(0,1).
$$

这里初始值 $L(v)$ 虽随 $t$ 变化，但一直在一个固定紧子区间内。因此上一章的统一归一化极限可以直接代入。以离散尺度 $\mu$ 作分解，会自然产生关于 $\log_\mu t$ 的周期函数，而非总是单个渐近常数。

## 79.2 一次谱权重大于零：幂尾及周期调制

若 $0<p_1<1$，令

$$
\beta=-\frac{\log p_1}{\log\mu}>0,
$$

则 $\mu^\beta p_1=1$。利用 78.2 的一致归一化极限 $p_1^{-n}P^{\circ n}(z)\to K(z)$，对 $t=\mu^n v$，

$$
t^\beta L(t)
=v^\beta p_1^{-n}P^{\circ n}(L(v))
=v^\beta K(L(v))+o(1)
$$

当 $t\to\infty$，且误差一致于 $1\le v<\mu$。令 $\Theta_0(v)=v^\beta K(L(v))$ 定义于 $[1,\mu]$。它连续严格正，并且端点相容：

$$
\Theta_0(\mu)=\mu^\beta K(P(L(1)))=\mu^\beta p_1 K(L(1))=\Theta_0(1).
$$

故可将其连续延拓成关于乘法尺度 $\mu$ 的周期函数 $\Theta(t)$，即 $\Theta(\mu t)=\Theta(t)$，并有

$$
\boxed{L(t)=t^{-\beta}\big(\Theta(t)+o(1)\big)\quad(t\to\infty).}
$$

这里 $\Theta(t)$ 在基本尺度区间上有正最小值、有限最大值，因此特别存在正常数 $c,C$，对充分大 $t$，

$$
c\,t^{-\beta}\le L(t)\le C\,t^{-\beta}.
$$

这一步并没有证明 $\Theta$ 必为非常数，也没有证明它必为常数；仅根据生成函数和缩放方程，保留周期调制是严谨的结论。对于递归三元多数，有 $\mu=3/2,p_1=3/4$，故幂指数为 $\log(4/3)/\log(3/2)$。

## 79.3 极限 W 的近零尾与负矩阈值

仍在一次谱权重为正的情形。记 $F_W(x)=\mathbb P(W\le x)$。上面的双边 Laplace 界足以得到近零尾的量级，而不需要先证明概率密度存在。由于 $e^{-W/x}\ge e^{-1}$ 在 $W\le x$ 上成立，

$$
F_W(x)\le e L(1/x)\le eC x^\beta
$$

对充分小 $x>0$。为获得反向量级，取一个固定 $A>0$。分割 $W\le A/t$ 和 $W>A/t$，在后一个事件上 $e^{-tW}\le e^{-A/2}e^{-tW/2}$，从而

$$
L(t)\le F_W(A/t)+e^{-A/2}L(t/2).
$$

当 $t$ 足够大，代入 $L(t)\ge c t^{-\beta}$ 与 $L(t/2)\le C2^\beta t^{-\beta}$。选择 $A$ 使 $e^{-A/2}C2^\beta\le c/2$，便有 $F_W(A/t)\ge (c/2)t^{-\beta}$。令 $x=A/t$，最终得到

$$
\boxed{F_W(x)\asymp x^\beta\qquad(x\downarrow0).}
$$

常数可以依赖 $P$，不能仅由此断言 $F_W(x)/x^\beta$ 有极限。

这同时确定负矩的阈值。对 $s>0$ 和 $w>0$，Gamma 积分给 $w^{-s}=\Gamma(s)^{-1}\int_0^\infty t^{s-1}e^{-tw}dt$。因为 $W>0$ 几乎处处，由 Tonelli，

$$
\mathbb E W^{-s}=\frac1{\Gamma(s)}\int_0^\infty t^{s-1}L(t)dt.
$$

零端 $L(t)\le1$ 保证可积；无穷端由双边幂界，积分有限当且仅当 $s-\beta<0$（临界 $s=\beta$ 处为 $t^{-1}$ 的发散）。所以

$$
\boxed{\mathbb E W^{-s}<\infty\quad\Longleftrightarrow\quad 0<s<\beta.}
$$

这表明 $W$ 虽然几乎处处严格正且平方可积，仍可能因近零事件过多而不具有较高负矩。

## 79.4 最低次数至少为二：伸缩指数尾

若 $p_1=0$，令 $k=\min\{j:p_j>0\}\ge2$ 和 $\theta=\log k/\log\mu$。由于 $\mu=\sum_jjp_j\ge k$，有 $0<\theta\le1$。利用 78.3 的对数极限 $-\log P^{\circ n}(z)/k^n\to D(z)$ 对紧子区间一致，得到

$$
\frac{-\log L(t)}{t^\theta}
=\frac{-\log P^{\circ n}(L(v))}{k^n v^\theta}
=v^{-\theta}D(L(v))+o(1).
$$

这给另一个连续严格正的尺度周期函数 $\Psi(t)$，因为 $D(P(z))=kD(z)$，端点 $\mu^{-\theta}D(L(\mu))=\mu^{-\theta}kD(L(1))=D(L(1))$ 相等。因此

$$
\boxed{-\log L(t)=t^\theta(\Psi(t)+o(1)),\qquad \Psi(\mu t)=\Psi(t).}
$$

特别 $e^{-C t^\theta}\le L(t)\le e^{-c t^\theta}$ 对充分大 $t$ 成立。由于任意多项式乘以该指数上界都可积，上一节的 Gamma 积分表明 $\mathbb EW^{-s}<\infty$ 对所有 $s>0$ 成立。

还可给出近零概率的一个上界：若 $\theta<1$，对于任意 $t>0$，$F_W(x)\le e^{tx}L(t)$。在 $t$ 足够大时使用 $L(t)\le e^{-c t^\theta}$，取 $t=(c\theta/x)^{1/(1-\theta)}$（当 $x\downarrow0$ 此值趋无穷），则 $tx=c\theta t^\theta$，从而

$$
F_W(x)\le\exp\left[-c(1-\theta)(c\theta/x)^{\theta/(1-\theta)}\right].
$$

这是伸缩指数型上界，而非没有额外证明的双边尾部等价。如果 $\theta=1$，则 $\mu=k$ 且 $N\ge k$，所以 $N=k$ 几乎处处，$W=1$、$L(t)=e^{-t}$；没有近零概率。该情形与纯奇偶函数的谱完全一致。

## 79.5 习题

<div data-mb-exercise="ch79-ex01">

证明任意 $t\ge1$ 可作 $t=\mu^n v$ 的唯一分解，并说明为何可将上一章的一致迭代归一化结果用于 $L(v)$。

</div>

<div data-mb-exercise="ch79-ex02">

在 $p_1>0$ 时推导 $\beta$、幂尾及连续的乘法周期函数 $\Theta$，验证端点相容及双边量级。

</div>

<div data-mb-exercise="ch79-ex03">

由 $L(t)\asymp t^{-\beta}$ 证明 $W$ 近零分布的双边多项式界，并利用 Gamma 积分求负矩的有限阈值。

</div>

<div data-mb-exercise="ch79-ex04">

最低非零次数 $k\ge2$ 时，推导 $-\log L(t)$ 的尺度周期形式，证明所有负矩有限并导出 $\theta<1$ 时的近零指数上界。

</div>

<div data-mb-exercise="ch79-ex05">

对三元多数计算幂指数与负矩阈值；对纯 $k$ 元奇偶证明 $\theta=1$、$W=1$ 以及 $\Psi$ 为常值。说明一般证明是否已排除周期函数的非常数情形。

</div>

[本章习题解答](SOLUTIONS.md#第七十九章)
