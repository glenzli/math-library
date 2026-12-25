# 第四百三十章　可逆游走的谱松弛与混合时间：怎样定量控制初始状态的影响？

首次返回公式说明，一条长路径在时间平均意义下按照平稳概率访问不同顶点。但是，若只让随机游走运行固定步数，然后读取它当前所在顶点，得到的分布未必接近平稳分布，甚至可能因为二部图的奇偶性永久无法接近。本章将专门研究这一种逐时刻的近似问题。我们首先用详细平衡把状态分布的演化转换为自伴算子的函数演化，再从特征值获得严格的总变差上界与下界。随后以逐坐标重新采样的超立方体为例，解释仅用最差特征值估计时，为何可能遗漏大量较快衰减的方向。

## 430.1 从有限时间的概率到算子迭代

设 $P$ 是有限不可约可逆链，状态集合 $V$ 大小 $n\ge2$，平稳分布 $\pi$ 满足 $\pi(x)>0$ 与详细平衡

$$
 \pi(x)P(x,y)=\pi(y)P(y,x).
$$

分布 $\mu,\nu$ 间的总变差距离定义为

$$
 \|\mu-\nu\|_{\mathrm{TV}}
 =\frac12\sum_{x\in V}|\mu(x)-\nu(x)|
 =\max_{A\subseteq V}|\mu(A)-\nu(A)|.
$$

第二个等式可取 $A=\{x:\mu(x)\ge\nu(x)\}$：因为 $\sum_x(\mu(x)-\nu(x))=0$，正贡献之和等于负贡献绝对值之和，并且其他事件的差值不会超过它。

对任一 Markov 核，总变差在共同演化下不增。用三角不等式与每行转移和为一可得

$$
 \|\mu P-\nu P\|_{\mathrm{TV}}
 \le\frac12\sum_{x,y}|\mu(x)-\nu(x)|P(x,y)
 =\|\mu-\nu\|_{\mathrm{TV}}.
$$

记 $d(t)=\max_x\|P^t(x,\cdot)-\pi\|_{\mathrm{TV}}$，常用的 $\eta$-混合时间定义为

$$
 t_{\mathrm{mix}}(\eta)=\inf\{t\in\mathbb Z_{\ge0}:d(t)\le\eta\},
 \qquad 0<\eta<1.
$$

由于 $\pi P=\pi$ 和上述不增性，一旦达到阈值，之后所有时刻都满足。空集的下确界理解为 $+\infty$。

在函数空间上定义

$$
 \langle f,g\rangle_\pi=\sum_x\pi(x)f(x)g(x),\qquad
 (Pf)(x)=\sum_yP(x,y)f(y).
$$

详细平衡给出 $\langle Pf,g\rangle_\pi=\langle f,Pg\rangle_\pi$，故存在实特征值及一组正交归一实特征函数 $\phi_1=\mathbf1,\phi_2,\ldots,\phi_n$。特征值记为

$$
 1=\lambda_1>\lambda_2\ge\cdots\ge\lambda_n\ge-1.
$$

证明边界只需 Jensen 不等式：
$\sum_x\pi(x)(Pf(x))^2\le\sum_x\pi(x)P(f^2)(x)=\|f\|_{2,\pi}^2$。特征值一的函数必常数，因为若 $Pf=f$，在 $f$ 的最大点所有有正转移概率的后继也必须取最大值，再由不可约性传播至全部状态。令

$$
 \rho=\max_{2\le i\le n}|\lambda_i|.
$$

$\rho<1$ 时才可直接用非恒定特征方向的指数衰减证明混合。

## 430.2 初始密度的谱展开

函数 $h_0(y)=\mu(y)/\pi(y)$ 称初始分布相对于平稳分布的密度。由于详细平衡，

$$
 \frac{(\mu P)(y)}{\pi(y)}
 =\sum_x\frac{\mu(x)\pi(y)P(y,x)}{\pi(x)\pi(y)}
 =(Ph_0)(y).
$$

故第 $t$ 步的密度 $h_t=P^th_0$，并且 $\langle h_0,\mathbf1\rangle_\pi=1$。当 $\mu$ 是点质量 $\delta_x$ 时，每个非恒定特征方向的初始投影为 $\langle h_0-\mathbf1,\phi_i\rangle_\pi=\phi_i(x)$。得到精确公式

$$
 \begin{aligned}
 \frac{P^t(x,y)}{\pi(y)}-1
   &=\sum_{i=2}^n\lambda_i^t\phi_i(x)\phi_i(y),\\
 \left\|\frac{P^t(x,\cdot)}{\pi}-1\right\|_{2,\pi}^2
   &=\sum_{i=2}^n\lambda_i^{2t}\phi_i(x)^2.
 \end{aligned}
 \tag{430.1}
$$

在 $t=0$ 时特征幂一律理解为 1。第二式是 $\chi^2$ 距离的谱表达，不等于总变差的平方；两者之间由 Cauchy–Schwarz 有

$$
 \begin{aligned}
 \|P^t(x,\cdot)-\pi\|_{\mathrm{TV}}
 &=\tfrac12\sum_y\pi(y)|h_t(y)-1|\\
 &\le\tfrac12\left(\sum_y\pi(y)(h_t(y)-1)^2\right)^{1/2}.
 \end{aligned}
$$

又 $\|h_0-\mathbf1\|_{2,\pi}^2=1/\pi(x)-1$，因此

$$
 \boxed{
 d(t)\le \tfrac12\rho^t\sqrt{\pi_{\min}^{-1}-1}
 },\qquad
 \pi_{\min}=\min_x\pi(x).
 \tag{430.2}
$$

这一估计也允许 $t=0$ 时右端大于一；此时只需与总变差的平凡上界一取最小值。

## 430.3 谱下界、懒化和松弛时间

上界 (430.2) 可以由特征函数给出反向估计。选非恒定特征函数 $\phi$ 使其特征值绝对值为 $\rho$，取 $x$ 使 $|\phi(x)|=\|\phi\|_\infty$。平稳均值 $\langle \mathbf1,\phi\rangle_\pi=0$。于是

$$
 \left|\sum_y (P^t(x,y)-\pi(y))\phi(y)\right|
 =|\lambda^t\phi(x)|=\rho^t\|\phi\|_\infty.
$$

由左端不超过 $2\|\phi\|_\infty d(t)$，得

$$
 d(t)\ge\tfrac12\rho^t.
 \tag{430.3}
$$

特别地若 $\rho=1$，对于任意 $\eta<1/2$，混合时间无限。例如无自环连通二部图的简单随机游走，取 $\phi$ 在二部两侧分别为 $\pm1$，有 $P\phi=-\phi$。

常用处理方式是懒化：$Q=(I+P)/2$，即每一步以一半概率保持原处，另一半概率按原游走移动。原特征值 $\lambda_i$ 变为 $(1+\lambda_i)/2\in[0,1]$，特征函数与平稳分布不变。故有限不可约懒化链的非恒定特征值最大绝对值就是第二大特征值，而且小于 1。这种结构下定义谱隙和松弛时间为

$$
 \gamma=1-\lambda_2,\qquad t_{\mathrm{rel}}=\frac1\gamma.
$$

此处 $\lambda_2$ 指被讨论的谱非负链本身，而非尚未懒化的另一条链。由 $1-\gamma\le e^{-\gamma}$，式 (430.2) 蕴含

$$
 t_{\mathrm{mix}}(\eta)
 \le \left\lceil t_{\mathrm{rel}}\log\frac1{2\eta\sqrt{\pi_{\min}}}\right\rceil
 \qquad(0<\eta<1/2).
 \tag{430.4}
$$

当 $\lambda_2>0$，式 (430.3) 则要求在混合时

$$
 t_{\mathrm{mix}}(\eta)
 \ge\frac{\log(1/(2\eta))}{-\log\lambda_2}
 \ge(t_{\mathrm{rel}}-1)\log\frac1{2\eta}.
 \tag{430.5}
$$

第二个不等式用到 $-\log(1-\gamma)=\int_0^\gamma(1-s)^{-1}ds\le\gamma/(1-\gamma)$。如果 $\lambda_2=0$，链在一步后已达到平稳分布（由式 (430.1)），不写 $\log0$，而最后一个下界仍以零成立。显然，对非懒可逆链，仅控制第二大特征值而不检查最小特征值，可能无法得到混合。

## 430.4 与 Dirichlet 能量的联系

定义函数能量与方差

$$
 \mathcal E(f,f)=\frac12\sum_{x,y}\pi(x)P(x,y)(f(x)-f(y))^2,
 \qquad \operatorname{Var}_\pi f=\sum_x\pi(x)(f(x)-\pi(f))^2,
$$

其中 $\pi(f)=\sum_x\pi(x)f(x)$。展开平方并用平稳性可得 $\mathcal E(f,f)=\langle f,(I-P)f\rangle_\pi$。在正交特征基下，$f=\sum_i a_i\phi_i$ 时，

$$
 \mathcal E(f,f)=\sum_{i=2}^n(1-\lambda_i)a_i^2,\qquad
 \operatorname{Var}_\pi f=\sum_{i=2}^na_i^2.
$$

于是

$$
 \gamma=\min_{f:\operatorname{Var}_\pi f>0}
 \frac{\mathcal E(f,f)}{\operatorname{Var}_\pi f}.
 \tag{430.6}
$$

取 $f=\phi_2$ 达到等号；此变分表达适用于任意有限不可约可逆链，无须谱非负。结合谱非负条件下的混合上界，它把问题转换为证明任意函数的方差被图上局部差分能量控制。第 105–106 章的 Cheeger 型界、规范路径比较法正可以用于提供这样的谱隙下界。对于谱可能含负值的链，这些工具仍控制 $1-\lambda_2$，但尚需懒化等条件才能直接代入混合界。

## 430.5 超立方体上逐坐标重新采样

设 $V=\{-1,1\}^m$，$m\ge2$。每步均匀选一个坐标，并把该坐标重新设为相互独立的均匀 $\pm1$（当采到原来的符号时不改变状态）。链可逆，平稳分布是均匀分布。对 $S\subseteq[m]$ 定义字符 $\chi_S(x)=\prod_{i\in S}x_i$（空集字符为 1）。这些字符在均匀分布下两两正交归一，数量为 $2^m$，构成完整基。

如果当步更新的是 $S$ 中的坐标，则更新后字符的条件期望为零；否则保持原值。因此

$$
 P\chi_S=\left(1-\frac{|S|}{m}\right)\chi_S.
$$

谱隙为 $1/m$，$\pi_{\min}=2^{-m}$，直接应用式 (430.4) 只得 $O(m^2)$（固定精度 $\eta$）。但式 (430.1) 保留了各方向的具体特征值。由于 $\chi_S(x)^2=1$，

$$
 \begin{aligned}
 \left\|\frac{P^t(x,\cdot)}\pi-1\right\|_{2,\pi}^2
 &=\sum_{k=1}^m\binom mk(1-k/m)^{2t}\\
 &\le (1+e^{-2t/m})^m-1
 \le\exp(me^{-2t/m})-1.
 \end{aligned}
 \tag{430.7}
$$

其中第一个不等式来自 $1-k/m\le e^{-k/m}$，第二个来自 $1+u\le e^u$。因此对于任意 $c\ge0$，当 $t\ge (m/2)\log m+cm$ 时，

$$
 d(t)\le\tfrac12\sqrt{\exp(e^{-2c})-1}.
$$

固定 $\eta>0$，选择 $c$ 使 $e^{-2c}\le\log(1+4\eta^2)$ 就保证 $d(t)\le\eta$。这把上界改进至 $(m/2)\log m+O_\eta(m)$。

还可证明近似匹配的下界。从全 $+1$ 初态开始，令 $F(x)=\sum_{i=1}^m x_i$，则在时刻 $t$，

$$
 a(t)=\mathbb E F(X_t)=m(1-1/m)^t.
$$

对 $i\ne j$，$\mathbb E(X_t^{(i)}X_t^{(j)})=(1-2/m)^t$，故协方差非正，因为 $1-2/m\le(1-1/m)^2$。因此 $\operatorname{Var}F(X_t)\le m$。在均匀分布下，$F$ 的均值为零、方差为 $m$。取事件 $A_t=\{x:F(x)\ge a(t)/2\}$。Chebyshev 不等式给出

$$
 P^t(\mathbf1,A_t)\ge1-\frac{4m}{a(t)^2},\qquad
 \pi(A_t)\le\frac{4m}{a(t)^2},
$$

由此得

$$
 d(t)\ge1-\frac{8m}{a(t)^2}
 =1-\frac8{m(1-1/m)^{2t}}.
 \tag{430.8}
$$

这里初态 $\mathbf1$ 表示全 $+1$ 顶点。为看出数量级，固定 $c>0$，取 $t=\lfloor (m/2)\log m-cm\rfloor$（对足够大 $m$ 非负）。利用 $\log(1-1/m)=-1/m+O(1/m^2)$ 得

$$
 m(1-1/m)^{2t}
 =\exp(2c+O((\log m)/m))\longrightarrow e^{2c}.
$$

所以对任意固定 $0<\eta<1$，可以选择固定 $c$，使式 (430.8) 的下界最终大于 $\eta$。与上界结合，得到

$$
 t_{\mathrm{mix}}(\eta)=\tfrac m2\log m+O_\eta(m)
 \qquad(m\to\infty,\ 0<\eta<1).
 \tag{430.9}
$$

这个例子显示：最慢的单一特征方向能够保证混合不会太快，但一个大状态空间里有多少个方向以何种速度衰减，同样决定了精确的混合尺度。

## 习题

<div data-mb-exercise="ch430-ex01">

在无权完全图 $K_n$（$n\ge3$）上做每步均匀选其余 $n-1$ 个顶点的游走。写出全部特征值，并从点质量初态求 $t$ 步后的精确总变差距离。说明其非懒化链也会混合。

</div>

<div data-mb-exercise="ch430-ex02">

考虑两状态链，其从 $a$ 到 $b$ 的转移概率为 $p$、从 $b$ 到 $a$ 的转移概率为 $q$，其中 $0<p,q\le1$。求平稳分布、非平凡特征值和准确的最差初态总变差 $d(t)$；判定何时 $\eta<1/2$ 的混合时间无限。

</div>

<div data-mb-exercise="ch430-ex03">

在连通无权规则图上做简单随机游走 $P$，若最大非恒定特征值不超过 $1-\delta$（$0<\delta\le2$），证明懒化链的混合时间上界为 $\lceil(2/\delta)\log(\sqrt n/(2\eta))\rceil$（$0<\eta<1/2$）。解释为什么对原链不能直接引用同样结论。

</div>

<div data-mb-exercise="ch430-ex04">

在第 430.5 节的 $m=3$ 超立方体游走中，从全 $+1$ 顶点出发，计算一步后的各状态概率及精确总变差；用字符谱公式求一步后 $\chi^2$ 距离，与总变差上界比较。

</div>

<div data-mb-exercise="ch430-ex05">

固定 $0<\eta<1/2$，考虑一个谱非负有限不可约可逆链，其 $\pi_{\min}=1/100$、谱隙 $\gamma=1/5$。取 $\eta=1/4$，给出由式 (430.2) 和式 (430.3) 得到的整数混合时间上下界（可先用对数表达），并解释为何这些界不一定相等。

</div>
