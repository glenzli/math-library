# 习题解答

## 第一章　用一条参照轨道和作分母

<div data-mb-solution="hopf-01-cycle-maximal-answer" data-mb-for="hopf-01-cycle-maximal">

**1.1　有限循环的最大值。** 从 $0$ 出发的两个非空部分和为 $2,-1$，从 $1$ 出发的是 $-3,-3$，从 $2$ 出发的是 $0,2$。再与 $0$ 作比较，$M_2$ 在三点取值依次为 $2,0,2$，所以 $E_2=\{0,2\}$，且 $\int_{E_2}h\,d\mu=2/3$。三点上的 $h\mathbf 1_{E_2}$ 依次为 $2,0,0$，而 $M_2-M_2\circ T$ 依次为 $2,-2,0$。逐点有前者大于等于后者。

</div>

<div data-mb-solution="hopf-01-two-invariant-cycles-answer" data-mb-for="hopf-01-two-invariant-cycles">

**1.2　两个循环给出两个比值。** 在 $a$ 循环内每两步，$f$ 的轨道和增加 $1+3=4$，$g$ 的轨道和增加 $2$。不足两步的余项有界，所以该循环上的比值趋于 $2$。在 $b$ 循环内同理，极限为 $(5+7)/2=6$。整个空间 $\int g=1$、$\int f=(1+3+5+7)/4=4$，积分之比是 $4$。两个循环都是正测度的不变集合，故映射缺少遍历性。这里即使两条循环上的分母都趋于无穷，两个极限也不同。

</div>

<div data-mb-solution="hopf-01-hitting-sets-answer" data-mb-for="hopf-01-hitting-sets">

**1.3　从参照集外也会到达。** $T^{-1}H=\bigcup_{k\ge1}T^{-k}A\subseteq H$。因此 $H\setminus T^{-1}H$ 中的点在时刻 $0$ 属于 $A$，但未来从不再进 $A$。保守性使该集合零测，也就是 $\mu(H\mathbin{\triangle}T^{-1}H)=0$。因为 $H$ 含正测度的 $A$，遍历性排除 $H$ 零测，所以 $H$ 的余集零测。

</div>

<div data-mb-solution="hopf-01-weighted-cycle-answer" data-mb-for="hopf-01-weighted-cycle">

**1.4　分母可以在某些时刻为零。** 一个完整周期分别给 $f,g$ 的轨道和增加 $6,3$。从 $0$ 开始，余项 $r=1$ 时加上 $f(0)=-1,g(0)=0$，余项 $r=2$ 时加上 $f(0)+f(1)=1,g(0)+g(1)=2$，故

$$
(S_n f,S_n g)=\begin{cases}
(6k,3k),&r=0,\\
(6k-1,3k),&r=1,\\
(6k+1,3k+2),&r=2.
\end{cases}
$$

在 $n=1$ 时，分母仍是零。之后分母为正，三种余项的比值随 $k\to\infty$ 都趋于 $2$。均匀概率下 $\int f=6/3$、$\int g=3/3$，所以积分之比也是 $2$。

</div>

<div data-mb-solution="hopf-01-infinite-translation-answer" data-mb-for="hopf-01-infinite-translation">

**1.5　整数线平移的失效。** 从 $k<0$ 出发，轨道先访问 $-1$，再访问 $0$，各只一次，故最终分子和分母都为 $1$，比值趋于 $1$。从 $k=0$ 出发，分母从第一项起就为 $1$，分子恒为零，所以比值为零。从 $k>0$ 出发，两点都不会访问，分母一直为零。此处 $\int g=1$ 且 $\int f/\int g=1$，但 $T$ 不保守。计数测度下连单点 $\{0\}$ 都是正测度，故比值失效不能作为零测例外剔除。

</div>

## 第二章　返回无限次仍可能有零时间密度

<div data-mb-solution="hopf-02-relative-visit-answer" data-mb-for="hopf-02-relative-visit">

**2.1　以进入 $B$ 的次数作单位。** 令 $f=\mathbf1_{A\cap B}$、$g=\mathbf1_B$。前者的积分至多 $\mu(B)<\infty$，后者的积分为 $\mu(B)>0$，所以不论 $A$ 的测度有多大，定理 1.3 都给出

$$
\frac{S_n\mathbf1_{A\cap B}}{S_n\mathbf1_B}\longrightarrow\frac{\mu(A\cap B)}{\mu(B)}\quad\text{几乎处处}.
$$

由于总测度无穷且 $f$ 可积，定理 2.1 给出 $S_n\mathbf1_{A\cap B}/n\to0$ 几乎处处。

</div>

<div data-mb-solution="hopf-02-dyadic-preimages-answer" data-mb-for="hopf-02-dyadic-preimages">

**2.2　两步倍增的原像。** $S^2(y)=4y\bmod 1$，在每个 $[i/4,(i+1)/4)$（$i=0,1,2,3$）上等于 $4y-i$。原像在该区间内为

$$
\left[\frac{i}{4}+\frac1{16},\frac{i}{4}+\frac18\right),
$$

每段长 $1/16$，四段总长 $1/4$，等于 $[1/4,1/2)$ 的长度。若 $A$ 与 $S^{-1}A$ 在零测集外相同，由保测性 $A$ 也与 $S^{-2}A$ 在零测集外相同。$S^2$ 把任一四等分区间放大四倍并映到 $[0,1)$，所以 $A$ 和该四等分区间的交的测度为 $\nu(A)/4$。

</div>

<div data-mb-solution="hopf-02-tower-level-sizes-answer" data-mb-for="hopf-02-tower-level-sizes">

**2.3　每一层有多大。** 第 $0$ 层等于基底，质量 $1$。对正整数 $j$，$y>0$ 时 $\lceil1/y\rceil>j$ 恰当 $1/y>j$，也就是 $y<1/j$。在 $y=0$ 的约定不影响积分，所以第 $j$ 层的测度是 $1/j$。前 $M$ 层总测度是

$$
1+\sum_{j=1}^{M-1}\frac1j.
$$

该值随 $M\to\infty$ 发散，故整塔的测度无穷。

</div>

<div data-mb-solution="hopf-02-tower-return-times-answer" data-mb-for="hopf-02-tower-return-times">

**2.4　沿具体柱子走七步。** $r(3/8)=3$，初始层是 $1$，一步到层 $2$，第二步到 $(3/4,0)$。$r(3/4)=2$，因此再走两步到 $(1/2,0)$，此时为时间 $4$。$r(1/2)=2$，再走两步到 $(0,0)$，此时为时间 $6$。由于 $r(0)=1$ 且 $S(0)=0$，时间 $7$ 仍在 $(0,0)$。故区间内的基底访问是时间 $2$ 对应 $3/4$、$4$ 对应 $1/2$，以及 $6,7$ 都对应 $0$。

</div>

<div data-mb-solution="hopf-02-integrable-layer-weights-answer" data-mb-for="hopf-02-integrable-layer-weights">

**2.5　给高层逐次减半权重。** 第 $0$ 层贡献 $1$，第 $j\ge1$ 层贡献 $2^{-j}\nu(r>j)=2^{-j}/j$，所以由非负求和

$$
\int f\,d\mu=1+\sum_{j\ge1}\frac{2^{-j}}{j}=1+\int_0^{1/2}\frac{1}{1-t}\,dt=1+\log 2.
$$

几何级数的逐项积分由各项非负和单调收敛给出，因此积分有限。因为 $\int g=\mu(B)=1$，比值 $S_nf/S_ng$ 几乎处处趋于 $1+\log 2$。定理 2.1 给出普通平均 $S_nf/n\to0$ 几乎处处。

</div>
