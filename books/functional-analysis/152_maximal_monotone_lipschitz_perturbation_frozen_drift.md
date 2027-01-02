# 第一百五十二章 Lipschitz 扰动的非线性半群与冻结漂移逼近

上一章研究了给定非自治外力的极大单调演化。本章考虑外力依赖状态的微分包含 $u'+Au+B(u)\ni0$。若 $B$ 非单调，和关系 $A+B$ 未必为极大单调关系。利用外力演化的稳定性，可建立扰动流的适定性，并构造保持定义域闭包的时间离散方法。

## 152.1 固定点构造

设 $H$ 为实 Hilbert 空间，$A$ 极大单调，$X=\overline{D(A)}$，$B:X\to H$ 为 Lipschitz 映射，Lipschitz 常数 $L\ge0$。给定初值 $x\in X$，在完备度量空间 $C([0,T];X)$ 上定义

$$
(\mathcal F_x w)(t)=U_{-B(w(\cdot))}(t)x,
$$

其中 $U$ 为上一章由分段常值外力逼近构造的演化算子。$B\circ w$ 连续，因而 Bochner 可积。由外力比较不等式，对任意 $w,z$，

$$
\|\mathcal F_x w(t)-\mathcal F_x z(t)\|
\le L\int_0^t\|w(s)-z(s)\|ds.
$$

取指数加权一致距离 $d_\eta(w,z)=\sup_{0\le t\le T}e^{-\eta t}\|w(t)-z(t)\|$，其中 $\eta>L$，则

$$
d_\eta(\mathcal F_xw,\mathcal F_xz)
\le \frac{L}{\eta}d_\eta(w,z).
$$

对指数加权距离，有 $e^{-\eta t}\|\mathcal F_xw(t)-\mathcal F_xz(t)\|\le Ld_\eta(w,z)\int_0^t e^{-\eta(t-s)}ds\le(L/\eta)d_\eta(w,z)$，取上确界即得上述收缩估计。又 $e^{-\eta T}\|w-z\|_\infty\le d_\eta(w,z)\le\|w-z\|_\infty$，故这是完备度量。由 Banach 不动点定理，对任何有限 $T$ 存在唯一固定点 $u_x$。限制至较短区间仍满足相同的不动点方程（外力演化的限制性质），由唯一性知这些固定点在公共区间上一致。因而可对所有 $t\ge0$ 定义 $P(t)x=u_x(t)$，并有

$$
u_x=U_{-B(u_x)}(\cdot)x.
$$

由此定义广义解，不需要预先证明 $A+B$ 单调，也不必假设 $B$ 定义在整个 $H$ 上。

## 152.2 半群的稳定性及定义域初值强解

**定理。** $P(t)$ 构成 $X$ 上强连续非线性半群，并满足

$$
\|P(t)x-P(t)y\|\le e^{Lt}\|x-y\|.
$$

若 $x\in D(A)$，轨道在任意有限时间区间上 Lipschitz 连续，且满足 $u'+p+B(u)=0$、$p\in Au$ 几乎处处，并在所有时刻均取值于 $D(A)$。

**证明。** 对两个固定点应用外力比较不等式，得到

$$
\|u_x(t)-u_y(t)\|\le\|x-y\|+L\int_0^t\|u_x(s)-u_y(s)\|ds.
$$

Gronwall 积分不等式给出稳定性估计。利用上一章时间平移与演化复合性质，$r\mapsto u_x(s+r)$ 仍为以 $u_x(s)$ 为初值的同一固定点，由唯一性得 $P(t+s)x=P(t)P(s)x$。连续轨道及 $P(0)x=x$ 由固定点构造可知。

现取定义域中的初值 $x$，选 $p_0\in Ax$。与无外力轨道 $S_0(h)x$ 比较：

$$
\|P(h)x-x\|\le \|S_0(h)x-x\|+\int_0^h\|B(P(s)x)\|ds
\le h\big(\|p_0\|+K_T\big)
$$

对 $0\le h\le T$，其中 $K_T=\sup_{0\le s\le T}\|B(P(s)x)\|<\infty$（轨道连续）。再由半群律及稳定性，

$$
\|P(t+h)x-P(t)x\|\le e^{Lt}\|P(h)x-x\|
\le e^{LT}h(\|p_0\|+K_T)
$$

对 $t,h\ge0$、$t+h\le T$ 成立，故 $u_x$ 为 Lipschitz 轨道。Hilbert 空间具有 Radon–Nikodym 性质，故 Lipschitz 轨道具有本质有界 Bochner 导数及绝对连续积分表达；$-B(u_x)$ 的 Lipschitz 常数至多 $L$ 乘以轨道的 Lipschitz 常数，因而属于 $W^{1,1}(0,T;H)$。由151.4节，固定点轨道为原微分包含的强解，且全部时刻取值于 $D(A)$。任意绝对连续强解满足第151章广义外力演化的比较刻画，故也满足同一不动点方程，并由唯一性与本解一致。

若 $B$ 进一步满足 $\langle B(x)-B(y),x-y\rangle\ge\alpha\|x-y\|^2$，$\alpha\ge0$，则得到更强的稳定性估计

$$
\|P(t)x-P(t)y\|\le e^{-\alpha t}\|x-y\|.
$$

先对定义域初值的强解计算距离平方的导数：由 $A$ 的单调性及 $B$ 的上述不等式，有 $(\|u_x-u_y\|^2)'\le-2\alpha\|u_x-u_y\|^2$。乘积分因子 $e^{2\alpha t}$ 并积分得到指数估计；由 $D(A)$ 在 $X$ 中稠密及已得 $e^{Lt}$ 稳定性推广至全部初值。当 $\alpha>0$ 时该假设称为 $\alpha$-强单调性，当 $\alpha=0$ 时为普通单调性；后一情形仍得到收缩流。一般非单调扰动只能保证 $e^{Lt}$ 的上界，本章习题2给出可达到此界的例子。

## 152.3 冻结漂移法与定义域闭包不变性

若先作显式漂移 $x-hB(x)$ 再应用 $A$ 的半群传播，由于漂移点 $x-hB(x)$ 可能不属于 $X$（而半群仅定义于 $X$），该方法未必适定。为避免此问题，定义冻结漂移步：

$$
F_h(x)=S_{-B(x)}(h)x,\qquad x_{j+1}=F_h(x_j).
$$

其中 $S_b$ 是关系 $A-b$ 的半群，所以 $S_{-B(x)}$ 给出关系 $A+B(x)$ 对应的自治演化。它对所有 $x\in X$ 有定义、取值于 $X$，且不要求 $B$ 将 $X$ 映入自身。取连续分段自治轨道

$$
u_h(jh+\tau)=S_{-B(x_j)}(\tau)x_j,\qquad 0\le\tau\le h,
$$

最后一个子区间可截断至指定终止时刻。此方法在每个子区间将 $B$ 冻结为常值，并应用相应平移关系的精确自治流；因此该方法不同于显式 Euler 步，且一般不能将平移半群的一步传播等同于一次预解计算。

由常外力稳定性，

$$
\|F_h(x)-F_h(y)\|\le\|x-y\|+h\|B(x)-B(y)\|
\le(1+Lh)\|x-y\|.
$$

连续插值在每一段内也满足相应稳定性估计：节点处的单步因子为 $1+Lh$，子区间内部的因子为 $1+L\tau$。所以对任意两个初值 $x,y$，插值轨道在时刻 $t$ 的距离至多 $e^{Lt}\|x-y\|$。

## 152.4 冻结漂移法的一阶全局误差

**定理（冻结漂移误差）。** 若 $x_0\in D(A)$，设 $u(t)=P(t)x_0$ 在 $[0,T]$ 的 Lipschitz 常数为 $M_T$。则上节的冻结漂移插值满足

$$
\sup_{0\le t\le T}\|u_h(t)-u(t)\|
\le \frac{M_T h}{2}(e^{LT}-1).
$$

$L=0$ 时两条轨道完全一致。

**证明。** 固定 $t_j=jh$，由精确演化的时间平移性质，其在下一子区间上的外力为 $-B(u(t_j+s))$。而相同初值的冻结段外力为 $-B(u(t_j))$。上一章外力稳定性给出对任意 $0\le\tau\le h$ 且 $t_j+\tau\le T$，

$$
\|S_{-B(u(t_j))}(\tau)u(t_j)-u(t_j+\tau)\|
\le L\int_0^\tau\|u(t_j+s)-u(t_j)\|ds
\le\frac{LM_T\tau^2}{2}.
$$

定义网格误差 $e_j=\|x_j-u(t_j)\|$。利用冻结步稳定性及局部误差估计，

$$
e_{j+1}\le(1+Lh)e_j+\frac{LM_T h^2}{2},\qquad e_0=0.
$$

若 $L>0$，计算几何级数得 $e_j\le M_T h((1+Lh)^j-1)/2$。在子区间内部时刻，

$$
\begin{aligned}
\|u_h(t_j+\tau)-u(t_j+\tau)\|
&\le (1+L\tau)e_j+LM_T\tau^2/2\\
&\le\frac{M_T h}{2}\big[(1+L\tau)(1+Lh)^j-1\big]\\
&\le \frac{M_T h}{2}(e^{LT}-1),
\end{aligned}
$$

第二个不等式利用 $\tau^2\le h\tau$；最后一个不等式由 $(1+L\tau)(1+Lh)^j\le e^{L(\tau+jh)}\le e^{LT}$ 得到。当 $L=0$ 时 $B$ 在 $X$ 上为常值，精确流与冻结段的拼接由自治半群律知完全一致，结论仍成立。

对于任意 $x_0\in X$，取定义域内的初值 $y\to x_0$。利用精确流与近似流的统一稳定性，在 $[0,T]$ 上

$$
\sup_t\|u_h(t;x_0)-u(t;x_0)\|
\le 2e^{LT}\|x_0-y\|+\sup_t\|u_h(t;y)-u(t;y)\|.
$$

先固定 $y$ 令 $h\downarrow0$，再令 $y\to x_0$，即得一般初值的一致收敛。该论证未能统一控制定义域初值对应的速度常数，所以不能从该逼近论证直接得到一般初值的 $O(h)$ 收敛阶。

## 习题

<div data-mb-exercise="ch152-ex01">

证明指数加权一致距离与普通一致距离等价，计算固定点算子的收缩因子，并说明为何区间长度无需满足 $LT<1$。

</div>

<div data-mb-exercise="ch152-ex02">

若 $A=0$、$B(x)=-\lambda x$（$\lambda>0$），求出扰动流，证明 $e^{Lt}$ 稳定界一般不能改进为收缩界。

</div>

<div data-mb-exercise="ch152-ex03">

设 $A=N_C$ 是非空闭凸集的法锥关系。说明先作显式漂移再应用 $A$ 半群为什么可能无定义，并证明冻结漂移步仍定义于所有 $x\in C$。

</div>

<div data-mb-exercise="ch152-ex04">

对 $A=0$、$B(x)=\lambda x$（$\lambda>0$），求冻结漂移法的节点值和精确解；当 $h\to0$、$Nh=T$ 时，确定节点误差的收敛阶。

</div>

<div data-mb-exercise="ch152-ex05">

若 $A=\partial\phi$、$B$ Lipschitz，且图初值满足 $u' +p+B(u)=0$，写出由凸链式法则得到的精确能量等式；若 $B=\nabla\psi$ 且 $\psi$ 在含轨道的开邻域上连续 Fréchet 可微，说明总能量的耗散关系。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十二章)
