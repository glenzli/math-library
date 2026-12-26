# 第一章　群律如何写进坐标环

在特征 $p>0$ 的域 $k$ 中，方程 $t^p=1$ 只有解 $t=1$，因为 $(t-1)^p=t^p-1$。换到代数 $R=k[\eta]/(\eta^2)$ 后，$1+\eta$ 也满足方程，且不同于 $1$。这次换系数没有改变方程，却让一个原先看不见的解出现了。要使群律同时作用于这两种解，就要知道方程在任意测试代数上的取值，并在换系数时让这些群律彼此相容。

## 1.1　用所有测试代数取点

固定交换含幺基环 $k$。记 $\mathsf{CAlg}_k$ 为交换含幺 $k$-代数及保单位 $k$-代数同态组成的范畴，允许零代数。张量积取在 $k$ 上，记 $\iota_R:k\to R$ 为测试代数的结构同态。

对于 $A\in\mathsf{CAlg}_k$，令 $X=\operatorname{Spec}A$，看成 $\operatorname{Spec}k$ 上的仿射概形。记 $X_A$ 为它的点函子，其值写成

$$
X_A(R)=\operatorname{Hom}_{k\text{-alg}}(A,R).
$$

一点 $\alpha:A\to R$ 给每个坐标函数 $a\in A$ 指定取值 $\alpha(a)\in R$。对于 $u:R\to R'$，换系数将 $\alpha$ 送到 $u\circ\alpha$。后复合与恒等同态及复合相容，所以 $X_A$ 是从 $\mathsf{CAlg}_k$ 到集合的协变函子。若 $R$ 为零代数，$X_A(R)$ 只有一个元素。若 $k$ 本身为零环，则测试代数都为零，以下结构等式都在唯一的同态上成立。

**外部输入定理（仿射概形的坐标环）。** 交换含幺环范畴和仿射概形范畴由 $\operatorname{Spec}$ 与取整体截面反等价。对于固定基环 $k$，在 $\operatorname{Spec}k$ 上，$\operatorname{Spec}R\to\operatorname{Spec}A$ 的态射对应 $k$-代数同态 $A\to R$。在任意环同态 $k\to A,k\to B$ 下，$\operatorname{Spec}A\times_{\operatorname{Spec}k}\operatorname{Spec}B$ 由 $A\otimes_k B$ 给出。对任意理想 $I\subseteq A$，商同态 $A\to A/I$ 给出闭浸入 $\operatorname{Spec}(A/I)\hookrightarrow\operatorname{Spec}A$。本书把仿射概形的结构层理论作为先修，借助这些事实把环同态、张量积和商环解释为概形上的态射、纤维积和闭子概形。参见 The Stacks Project 的 [Lemma 26.6.5](https://stacks.math.columbia.edu/tag/01I2)、[Lemma 26.6.7](https://stacks.math.columbia.edu/tag/01I4) 和 [Lemma 26.8.2](https://stacks.math.columbia.edu/tag/01IH)。

例如 $X_{k[t]}(R)$ 和 $R$ 对应，因为指定 $t$ 的像就确定了同态。如果环改为 $k[z]/(z^2)$，指定的元素还须满足平方为零。后一个环的 $k$-点在 $k$ 为域时只有一个，在 $R=k[\eta]/(\eta^2)$ 上却有非零的解 $\alpha(z)=\eta$。

一点如何换系数，正是从点运算找回坐标同态的条件。因为 $A$ 本身也可作为测试代数，任何点 $\alpha:A\to R$ 都由 $X_A(A)$ 中的 $\mathrm{id}_A$ 沿 $\alpha$ 换系数得到。

**命题 1.1（从通用点恢复态射）。** 对 $A,B\in\mathsf{CAlg}_k$，自然变换 $X_A\to X_B$ 与 $k$-代数同态 $B\to A$ 一一对应。$X_A\times X_B$ 自然同构于 $X_{A\otimes_k B}$，其中函子的积按每个 $R$ 取集合的直积。

**证明。** 若 $\Theta:X_A\to X_B$ 为自然变换，则 $f=\Theta_A(\mathrm{id}_A)$ 是 $B\to A$ 的 $k$-代数同态。沿 $\alpha:A\to R$ 使用自然性，有 $\Theta_R(\alpha)=\alpha\circ f$。反过来，任意 $f:B\to A$ 以这个式子定义自然变换，因为继续后复合 $u:R\to R'$ 给出 $u\alpha f$。在 $R=A$ 取 $\alpha=\mathrm{id}_A$ 就恢复 $f$，所以两个构造互逆。

对于第二个结论，若 $\alpha:A\to R$ 与 $\beta:B\to R$，张量积的泛性质给出同态

$$
[\alpha,\beta]:A\otimes_k B\longrightarrow R,\qquad
a\otimes b\longmapsto\alpha(a)\beta(b).
$$

这里 $R$ 可交换，故配对确实是代数同态。由任何同态 $A\otimes_k B\to R$ 沿 $a\mapsto a\otimes 1$ 和 $b\mapsto 1\otimes b$ 限制得到原来的一对同态。纯张量等于这两类元素的积，两步构造互逆。若再后复合 $u:R\to R'$，配对的纯张量公式保持，故该同构自然。$\square$

## 1.2　把群公理变成坐标恒等式

一个**仿射群概形**是 $\operatorname{Spec}k$ 上的仿射概形 $G$，配有乘法 $G\times_k G\to G$、单位 $\operatorname{Spec}k\to G$ 及取逆 $G\to G$，这些态射满足群公理相应的复合等式。每个 $G(R)$ 因此是群，且换系数给出群同态。反过来，若 $X_A(R)$ 对每个测试代数 $R$ 都有群结构，且所有换系数映射都是群同态，便有自然的乘法、单位和取逆。命题 1.1 保证它们来自相应的概形态射，群公理可在各个 $R$ 上检验。

设 $m_A:A\otimes_k A\to A$ 是环乘法 $a\otimes b\mapsto ab$，$u_A:k\to A$ 为结构同态。**交换 Hopf $k$-代数**是在交换 $k$-代数 $A$ 上附加三个 $k$-代数同态

$$
\Delta:A\to A\otimes_k A,\qquad
\varepsilon:A\to k,\qquad
S:A\to A,
$$

依次称作余乘法、余单位和反极。要求下列等式成立，其中张量积用其自然的结合和单位同构识别。

$$
\begin{aligned}
(\Delta\otimes\mathrm{id}_A)\Delta
  &= (\mathrm{id}_A\otimes\Delta)\Delta,\\
(\varepsilon\otimes\mathrm{id}_A)\Delta
  &= \mathrm{id}_A
   = (\mathrm{id}_A\otimes\varepsilon)\Delta,\\
m_A(S\otimes\mathrm{id}_A)\Delta
  &=u_A\varepsilon
   =m_A(\mathrm{id}_A\otimes S)\Delta.
\end{aligned}
$$

这些箭头都指向坐标函数经过运算后所在的环。例如乘法给每个 $a\in A$ 一个定义在两点上的新函数，即 $\Delta(a)$。

**定理 1.2（仿射群概形与交换 Hopf 代数）。** 对任意交换 $k$-代数 $A$，$X_A$ 上与换系数相容的群结构和 $A$ 上的交换 Hopf $k$-代数结构一一对应。对两个这样的对象，群概形态射 $X_A\to X_B$ 对应于保持余乘法、余单位和反极的 $k$-代数同态 $B\to A$，复合顺序反转。

**证明。** 由命题 1.1，群乘法 $X_A\times X_A\to X_A$ 给出 $\Delta:A\to A\otimes A$，从单点函子 $X_k$ 来的单位给出 $\varepsilon:A\to k$，取逆给出 $S:A\to A$。在 $R$ 上，三项运算具有如下公式，其中 $\alpha,\beta\in X_A(R)$。

$$
\alpha*\beta=[\alpha,\beta]\circ\Delta,\qquad
1_{X_A(R)}=\iota_R\circ\varepsilon,\qquad
\alpha^{-1}=\alpha\circ S.
$$

对于第三个点 $\gamma:A\to R$，用 $[\alpha,\beta,\gamma]:A^{\otimes 3}\to R$ 表示三个同态的配对。把公式代入得到

$$
(\alpha*\beta)*\gamma=[\alpha,\beta,\gamma]\circ(\Delta\otimes\mathrm{id})\circ\Delta,\qquad
\alpha*(\beta*\gamma)=[\alpha,\beta,\gamma]\circ(\mathrm{id}\otimes\Delta)\circ\Delta.
$$

故余结合律保证结合性。反过来，取 $R=A^{\otimes 3}$，令三个点分别把 $a$ 送到 $a\otimes1\otimes1$、$1\otimes a\otimes1$、$1\otimes1\otimes a$。此时配对是恒等同态，因此结合性给出余结合律。

用单位代替左点或右点时，配对分别化为 $\alpha\circ(\varepsilon\otimes\mathrm{id}_A)$ 和 $\alpha\circ(\mathrm{id}_A\otimes\varepsilon)$。于是单位公理对应两条余单位恒等式，逆向检查可取 $R=A,\alpha=\mathrm{id}_A$。同理，$[\alpha\circ S,\alpha]=\alpha\circ m_A\circ (S\otimes\mathrm{id}_A)$，而 $[\alpha,\alpha\circ S]=\alpha\circ m_A\circ(\mathrm{id}_A\otimes S)$。两条反极恒等式因此等价于左右逆公理，也可在 $R=A,\alpha=\mathrm{id}_A$ 取回。由 Hopf 结构定义的三条点运算都和换系数相容，因为配对公式和代数同态复合相容。这就证明了两方向的对应。

对自然变换 $X_A\to X_B$，令 $f:B\to A$ 为其对应同态。保持乘法、单位、取逆的条件依次变成 $(f\otimes f)\Delta_B=\Delta_A f$、$\varepsilon_A f=\varepsilon_B$、$fS_B=S_A f$。例如保持乘法等价于在所有配对 $[\alpha,\beta]$ 后两边相同，取 $(R,\alpha,\beta)=(A\otimes A,a\mapsto a\otimes 1,a\mapsto 1\otimes a)$ 给出原式。另两条取 $R=A,\alpha=\mathrm{id}_A$。反方向把这三式代入点运算即可验证群同态条件。点变换按 $\alpha\mapsto\alpha f$ 给出，连续做两次时环同态按反序复合。$\square$

若在每份 $G(R)$ 中交换两点不改变乘积，则 $\Delta$ 与交换张量因子的复合相等。取 $R=A\otimes A$ 的通用点对即可从点乘法读回该等式。反过来，这个等式代入配对公式给出点群的交换律。于是坐标环本身可交换，与点群可交换，是两个各有含义的条件。

## 1.3　加法、乘法和矩阵

加法群 $\mathbb G_{\mathrm a}$ 由 $A=k[t]$ 表示。对 $R$ 上的两点，它们在 $t$ 上的取值相加，由此读出

$$
\Delta(t)=t\otimes 1+1\otimes t,\qquad
\varepsilon(t)=0,\qquad S(t)=-t.
$$

乘法群 $\mathbb G_{\mathrm m}$ 由 $A=k[t,t^{-1}]$ 表示，因为指定 $t$ 的像等价于指定 $R$ 的一个单位。乘积、单位和逆给出

$$
\Delta(t)=t\otimes t,\qquad
\varepsilon(t)=1,\qquad S(t)=t^{-1}.
$$

这里 $\Delta(t)$ 在 $A\otimes A$ 中可逆，逆元为 $t^{-1}\otimes t^{-1}$，所以公式延伸到整个局部化。

矩阵乘法给出多坐标的例子。固定整数 $n\geq 1$，令 $X=(x_{ij})_{1\leq i,j\leq n}$ 为变量矩阵，$D=\det X$，取

$$
A_n=k[x_{ij},w\mid 1\leq i,j\leq n]/(wD-1).
$$

一个 $A_n\to R$ 指定矩阵 $M\in M_n(R)$ 和 $w$ 的像 $z$，满足 $z\det M=1$。若 $M$ 可逆，则行列式乘法给 $\det M\cdot\det(M^{-1})=1$。反过来，若 $\det M$ 是单位，伴随矩阵恒等式给出 $M^{-1}=(\det M)^{-1}\operatorname{adj}(M)$。因此 $X_{A_n}(R)$ 与 $\mathrm{GL}_n(R)$ 一一对应，且 $w$ 的取值正是 $\det M$ 的逆。该对应与换系数相容。

在两个测试矩阵 $M,N$ 上，乘积第 $(i,j)$ 项是 $\sum_\ell M_{i\ell}N_{\ell j}$。行列式乘法和伴随矩阵公式给出

$$
\begin{aligned}
\Delta(x_{ij})&=\sum_{\ell=1}^n x_{i\ell}\otimes x_{\ell j},
&\Delta(w)&=w\otimes w,\\
\varepsilon(x_{ij})&=\delta_{ij},
&\varepsilon(w)&=1,\\
S(x_{ij})&=w\operatorname{adj}(X)_{ij},
&S(w)&=D.
\end{aligned}
$$

这里 $\delta_{ij}$ 在 $i=j$ 时为 $1$，否则为 $0$。这些是实际群运算在通用矩阵或通用矩阵对上的取值，故由定理 1.2 得到定义良好的 Hopf 结构。尤其 $\mathrm{GL}_2$ 的点群可以不交换。取 $k$ 为非零环，两个单位上、下三角矩阵分别在非对角元 $(1,2)$ 与 $(2,1)$ 填 $1$，它们按两个次序相乘会在 $(1,1)$ 项分别给出 $2$ 与 $1$，两者不等。这也给出了 $\Delta$ 不与张量交换相容的实例。

行列式将 $\mathrm{GL}_n(R)$ 送到 $R^\times$，且核由 $\det M=1$ 指定。对一个任意的群概形态射，决定核的方程也来自目标群的单位。[第二章](02_kernels_base_change_and_infinitesimal_points.md)把这个条件写成坐标环的商，并考察换底环时该商如何变化。

## 1.4　习题

<div data-mb-exercise="ags-natural-additive">

**习题 1.1。** 设 $k$ 是特征零的域。证明任意自然族 $F_R:R\to R$（对所有交换 $k$-代数 $R$）都由一个 $f(t)\in k[t]$ 求值得到。若各 $F_R$ 还保持加法，确定 $f$ 的所有可能形式。

</div>

<div data-mb-exercise="ags-upper-unitriangular">

**习题 1.2。** 对测试代数 $R$，令 $U_3(R)$ 为对角元全为 $1$ 的 $3\times 3$ 上三角矩阵群。依次用 $x,y,z$ 记录 $(1,2),(2,3),(1,3)$ 三项。写出代表环及每个生成元的余乘法、余单位和反极。若 $k$ 非零，给出两点说明群律不交换。

</div>

<div data-mb-exercise="ags-diagonal-torus">

**习题 1.3。** 写出对角矩阵群 $(\mathbb G_{\mathrm m})^n\to\mathrm{GL}_n$ 的坐标同态，包括 $w$ 的像。证明该同态满射并给出其核，从而确定这份群态射的闭子概形。

</div>

<div data-mb-exercise="ags-linear-dual-numbers">

**习题 1.4。** 对 $R=k[\eta]/(\eta^2)$，考察 $\mathrm{GL}_n(R)\to\mathrm{GL}_n(k)$ 的核。用 $n\times n$ 的 $k$-矩阵刻画该核的群律，并计算 $I_n+\eta M$ 的行列式。

</div>

<div data-mb-exercise="ags-multiplicative-endomorphism">

**习题 1.5。** 设 $k$ 为域。证明 $\mathbb G_{\mathrm m}$ 的群概形自态射恰为在所有测试代数上取整数幂的映射。可先证明 $k[t,t^{-1}]$ 的任意单位都是 $ct^d$，其中 $c\in k^\times$，$d\in\mathbb Z$。

</div>
