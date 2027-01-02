# 第一百二十四章 ℓ∞/c₀ 的可分子空间等距提升与显式对偶分裂

上一章区分了一致有限维提升与整体线性截面，并证明自反核可用紧性方法构造整体截面。本章以商空间 $\ell^\infty/c_0$为例说明自反核假设的作用。第114章已由 Phillips 引理证明 $c_0$ 在 $\ell^\infty$ 中不是互补子空间。本章证明该商空间的每个可分子空间均具有等距线性提升，并给出对偶分裂的显式构造。

## 124.1 商范数与有限维等距提升

设 $X=\ell^\infty(\mathbb N;\mathbb R)$ 为有界实序列空间，$M=c_0$ 为由趋零序列构成的闭子空间，$Y=X/M$，$\pi:X\to Y$ 为商映射。对 $x=(x_n)$，

$$
\|\pi x\|=\inf_{z\in c_0}\|x-z\|_\infty=\limsup_{n\to\infty}|x_n|.
$$

事实上，任意 $z\in c_0$，有 $\limsup|x_n-z_n|=\limsup|x_n|$，故距离不小于右端。另一方面，保留 $x$ 的前 $N$ 项，其余项置零，得到 $z^{(N)}\in c_0$，使 $\|x-z^{(N)}\|_\infty=\sup_{n>N}|x_n|$，令截断指标趋于无穷，得反向不等式。

**命题（有限维等距线性提升）。** 对每个有限维子空间 $E\subseteq Y$，存在有界线性映射 $S_E:E\to X$，满足 $\pi S_Ey=y$ 且 $\|S_Ey\|_\infty=\|y\|$。

**证明。** 零维情形取零映射。否则选取 $E$ 的一组基，并为各基向量选取原像，线性延拓得到映射 $L:E\to X$，$\pi L$ 为自然嵌入；$L$ 有界，因为定义域有限维。记其坐标泛函为 $\lambda_n\in E^*$，即 $(Ly)_n=\lambda_n(y)$。令 $P_N:X\to X$ 将前 $N$ 个坐标置零，保留其余。$\|P_N\|\le1$ 且 $\pi P_N=\pi$。对 $y$ 取遍 $E$ 的单位球面，函数 $h_N(y)=\|P_N L y\|_\infty$ 连续、随 $N$ 非增，且由商范数公式 $h_N(y)\downarrow\|y\|=1$。由单位球面紧性知上述收敛一致：对每个 $y$，某个 $N_y$ 使 $h_{N_y}(y)<1+\varepsilon$，由连续性得到相应开邻域；从有限子覆盖对应的指标中取最大者 $N_y$，由单调性可知全部单位向量满足同一估计。

因此

$$
\sup_{n>N}\|\lambda_n\|=\sup_{\|y\|=1}h_N(y)\longrightarrow1.
$$

尾截断可得到范数任意接近一的提升。为得到等距提升，对坐标泛函逐个作径向缩放：

$$
\widetilde\lambda_n=\frac{\lambda_n}{\max(1,\|\lambda_n\|)},\qquad
S_Ey=(\widetilde\lambda_n(y))_{n\ge1}.
$$

缩放后的各泛函范数均不超过一，故 $S_E$ 线性且 $\|S_E\|\le1$。同时

$$
\|\widetilde\lambda_n-\lambda_n\|=(\|\lambda_n\|-1)_+\longrightarrow0.
$$

故对每个 $y$，$S_Ey-Ly\in c_0$，由此得 $\pi S_Ey=\pi Ly=y$。由于商映射范数至多一，有 $\|y\|\le\|S_Ey\|_\infty\le\|y\|$，故为等距映射。

因此每个有限维子空间都具有等距线性提升。各坐标上的缩放参数只依赖原坐标泛函 $\lambda_n$，而与输入 $y$ 无关，因而保持了提升的线性。

## 124.2 对任意可分子空间的对角提升

**定理（可分子空间等距提升）。** 若 $E\subset Y$ 是任意可分闭子空间，则存在有界线性等距映射 $S:E\to\ell^\infty$，满足 $\pi S y=y$。

**证明。** 取 $E$ 的一稠密序列 $y_1,y_2,\ldots$，逐项选取原像 $x^{(j)}\in\ell^\infty$。记 $E_m=\operatorname{span}\{y_1,\ldots,y_m\}$。由第124.1节，对每个 $m$ 取等距线性提升 $S_m:E_m\to X$。因 $\pi S_m y_j=\pi x^{(j)}$（$j\le m$），差 $S_m y_j-x^{(j)}$ 属于趋零序列空间。因此可递归选择严格递增的整数 $N_m$，使

$$
|(S_m y_j)_n-x_n^{(j)}|\le 1/m
\quad(n\ge N_m,\ 1\le j\le m).
$$

由于每次只涉及有限个 $j$，故可选取统一阈值。对每个满足 $N_m\le n<N_{m+1}$ 的 $n$，在 $E_m$ 上的坐标泛函 $y\mapsto (S_m y)_n$ 范数至多一，由 Hahn–Banach 定理延拓至 $E$ 上的泛函 $\lambda_n$，且 $\|\lambda_n\|\le1$。有限个 $n<N_1$ 的坐标可取零泛函。

定义 $S:E\to\ell^\infty$ 为 $Sy=(\lambda_n(y))_n$，为范数不超过一的线性映射。固定 $j$，对充分大的 $n$，其所在块的指标 $m=m(n)$ 趋无穷且 $m\ge j$，于是

$$
|(Sy_j)_n-x_n^{(j)}|\le 1/m(n)\longrightarrow0.
$$

故 $\pi Sy_j=y_j$。由线性连续性及 $y_j$ 所成集合的稠密性得 $\pi S=I_E$。结合商映射的收缩性知 $S$ 等距。

这一构造并不要求在 $m$ 上取得相容提升，只要求各提升在坐标尾部同时逼近同一组有限个代表元，再由对角分段获得完整的坐标序列。对不可分的整体 $Y$，这一构造中所需的可数稠密集不存在。

## 124.3 对偶中的原子部分与商空间泛函

对 $\varphi\in X^*$，令 $a_n=\varphi(e_n)$，其中 $e_n$ 为标准单位序列。对任意有限指标集合，取对应符号使 $\sigma_ne_n$ 的和最大范数至多一，便有 $\sum|a_n|\le\|\varphi\|$。因此 $a=(a_n)\in\ell^1$。定义原子部分 $\mathcal A\varphi$ 及余项 $\mathcal N\varphi$：

$$
(\mathcal A\varphi)(x)=\sum_{n\ge1}a_nx_n,\qquad
\mathcal N\varphi=\varphi-\mathcal A\varphi.
$$

$\|\mathcal A\varphi\|=\|a\|_1$（上界由绝对求和，下界取符号序列）。$\mathcal N\varphi$ 在各个 $e_n$ 上为零，故在它们线性张成的范数闭包 $c_0$ 上为零。反之，任意消去 $c_0$ 的 $\varphi$ 都有 $\mathcal A\varphi=0$；从而得到线性直和分解

$$
X^*=\mathcal A X^*\oplus c_0^\perp,\qquad
c_0^\perp=\{\varphi\in X^*:\varphi(z)=0\ \forall z\in c_0\}.
$$

**命题（范数可加分解）。** 对任意 $\varphi\in X^*$，

$$
\|\varphi\|=\|\mathcal A\varphi\|+\|\mathcal N\varphi\|.
$$

**证明。** 由三角不等式，左侧不超过右侧。反之，给定 $\varepsilon>0$，选择 $\|x\|_\infty\le1$ 使 $(\mathcal N\varphi)(x)\ge\|\mathcal N\varphi\|-\varepsilon$（实数情形可以改变 $x$ 的符号）。再选取 $N$ 使 $\sum_{n>N}|a_n|\le\varepsilon$，将 $x$ 的前 $N$ 项换成 $a_n$ 的符号，得到 $z$。由于只修改有限坐标，故 $\mathcal N\varphi(z)=\mathcal N\varphi(x)$，且 $\|z\|_\infty\le1$。原子部分满足

$$
(\mathcal A\varphi)(z)\ge\sum_{n\le N}|a_n|-\sum_{n>N}|a_n|
\ge\|a\|_1-2\varepsilon.
$$

于是 $\|\varphi\|\ge\varphi(z)\ge\|\mathcal N\varphi\|+\|a\|_1-3\varepsilon$，令 $\varepsilon\downarrow0$ 得反向不等式。

因此 $\mathcal N$ 是投影至消去子空间且范数不超过一的算子，两个投影分量的范数可加。这个论证无须将所有 $\ell^\infty$ 泛函都表示为可数可加的原子测度。

## 124.4 显式构造范数一对偶左逆

商映射的伴随 $\pi^*:Y^*\to X^*$ 是到 $c_0^\perp$ 的等距同构。事实上，它将 $Y^*$ 中的泛函拉回至消去子空间，故 $\|\pi^*\psi\|\le\|\psi\|$；反之，任给 $\|y\|\le1$ 可选取 $\pi x=y,\|x\|_\infty\le1+\varepsilon$，故 $|\psi(y)|\le(1+\varepsilon)\|\pi^*\psi\|$，令 $\varepsilon\downarrow0$ 得等距。对消去 $c_0$ 的泛函 $\xi$，定义 $\psi(\pi x)=\xi(x)$，此定义无歧义，且由商范数取下确界得到有界性，所以伴随映射到该子空间为满射。

于是可直接写出

$$
R=(\pi^*)^{-1}\mathcal N:X^*\to Y^*,\qquad
R\pi^*=I_{Y^*},\quad\|R\|\le1.
$$

因为 $Y\ne\{0\}$，左逆等式和 $\|\pi^*\|=1$ 推出 $\|R\|\ge1$。由上一章的等价命题，$\widehat S=R^*J_Y:Y\to X^{**}$ 为范数一双对偶截面，满足 $\pi^{**}\widehat S=J_Y$。此处的截面取值于双对偶空间，并非原空间的线性截面。

## 124.5 为什么整体原空间仍无截面

第114.4节已证明 $c_0$ 在 $\ell^\infty$ 中无有界补。为说明与此章对象的准确衔接，假若有界线性 $S:Y\to X$ 满足 $\pi S=I$，则 $I_X-S\pi$ 是有界投影到 $c_0$，且在 $c_0$ 上为恒等。这与第114.4节的 Phillips 引理推论矛盾。反过来，有界补投影也可通过限制商映射于其核得到线性右逆（上一章习题）。

因此本章构造的 $R$，以及任何左逆 $R$ 若满足恒等式 $R\pi^*=I$ 的左逆，均不可能从 $\sigma(X^*,X)$ 到 $\sigma(Y^*,Y)$ 弱星连续；否则由第123章可得到取值于原空间的线性截面。

此外可知 $Y$ 不可分：若其可分，第124.2节将给出整体等距线性截面，与上述无补定理矛盾。故即使目标空间的每个可分子空间均具有等距线性提升，仍不能保证不可分目标空间具有整体有界线性提升。对偶分裂不能推出原空间分裂，关键在于该对偶左逆不具有所需的弱星连续性。

## 习题

<div data-mb-exercise="ch124-ex01">

证明 $\ell^\infty/c_0$ 的范数公式。对任意 $x\in\ell^\infty$，构造一个 $z\in c_0$ 使距离下确界取到。

</div>
<div data-mb-exercise="ch124-ex02">

对 $E$ 的有限维基原像所产生的坐标泛函，证明 $\sup_{n>N}\|\lambda_n\|\to1$（$E\ne\{0\}$）。说明坐标泛函缩放构造为何保持线性，并给出 $S_E-L$ 的逐坐标衰减界。

</div>
<div data-mb-exercise="ch124-ex03">

详细写出第124.2节的对角构造：当 $E$ 为可分无限维空间时，证明每个 $y_j$ 在充分靠后的坐标块上的误差趋零，并据此证明 $S$ 在整个 $E$ 等距。

</div>
<div data-mb-exercise="ch124-ex04">

用第124.3节的范数可加性证明 $\mathcal A,\mathcal N$ 均为范数一投影（验证值域非零），并证明由此定义的 $R$ 为 $\pi^*$ 的范数一左逆。

</div>
<div data-mb-exercise="ch124-ex05">

由第114章的 Phillips 引理（定理114.1）证明若 $P:\ell^\infty\to c_0$ 为有界补投影，则有限可加集合函数 $\mu_j(A)=(P\mathbf1_A)_j$ 则所得条件矛盾。由此说明上一章的弱星连续性条件在本例中必失效。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十四章)
