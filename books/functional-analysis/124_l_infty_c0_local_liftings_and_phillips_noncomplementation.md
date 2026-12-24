# 第一百二十四章 ℓ∞/c₀ 的可分子空间等距提升与显式对偶分裂

上一章区分了一致有限维提升与整体线性截面，并证明自反核允许紧性拼接。为了看清这项条件的意义，本章考察典型的商空间 $\ell^\infty/c_0$。第114章已经利用 Phillips 引理证明 $c_0$ 在 $\ell^\infty$ 中无补，本章不重复该引理的证明，而探究这一反例的新结构：每个有限维乃至可分子空间竟然都有精确等距的线性提升，且整个商空间的对偶分裂也可以显式构造。

## 124.1 商范数与有限维等距提升

设 $X=\ell^\infty(\mathbb N;\mathbb R)$ 为有界实序列空间，$M=c_0$ 为趋零的序列构成的闭子空间，$Y=X/M$，$\pi:X\to Y$ 为商映射。对 $x=(x_n)$，

$$
\|\pi x\|=\inf_{z\in c_0}\|x-z\|_\infty=\limsup_{n\to\infty}|x_n|.
$$

事实上，任意 $z\in c_0$，有 $\limsup|x_n-z_n|=\limsup|x_n|$，故距离至少右侧。另一方面，将 $x$ 的前 $N$ 项保留、其余项置零，得到 $z^{(N)}\in c_0$，使 $\|x-z^{(N)}\|_\infty=\sup_{n>N}|x_n|$，取极限给出反向。

**命题（有限维等距线性提升）。** 对每个有限维子空间 $E\subseteq Y$，存在有界线性映射 $S_E:E\to X$，满足 $\pi S_Ey=y$ 且 $\|S_Ey\|_\infty=\|y\|$。

**证明。** 对零维情形结论显然。否则取 $E$ 的一组基并为基向量选原像，线性延拓得到映射 $L:E\to X$，$\pi L$ 为自然嵌入；$L$ 有界，因为定义域有限维。记其坐标形式 $\lambda_n\in E^*$，即 $(Ly)_n=\lambda_n(y)$。令 $P_N:X\to X$ 将前 $N$ 个坐标置零，保留其余。$\|P_N\|\le1$ 且 $\pi P_N=\pi$。对 $y$ 位于 $E$ 的单位球面，函数 $h_N(y)=\|P_N L y\|_\infty$ 连续、随 $N$ 非增，且由商范数公式 $h_N(y)\downarrow\|y\|=1$。单位球面紧，所以收敛一致：对每个 $y$，某个 $N_y$ 使 $h_{N_y}(y)<1+\varepsilon$，连续性给相应开邻域；有限子覆盖中取最大 $N_y$，由非增性保证全部单位向量满足同一不等式。

因此

$$
\sup_{n>N}\|\lambda_n\|=\sup_{\|y\|=1}h_N(y)\longrightarrow1.
$$

单纯的尾截断能做到范数任意接近一。为得到精确的一，对坐标泛函逐个作径向缩放：

$$
\widetilde\lambda_n=\frac{\lambda_n}{\max(1,\|\lambda_n\|)},\qquad
S_Ey=(\widetilde\lambda_n(y))_{n\ge1}.
$$

每个新泛函范数至多一，故 $S_E$ 线性且 $\|S_E\|\le1$。同时

$$
\|\widetilde\lambda_n-\lambda_n\|=(\|\lambda_n\|-1)_+\longrightarrow0.
$$

所以对每个 $y$，$S_Ey-Ly\in c_0$，意味着 $\pi S_Ey=\pi Ly=y$。由于商映射范数至多一，有 $\|y\|\le\|S_Ey\|_\infty\le\|y\|$，即得等距性。

这里每个有限维提升本身可以严格等距，而不是只能在范数上逼近一。各坐标上的缩放参数只依赖原线性泛函 $\lambda_n$，并不依赖输入 $y$，因而保持了提升的线性。

## 124.2 对任意可分子空间的对角提升

**定理（可分子空间等距提升）。** 若 $E\subset Y$ 是任意可分闭子空间，则存在有界线性等距映射 $S:E\to\ell^\infty$，满足 $\pi S y=y$。

**证明。** 取 $E$ 的一列稠密向量 $y_1,y_2,\ldots$，各选一个原像 $x^{(j)}\in\ell^\infty$。记 $E_m=\operatorname{span}\{y_1,\ldots,y_m\}$。由第124.1节，对每个 $m$ 取等距线性提升 $S_m:E_m\to X$。因 $\pi S_m y_j=\pi x^{(j)}$（$j\le m$），差序列 $S_m y_j-x^{(j)}$ 趋零。因此可递归选择严格递增的整数 $N_m$，使

$$
|(S_m y_j)_n-x_n^{(j)}|\le 1/m
\quad(n\ge N_m,\ 1\le j\le m).
$$

每次只有有限个 $j$，可选择统一阈值。对每个满足 $N_m\le n<N_{m+1}$ 的 $n$，在 $E_m$ 上的坐标泛函 $y\mapsto (S_m y)_n$ 范数至多一，以 Hahn–Banach 定理延拓至 $E$ 上的泛函 $\lambda_n$，且 $\|\lambda_n\|\le1$。少量 $n<N_1$ 的坐标可取零泛函。

定义 $S:E\to\ell^\infty$ 为 $Sy=(\lambda_n(y))_n$，显然线性且范数至多一。固定 $j$，当 $n$ 充分大，所在的块 $m=m(n)$ 趋无穷且 $m\ge j$，于是

$$
|(Sy_j)_n-x_n^{(j)}|\le 1/m(n)\longrightarrow0.
$$

故 $\pi Sy_j=y_j$。线性连续性及这些 $y_j$ 的稠密性给 $\pi S=I_E$。再由商映射的收缩性知 $S$ 等距。

这个结论的关键并非在 $m$ 上得到相容提升，而是只要求它们在适当的坐标尾部同时逼近同一有限组代表元，然后用对角分段把这些有限近似变成整条坐标序列。对不可分的整体 $Y$，这一步没有可数稠密组可供使用。

## 124.3 对偶中的原子部分与商空间泛函

对 $\varphi\in X^*$，令 $a_n=\varphi(e_n)$，其中 $e_n$ 为标准单位序列。对任意有限指标集合，取对应符号使 $\sigma_ne_n$ 的和最大范数至多一，便有 $\sum|a_n|\le\|\varphi\|$。因此 $a=(a_n)\in\ell^1$。定义原子部分 $\mathcal A\varphi$ 及余项 $\mathcal N\varphi$：

$$
(\mathcal A\varphi)(x)=\sum_{n\ge1}a_nx_n,\qquad
\mathcal N\varphi=\varphi-\mathcal A\varphi.
$$

$\|\mathcal A\varphi\|=\|a\|_1$（上界由绝对求和，下界取符号序列）。$\mathcal N\varphi$ 在各 $e_n$ 上为零，故在线性张成的范数闭包 $c_0$ 上为零。反过来，任何消去 $c_0$ 的 $\varphi$ 都有 $\mathcal A\varphi=0$；因而有线性直和分解

$$
X^*=\mathcal A X^*\oplus c_0^\perp,\qquad
c_0^\perp=\{\varphi\in X^*:\varphi(z)=0\ \forall z\in c_0\}.
$$

**命题（范数可加分解）。** 对任意 $\varphi\in X^*$，

$$
\|\varphi\|=\|\mathcal A\varphi\|+\|\mathcal N\varphi\|.
$$

**证明。** 由三角不等式，左侧不超过右侧。反向，给定 $\varepsilon>0$，选择 $\|x\|_\infty\le1$ 使 $(\mathcal N\varphi)(x)\ge\|\mathcal N\varphi\|-\varepsilon$（实数情形可以改变 $x$ 的符号）。再取 $N$ 使 $\sum_{n>N}|a_n|\le\varepsilon$，将 $x$ 的前 $N$ 项换成 $a_n$ 的符号，成为 $z$。该修改仅涉及有限坐标，故 $\mathcal N\varphi(z)=\mathcal N\varphi(x)$，且 $\|z\|_\infty\le1$。原子部分满足

$$
(\mathcal A\varphi)(z)\ge\sum_{n\le N}|a_n|-\sum_{n>N}|a_n|
\ge\|a\|_1-2\varepsilon.
$$

于是 $\|\varphi\|\ge\varphi(z)\ge\|\mathcal N\varphi\|+\|a\|_1-3\varepsilon$，令 $\varepsilon\downarrow0$ 即得反向。

因此 $\mathcal N$ 是消去子空间上的范数至多一的投影，原子部分与余项的范数不是一般的相消关系，而是完全可加。这个论证不需要把所有 $\ell^\infty$ 泛函都表示为可数可加的原子测度。

## 124.4 显式构造范数一对偶左逆

商映射的伴随 $\pi^*:Y^*\to X^*$ 是到 $c_0^\perp$ 的等距同构。事实上它显然把 $Y^*$ 的泛函拉回到消去子空间，给 $\|\pi^*\psi\|\le\|\psi\|$；反向任意 $\|y\|\le1$ 可选 $\pi x=y,\|x\|_\infty\le1+\varepsilon$，故 $|\psi(y)|\le(1+\varepsilon)\|\pi^*\psi\|$，令 $\varepsilon\downarrow0$ 得等距。对消去 $c_0$ 的泛函 $\xi$，定义 $\psi(\pi x)=\xi(x)$，这是良定义泛函，且由商范数取下确界得到有界性，所以映射满到该子空间。

于是可直接写出

$$
R=(\pi^*)^{-1}\mathcal N:X^*\to Y^*,\qquad
R\pi^*=I_{Y^*},\quad\|R\|\le1.
$$

因为 $Y\ne\{0\}$，右逆等式和 $\|\pi^*\|=1$ 又保证 $\|R\|\ge1$。由上一章的等价命题，$\widehat S=R^*J_Y:Y\to X^{**}$ 为范数一双对偶截面，满足 $\pi^{**}\widehat S=J_Y$。这项提升的值域在双对偶，而不是原空间。

## 124.5 为什么整体原空间仍无截面

第114.4节已证明 $c_0$ 在 $\ell^\infty$ 中无有界补。为说明与此章对象的准确衔接，假若有界线性 $S:Y\to X$ 满足 $\pi S=I$，则 $I_X-S\pi$ 是有界投影到 $c_0$，且在 $c_0$ 上为恒等。这与第114.4节的 Phillips 引理推论矛盾。反过来，有界补投影也可通过限制商映射于其核得到线性右逆（上一章习题）。

因此本章构造的 $R$ 乃至任何 $R$ 满足 $R\pi^*=I$ 时，均不可能同时从 $\sigma(X^*,X)$ 到 $\sigma(Y^*,Y)$ 弱星连续；否则上一章便能将其还原为原空间截面。

还可推断 $Y$ 不可分：若其可分，第124.2节已给出一个整体等距线性截面，与上述无补定理矛盾。于是不仅一致有限维提升不足以保证整体提升，甚至对每个可分子空间都具有等距提升，也仍不足以保证不可分目标整体可提升。对偶中的范数一投影不能冒充原空间投影，两种对象属于不同空间，所需的弱星连续性正是缺失的环节。

## 习题

<div data-mb-exercise="ch124-ex01">

验证 $\ell^\infty/c_0$ 的范数公式。对任意 $x\in\ell^\infty$，构造一个 $z\in c_0$ 真正达到该距离（不仅用截断序列逼近）。

</div>
<div data-mb-exercise="ch124-ex02">

对 $E$ 的有限维基原像所产生的坐标泛函，证明 $\sup_{n>N}\|\lambda_n\|\to1$（$E\ne\{0\}$）。解释为什么坐标泛函缩放构造保持线性，并给出 $S_E-L$ 的逐坐标衰减界。

</div>
<div data-mb-exercise="ch124-ex03">

详细写出第124.2节的对角构造：当 $E$ 为可分无限维空间时，说明为什么每个 $y_j$ 在所有充分靠后的坐标块都满足误差趋零，并据此证明 $S$ 在整个 $E$ 等距。

</div>
<div data-mb-exercise="ch124-ex04">

用第124.3节的范数可加性证明 $\mathcal A,\mathcal N$ 均为范数一投影（验证值域非零），并证明由此定义的 $R$ 确实是 $\pi^*$ 的范数一左逆。

</div>
<div data-mb-exercise="ch124-ex05">

由第114章的 Phillips 引理（定理114.1）解释若 $P:\ell^\infty\to c_0$ 为有界补投影，则有限可加集合函数 $\mu_j(A)=(P\mathbf1_A)_j$ 如何导致矛盾。由此说明上一章的弱星连续性条件在本例中必失效。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十四章)
