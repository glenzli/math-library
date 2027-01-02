# 第一百二十四章 ℓ∞/c₀ 的可分子空间等距提升与显式对偶分裂

上一章区分了一致有限维提升与整体线性截面，并证明自反核可用紧性方法构造整体截面。本章以商空间 $\ell^\infty/c_0$为例说明自反核假设的作用。第114章已由 Phillips 引理证明 $c_0$ 在 $\ell^\infty$ 中不是互补子空间。本章证明该商空间的每个可分子空间均具有等距线性提升，并给出对偶分裂的显式构造。

## 124.1 商范数与有限维等距提升

设 $X=\ell^\infty(\mathbb N;\mathbb R)$ 为有界实序列空间，$M=c_0$ 为由趋零序列构成的闭子空间，$Y=X/M$，$\pi:X\to Y$ 为商映射。对 $x=(x_n)$，

$$
\|\pi x\|=\inf_{z\in c_0}\|x-z\|_\infty=\limsup_{n\to\infty}|x_n|.
$$

对任意 $z\in c_0$，反三角不等式给 $||x_n-z_n|-|x_n||\le|z_n|\to0$，故 $\limsup|x_n-z_n|=\limsup|x_n|$，从而 $\|x-z\|_\infty$ 不小于右端。另一方面令 $z^{(N)}=(x_1,\ldots,x_N,0,\ldots)\in c_0$，则 $\|x-z^{(N)}\|_\infty=\sup_{n>N}|x_n|$；令 $N\to\infty$ 得反向不等式。

**命题（有限维等距线性提升）。** 对每个有限维子空间 $E\subseteq Y$，存在有界线性映射 $S_E:E\to X$，满足 $\pi S_Ey=y$ 且 $\|S_Ey\|_\infty=\|y\|$。

零维情形取零映射。否则取 $E$ 的一组基并为各基向量选取原像，线性延拓为 $L:E\to X$，因定义域有限维而有界，且 $\pi L$ 为自然嵌入。对每个 $n$ 令 $\lambda_n\in E^*$ 为第 $n$ 个坐标泛函，即 $(Ly)_n=\lambda_n(y)$。令 $P_N:X\to X$ 将前 $N$ 个坐标置零而保留其余，$\|P_N\|\le1$ 且 $\pi P_N=\pi$。在单位球面上，$h_N(y)=\|P_NLy\|_\infty$ 连续、随 $N$ 非增；由商范数公式 $h_N(y)\downarrow1$。给定 $\varepsilon>0$，对每个单位向量 $y$，选 $N_y$ 使 $h_{N_y}(y)<1+\varepsilon$，连续性给出相应开邻域。由紧性选有限子覆盖，取其相应指标最大值 $N_0$。则对任意单位向量 $y'$，有 $1\le h_N(y')<1+\varepsilon$ 当 $N\ge N_0$，故收敛一致。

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

取可分闭子空间 $E$ 的范数稠密序列 $y_1,y_2,\ldots$（若为零空间，取零映射即可），逐项选原像 $x^{(j)}\in\ell^\infty$，使 $\pi x^{(j)}=y_j$。记 $E_m=\operatorname{span}\{y_1,\ldots,y_m\}$，由124.1节对每个 $m$ 取等距线性提升 $S_m:E_m\to X$。因 $j\le m$ 时 $\pi S_m y_j=\pi x^{(j)}=y_j$，故 $S_m y_j-x^{(j)}\in c_0$。对每个 $m$，先选择使下述有限多项尾部条件成立的阈值，再将其增大以保证 $N_m>N_{m-1}$（令 $N_0=0$），得到

$$
|(S_m y_j)_n-x_n^{(j)}|\le 1/m
\quad(n\ge N_m,\ 1\le j\le m).
$$

由于每次只涉及有限个 $j$，故可选取统一阈值。对每个满足 $N_m\le n<N_{m+1}$ 的 $n$，在 $E_m$ 上的坐标泛函 $y\mapsto (S_m y)_n$ 范数至多一，由 Hahn–Banach 定理延拓至 $E$ 上的泛函 $\lambda_n$，且 $\|\lambda_n\|\le1$。有限个 $n<N_1$ 的坐标可取零泛函。

定义 $S:E\to\ell^\infty$ 为 $Sy=(\lambda_n(y))_n$，为范数不超过一的线性映射。固定 $j$，对充分大的 $n$，其所在块的指标 $m=m(n)$ 趋无穷且 $m\ge j$，于是

$$
|(Sy_j)_n-x_n^{(j)}|\le 1/m(n)\longrightarrow0.
$$

故对每个 $j$，$\pi Sy_j=\pi x^{(j)}=y_j$。设 $\iota_E:E\hookrightarrow Y$ 为自然嵌入，则 $\pi S$ 和 $\iota_E$ 均有界线性，并在稠密序列上相等，故 $\pi S=\iota_E$。再由 $\pi$ 的收缩性和 $\|S\|\le1$，有 $\|y\|=\|\pi Sy\|\le\|Sy\|\le\|y\|$，故 $S$ 等距。

这一构造并不要求在 $m$ 上取得相容提升，只要求各提升在坐标尾部同时逼近同一组有限个代表元，再由对角分段获得完整的坐标序列。对不可分的整体 $Y$，这一构造中所需的可数稠密集不存在。

## 124.3 对偶中的原子部分与商空间泛函

对 $\varphi\in X^*$，令 $a_n=\varphi(e_n)$，其中 $e_n$ 为标准单位序列。任给有限指标集 $F$，选择 $\sigma_n\in\{-1,1\}$ 使 $\sigma_na_n=|a_n|$（零值时任选）。由于 $\|\sum_{n\in F}\sigma_ne_n\|_\infty\le1$，有 $\sum_{n\in F}|a_n|=\varphi(\sum_{n\in F}\sigma_ne_n)\le\|\varphi\|$。取有限部分和上确界得 $\sum_n|a_n|\le\|\varphi\|$，故 $a=(a_n)\in\ell^1$。定义原子部分 $\mathcal A\varphi$ 与余项 $\mathcal N\varphi$ 为

$$
(\mathcal A\varphi)(x)=\sum_{n\ge1}a_nx_n,\qquad
\mathcal N\varphi=\varphi-\mathcal A\varphi.
$$

由绝对求和与取符号序列可知 $\|\mathcal A\varphi\|=\|a\|_1$；且 $\mathcal A$ 关于 $\varphi$ 线性，$\|\mathcal A\|\le1$。由于 $(\mathcal A\varphi)(e_n)=a_n$，有 $\mathcal A^2=\mathcal A$，而 $\mathcal N=I-\mathcal A$ 为有界线性投影。$\mathcal N\varphi$ 在每个 $e_n$ 上取零，由连续性在其线性张成的范数闭包 $c_0$ 上取零。反之，任意消去 $c_0$ 的 $\varphi$ 满足 $\mathcal A\varphi=0$，即 $\mathcal N\varphi=\varphi$。所以得到直和分解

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

商映射的伴随 $\pi^*:Y^*\to X^*$ 满足 $(\pi^*\psi)(x)=\psi(\pi x)$，把 $Y^*$ 映至消去子空间 $c_0^\perp$。因 $\|\pi\|\le1$，有 $\|\pi^*\psi\|\le\|\psi\|$。反之，任给 $\|y\|\le1$ 及 $\varepsilon>0$，由商范数定义选取原像 $x$ 使 $\pi x=y$、$\|x\|_\infty\le1+\varepsilon$，故 $|\psi(y)|\le(1+\varepsilon)\|\pi^*\psi\|$，取上确界并令 $\varepsilon\downarrow0$ 得等距性。若 $\xi\in c_0^\perp$，令 $\psi(\pi x)=\xi(x)$，因为两个原像之差属于 $c_0$，所以定义无歧义且线性。对所有原像取下确界得 $|\psi(y)|\le\|\xi\|\|y\|$，故 $\psi\in Y^*$，且 $\pi^*\psi=\xi$。

于是可直接写出

$$
R=(\pi^*)^{-1}\mathcal N:X^*\to Y^*,\qquad
R\pi^*=I_{Y^*},\quad\|R\|\le1.
$$

因为常一序列的商范数为一，$Y\ne\{0\}$。于是 $R\pi^*=I_{Y^*}$ 与 $\|\pi^*\|=1$ 给出 $1=\|I_{Y^*}\|\le\|R\|$，故 $\|R\|=1$。由123.3节，$\widehat S=R^*J_Y:Y\to X^{**}$ 满足 $\pi^{**}\widehat S=J_Y$，$\|\widehat S\|\le1$。再由 $J_Y$ 等距及 $\|\pi^{**}\|=\|\pi\|=1$，对每个 $y$ 有 $\|y\|\le\|\widehat Sy\|$，故该双对偶截面实际上等距。其取值于双对偶空间。

## 124.5 为什么整体原空间仍无截面

第114.4节已证明 $c_0$ 在 $\ell^\infty$ 中无有界补。为说明与此章对象的准确衔接，假若有界线性 $S:Y\to X$ 满足 $\pi S=I$，则 $I_X-S\pi$ 是有界投影到 $c_0$，且在 $c_0$ 上为恒等。这与第114.4节的 Phillips 引理推论矛盾。反过来，若 $P$ 为到 $c_0$ 的有界补投影，则商映射 $\pi$ 限制于 $\ker P$ 后为有界线性双射，其有界逆就是线性右逆（上一章习题）。

任意有界线性对偶左逆 $R:X^*\to Y^*$，若满足 $R\pi^*=I_{Y^*}$，均不可能同时关于 $\sigma(X^*,X)$ 与 $\sigma(Y^*,Y)$ 弱星连续。否则由123.3节的等价性可得到取值于原空间的有界线性截面，矛盾。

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
