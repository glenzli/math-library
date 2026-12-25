# 第一百二十二章 球面 Fourier 限制、二进 TT* 估计与 Knapp 必要条件

Fourier 变换的 $L^2$ 等距并不直接控制它在一个零 Lebesgue 测度曲面上的取值。曲面的曲率却能通过振荡抵消提供额外估计。本章利用第120章的驻相法，结合二进空间分解与插值，建立球面 Tomas–Stein 型严格次临界限制界，并用一个小球冠说明指数受到何种几何障碍。

## 122.1 限制和延拓的对偶性

在 $\mathbb R^d$（$d\ge2$）采用

$$
\widehat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)dx .
$$

令 $\sigma$ 为单位球面 $S^{d-1}$ 的标准表面测度。对 Schwartz 函数定义限制 $Rf=\widehat f|_{S^{d-1}}$；对 $g\in L^2(S^{d-1},\sigma)$ 定义延拓积分

$$
Eg(x)=\int_{S^{d-1}}e^{ix\cdot\omega}g(\omega)d\sigma(\omega).
$$

球面测度有限，$g$ 可积，故 $Eg$ 是有界连续函数。对 Schwartz 的 $f$，Fubini 给

$$
\int_{S^{d-1}} Rf\,\overline g\,d\sigma
=\int_{\mathbb R^d}f\,\overline{Eg}\,dx.
$$

因而 $R:L^p\to L^2(\sigma)$ 的有界性等价于 $E:L^2(\sigma)\to L^{p'}(\mathbb R^d)$ 的有界性（$p'=p/(p-1)$，$p=1$ 时取 $p'=\infty$）。在 $p=1$，直接用有界性 $|Eg|\le\sigma(S^{d-1})^{1/2}\|g\|_2$ 即可。以下主要考虑 $1<p<2$。

定义核

$$
K(x)=\int_{S^{d-1}}e^{ix\cdot\omega}d\sigma(\omega).
$$

对 Schwartz $f$，复合 $ERf=K*f$，并有

$$
\|Rf\|_{L^2(\sigma)}^2=\int_{\mathbb R^d}(K*f)(x)\overline{f(x)}dx.
$$

因此只要卷积核将 $L^p$ 有界地映到 $L^{p'}$，就可通过 Hölder 估计得到限制界，再由对偶性得到延拓界。

## 122.2 球面曲率的核衰减

旋转不变性说明 $K(x)$ 只依赖 $|x|$。取 $x=Re_d$，$R\ge1$，则积分相位为球面上的高度函数 $\omega_d$。其仅有两个临界点 $\omega=\pm e_d$。在北极和南极分别以 $u\in\mathbb R^{d-1}$ 参数化球面

$$
\omega=(u,\pm\sqrt{1-|u|^2}).
$$

相位在 $u=0$ 的 Hessian 分别为 $-I_{d-1}$、$I_{d-1}$，均非退化；曲面密度在这两图内为 $(1-|u|^2)^{-1/2}$。取光滑局部分割，两个极点附近由第120章的驻相定理各给 $O(R^{-(d-1)/2})$，其余图梯度不为零，以非驻相积分分部得到任意多项式衰减。小 $R$ 的核直接由总测度控制，于是

$$
|K(x)|\le C_d(1+|x|)^{-(d-1)/2}.
$$

这里指数是临界点所在曲面的维数一半，并不是环境 $\mathbb R^d$ 的维数一半。

## 122.3 二进空间核的两个范数

选取径向 $\chi_0\in C_c^\infty(\mathbb R^d)$，在 $|x|\le1$ 为一，在 $|x|\ge2$ 为零，令

$$
\chi_j(x)=\chi_0(2^{-j}x)-\chi_0(2^{-j+1}x)\quad(j\ge1).
$$

则 $\chi_0+\sum_{j\ge1}\chi_j=1$，且 $\chi_j$ 支撑于尺度 $R=2^j$ 的环带。记 $K_j=\chi_j K$、$T_j f=K_j*f$。由核衰减直接得

$$
\|T_j\|_{L^1\to L^\infty}\le C R^{-(d-1)/2}.
$$

另一方面，写 $\chi_j(x)=\chi(x/R)$，其中 $\chi(x)=\chi_0(x)-\chi_0(2x)$，则

$$
\widehat K_j(\xi)=\int_{S^{d-1}}\widehat\chi_j(\xi-\omega)d\sigma(\omega),
\qquad
|\widehat\chi_j(v)|\le C_N R^d(1+R|v|)^{-N}.
$$

第一式由 $\chi_j$ 紧支撑及 Fubini 得到。对于任意 $\xi\in\mathbb R^d$ 和 $r>0$，有一致球冠估计

$$
\sigma(S^{d-1}\cap B(\xi,r))\le C r^{d-1}.
$$

证明：若交集非空，选其中一点 $\omega_0$，交集包含于以 $\omega_0$ 为中心、半径 $2r$ 的球冠；对小 $r$ 用旋转后的局部图及密度有界，得面积至多常数倍 $r^{d-1}$。大 $r$ 由有限总面积得到相同形式的上界。

应用这一估计，在 $|\xi-\omega|\le R^{-1}$ 上积分至多 $C R^d R^{-(d-1)}=C R$。再按

$$
2^{l-1}R^{-1}<|\xi-\omega|\le2^lR^{-1},\qquad l\ge1
$$

分层；每层贡献至多 $C_N R\,2^{-l(N-d+1)}$，选 $N>d-1$ 可求和，得到 $\|\widehat K_j\|_\infty\le C R$。Plancherel 卷积乘子估计给

$$
\|T_j\|_{L^2\to L^2}\le C R.
$$

低频物理块 $K_0$ 平滑且紧支撑，两个范数都有限。术语上这里的分解发生在核的空间变量，不能误认为把球面频率本身分成了大半径环带。

## 122.4 插值和次临界限制定理

令 $1<p<2$，$\theta=2/p'$，则 $1/p=1-\theta/2$、$1/p'=\theta/2$。对上节两条算子界作 Riesz–Thorin 插值，

$$
\|T_j\|_{L^p\to L^{p'}}
\le C R^{-\frac{d-1}{2}(1-\theta)+\theta}
=C R^{-\frac{d-1}{2}+\frac{d+1}{p'}}.
$$

当 $p'>2(d+1)/(d-1)$，即 $p<2(d+1)/(d+3)$ 时，幂次为负，所有 $j$ 的范数界形成收敛几何级数。所以 $T=\sum_{j\ge0}T_j$ 在该算子范数中收敛，并且对 Schwartz 函数等于 $K*f$：截断核 $\chi_0(2^{-J}x)K(x)$ 有一致有界性且逐点趋于 $K$，对可积 $f$ 可用支配收敛；而算子范数收敛的极限也因此与逐点极限一致（可选几乎处处收敛子列）。

由第1节的二次型关系，

$$
\|Rf\|_2^2\le \|K*f\|_{p'}\|f\|_p
\le C\|f\|_p^2 .
$$

故限制延拓为该 $L^p$ 空间上的有界算子；等价地，

$$
\boxed{\|Eg\|_{L^q(\mathbb R^d)}\le C_{d,q}\|g\|_{L^2(\sigma)}
\quad\text{当 }q>\frac{2(d+1)}{d-1}.}
$$

**边界。** 这一简单二进绝对求和论证在等号时每个块仅有一致界，级数不再收敛。经典 Tomas–Stein 定理还包含等号端点；本章没有证明该端点，不能把求和失败误读为端点估计失败。

## 122.5 小球冠与 Knapp 型必要条件

设 $g_\delta$ 是球面北极小球冠的指示函数，以图 $\omega=(u,\sqrt{1-|u|^2})$ 写作 $|u|\le\delta$，$0<\delta\le1/4$。其面积可比于 $\delta^{d-1}$，所以 $\|g_\delta\|_2\asymp\delta^{(d-1)/2}$。取空间盒区域

$$
|x'|\le c\delta^{-1},\qquad |x_d|\le c\delta^{-2}.
$$

把积分乘上模长一因子 $e^{-ix_d}$，新相位为

$$
x'\cdot u+x_d(\sqrt{1-|u|^2}-1).
$$

第一项绝对值至多 $c$；第二项由 $1-\sqrt{1-|u|^2}\le |u|^2$ 也至多 $c$。取 $c$ 足够小，使实部余弦始终大于 $1/2$，得到盒区域内 $|Eg_\delta|\gtrsim\delta^{d-1}$。该盒体积可比于 $\delta^{-(d+1)}$，故对有限 $q$，

$$
\|Eg_\delta\|_q\gtrsim\delta^{d-1-(d+1)/q}.
$$

若统一延拓界成立，和输入范数比较，则必有 $d-1-(d+1)/q\ge(d-1)/2$；否则 $\delta\downarrow0$ 时比值发散。于是

$$
q\ge\frac{2(d+1)}{d-1}
$$

是必要条件。这证明次临界所得指数范围的阈值不可继续降低，但仍不决定恰好等号。两种空间尺度 $\delta^{-1}$ 与 $\delta^{-2}$ 分别源自球面切向的一阶变化和法向高度的二阶曲率。

## 习题

<div data-mb-exercise="ch122-ex01">

证明限制与延拓对偶及二次型公式，并解释 $L^p\to L^{p'}$ 卷积界如何推出 $L^p\to L^2(\sigma)$ 限制界。

</div>

<div data-mb-exercise="ch122-ex02">

从球面高度相位和第120章驻相定理证明 $|K(x)|\lesssim(1+|x|)^{-(d-1)/2}$。

</div>

<div data-mb-exercise="ch122-ex03">

证明任意中心球冠面积上界，并由二进距离分层得到 $\|\widehat K_j\|_\infty\lesssim2^j$。

</div>

<div data-mb-exercise="ch122-ex04">

推导插值后的准确二进幂次，证明严格次临界限制与延拓界，指出等号处论证的具体缺口。

</div>

<div data-mb-exercise="ch122-ex05">

构造小球冠的相干盒，推导延拓指数的 Knapp 必要条件；特别计算 $d=3$ 时的临界 $q$。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十二章)
