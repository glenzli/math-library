# 第十六章　复射影空间的 K 环：一条线丛产生所有次数

在复射影空间里，线丛的虚差平方以后远未归零；它的幂逐层记录新的偶维胞腔。胞腔的长正合列先告诉我们每一层多出一个整数，却没有告诉我们这条线丛的幂究竟生成整个整数格，还是只生成某个有限指数的子群。为排除这个差别，需要拿新幂的首个非零 Chern 特征标与球面生成元逐项对照。这样一来，有理公式就用于确定一个整数倍，而不是把整个问题偷偷改成有理系数。

## 16.1　输入的 Bott 形式与球面归一

本章使用复拓扑 K 理论。对有限 CW 对 $(X,A)$，记 $K^i(X,A)=\widetilde K^i(X/A)$；例如 $K^0(X)$ 沿用向量丛的 Grothendieck 环。记 $X_+$ 为加一个不相交的基点，$K^1(X)$ 可用 $\widetilde K^0(S^1\wedge X_+)$ 表示（用二周期性识别次数 $-1$ 与 $1$）。外积在约化群上取值于压积空间的约化群；越过子空间的限制由对的长正合列控制。

本章外引两件事。第一，复 K 理论对 CW 对有长正合列，且与二维球面 Bott 类 $\beta$ 的外积给出二重悬挂同构。取 $\beta=1-[\gamma_1]$，其中 $\gamma_1$ 是 $\mathbf{CP}^1\simeq S^2$ 上的重言线丛；[第十三章](13_complex_sphere_clutching_and_k_ring.md)的绕数计算已给出这是约化群生成元。于是
$$
\widetilde K^0(S^{2r})=\mathbb Z\beta^{\boxtimes r},\qquad
\widetilde K^1(S^{2r})=0\quad(r\ge1).
\tag{16.1}
$$
第二，使用自然的 Chern 特征标 $\operatorname{ch}:K^0(X)\to H^{\mathrm{even}}(X;\mathbb Q)$，它对直和可加、对张量积及外积相乘，并满足 $\operatorname{ch}([L])=\exp(c_1(L))$。这些性质也可从分裂原理看出：在复旗标丛上按线丛商计算 $\sum_i \exp(c_1(L_i))$，因为这是根的对称式，且普通上同调拉回单射，可以唯一读回原空间。Bott 周期性、K 长正合列和特征标的背景见 [Allen Hatcher，Vector Bundles and K-Theory，第 2、4 章](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf)。下面不把射影空间 K 环当作外引命题。

令 $h=c_1(\gamma_1^\vee)$，是定向的二次生成元，则 $\operatorname{ch}(\beta)=1-\exp(-h)=h$。在 $(S^2)^r$ 上，乘积类的特征标就是各因子所拉回的二次生成元的乘积；它正是压积球面 $S^{2r}$ 的顶次生成元的拉回。压积商在顶次上同调中给同构（只塌缩真因子含基点的胞腔），故 $\operatorname{ch}(\beta^{\boxtimes r})$ 是球面顶次的**单位**生成元，按这个积定向取正。

## 16.2　删去一个超平面，剩一个整数方向

令 $X_n=\mathbf{CP}^n$，$\gamma$ 为其重言复线丛，记
$$
x=1-[\gamma]\in K^0(X_n),\qquad h=c_1(\gamma^\vee).
$$
超平面 $X_{n-1}\hookrightarrow X_n$ 的补集为 $\mathbb C^n$：在最后坐标非零的图中将它归一为一。因此商 $X_n/X_{n-1}$ 是 $\mathbb C^n$ 的一点紧化 $S^{2n}$。普通上同调为 $\mathbb Z[h]/(h^{n+1})$：每个偶维胞腔各给一个自由生成元，超平面是 $\gamma^\vee$ 的一个横截面零集，连续取互相横截的 $j$ 个超平面给余维 $j$ 的射影子空间，故其对偶类是 $h^j$，在对应 $\mathbf{CP}^j$ 上度数为一。特别商映射 $q_n:X_n\to S^{2n}$ 拉回顶次生成元得到 $h^n$，可选球面的方向使符号为正。

**定理 16.1（整数射影 K 环）。** 对每个 $n\ge0$，
$$
K^0(X_n)=\mathbb Z[x]/(x^{n+1}),\qquad K^1(X_n)=0,
\tag{16.2}
$$
且限制到 $X_{n-1}$ 就把同名的 $x$ 送到同名的 $x$。

**证明。** $n=0$ 是点。用 $X_{n-1}\subset X_n$ 的长正合列、(16.1) 和归纳的奇次消失，得
$$
0\longrightarrow\widetilde K^0(S^{2n})
\xrightarrow{\ q_n^*\ }K^0(X_n)
\longrightarrow K^0(X_{n-1})\longrightarrow0,
\qquad K^1(X_n)=0 .
\tag{16.3}
$$
线丛的限制兼容，所以 $x^n$ 限制后为零。于是 $x^n=c\,q_n^*(\beta^{\boxtimes n})$，其中 $c$ 是整数。取适合商映射的球面定向（若有必要将球面生成元换号），右边生成元的特征标为 $h^n$。而 $\operatorname{ch}(x^n)=(1-e^{-h})^n=h^n$，更高幂已为零。因此 $c=1$，并非一般的非零倍。由 (16.3)，$1,x,\ldots,x^{n-1}$ 提升了商的一组整数基，加上 $x^n$ 后恰是 $K^0(X_n)$ 的整数基。最后 $x^{n+1}$ 同样落入核，只能是 $x^n$ 的整数倍，但其特征标为零，故此倍数为零。这完成环关系与无挠加法结构的归纳。$\square$

这里有理特征标只用来测准一个已知位于整数循环子群里的类。仅凭有理环的结构，不能判断 $x^n$ 是否为整数基；真正的完整性证据是球面顶次生成元的归一及 (16.3) 的短正合列。

## 16.3　低阶截断可以直接展开

在 $X_2$ 上，$\operatorname{ch}(x)=h-\tfrac12h^2$ 与 $\operatorname{ch}(x^2)=h^2$。所以有理类 $h$ 自己不在整数 K 类的像里：它需要 $x+\tfrac12x^2$。反过来，$[\gamma^\vee]=(1-x)^{-1}=1+x+x^2$，这里逆使用的是已证过的幂零关系，而不是无穷级数的收敛。下一章会在同一个整数环里算线丛圆周丛的挠元；那一步若改用有理数，就会把挠元全部丢掉。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 对 $X_2$，给出有理类 $u+a h+b h^2$ 是某个整数 K 类的 Chern 特征标的充要条件。用它判断 $1+h$、$2-3h+\tfrac32h^2$ 是否在像中。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 在 $\mathbf{CP}^2$ 上，用整数基写出 $[\gamma^{\otimes2}]+[(\gamma^\vee)^{\otimes2}]-2$，再给定任意整数 $m$ 展开 $[\gamma^{\otimes m}]$ 到二阶（负幂理解为对偶）。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 设 $f:\mathbf{CP}^n\to\mathbf{CP}^n$ 满足 $f^*h=d h$。利用复线丛由第一 Chern 类分类，求 $f^*x$ 和 $f^*(x^n)$。$d$ 为负时同样处理，不假定 $f$ 是复解析映射。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 由射影空间在 $\ell$ 处的复切空间是 $\operatorname{Hom}(\ell,\mathbb C^{n+1}/\ell)$，推出切丛的 K 类。把 $n=2$ 时的结果写成整数基和 Chern 特征标。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 若 $0\le m<n$，计算 $K^0(\mathbf{CP}^n,\mathbf{CP}^m)$、$K^1(\mathbf{CP}^n,\mathbf{CP}^m)$，并把相对零次群标成绝对 K 环中的一个理想。用已知基证明限制满射。

</div>
