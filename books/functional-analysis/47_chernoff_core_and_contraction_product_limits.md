# 第四十七章　只在一个算子核心上校对小步，何时能得到整条演化

把总时间拆成很多小段，每段用一个容易计算的收缩算子，最后能不能回到原来的演化？有限维里，检查一步与目标矩阵指数的一阶项是否相同通常就够了。生成元无界以后，不能再对所有初值求一步导数；关键改为选出一批既能做计算、又能以图范数逼近全定义域的初值。还需要解释为何固定次数的乘积可换成半群，以及怎样让误差对整段时间同时趋零。

## 47.1 随机改变步数，换成一个可分析的半群

在 Banach 空间 $X$ 上称 $\|V\|\le1$ 的有界线性算子为收缩。对这样的 $V$，下式把 $n$ 步与其 Poisson 化的步数联系起来。

**引理 47.1（Chernoff 的平方根步数界）。** 对正整数 $n$ 与 $x\in X$，
$$
 \|V^n x-e^{n(V-I)}x\|\le\sqrt n\,\|(V-I)x\|.
 \tag{47.1}
$$

**证明。** 指数用绝对收敛的级数定义。因为 $I$ 与 $V$ 交换，
$e^{n(V-I)}x=e^{-n}\sum_{k\ge0}n^kV^kx/k!$。对任意两个步数 $k,n$，将差写成相邻步数的望远镜和，用收缩性得到
$\|V^k x-V^n x\|\le |k-n|\|(V-I)x\|$。上式的权重是均值和方差都为 $n$ 的 Poisson 概率，所以对求和用三角不等式和 Cauchy–Schwarz 即得 $\mathbb E|k-n|\le \sqrt n$。$\square$

若 $V=F(h)$，那么 $A_h=(F(h)-I)/h$ 是有界算子，且 $e^{tA_h}$ 本身是收缩半群：在指数展开里把 $n$ 换成 $t/h$，仍为 $F(h)$ 的幂的概率加权平均。换句话说，离散步数固定的乘积旁边已经有一条真正的连续演化。

## 47.2 用预解和另一种随机时间传递半群

以下记 $R(\lambda,G)=(\lambda I-G)^{-1}$，对收缩强连续半群的生成元 $G$ 有 $\|R(\lambda,G)\|\le1/\lambda$（$\lambda>0$）；参见[收缩半群一章](22_contraction_semigroups_and_hille_yosida_approximation.md)。

**引理 47.2（隐式 Euler 的可复用误差）。** 若 $S(t)$ 是生成元为 $G$ 的强连续收缩半群，$y\in D(G)$，则对 $t>0$、整数 $m\ge1$，
$$
           \|(I-(t/m)G)^{-m}y-S(t)y\|
                      \le \frac{t}{\sqrt m}\|Gy\|.
 \tag{47.2}
$$

**证明。** 预解的 Laplace 积分把一次隐式步写成
$$
      (I-(t/m)G)^{-1}y=\int_0^\infty e^{-r}S(tr/m)y\,dr .
$$
使用半群性质和 Fubini，$m$ 次隐式步等于 $\mathbb E S(T)y$，其中 $T$ 是 $m$ 个独立单位指数变量之和乘 $t/m$。它的均值为 $t$，方差为 $t^2/m$。对定义域向量，强导数为 $S(s)Gy$，所以 $\|S(T)y-S(t)y\|\le |T-t|\|Gy\|$。取期望即得所写界。$\square$

**定理 47.3（收缩版 Chernoff 乘积公式）。** 令 $G$ 生成强连续收缩半群 $S$，$F(h)$ 为收缩算子族，$F(0)=I$。假设存在 $G$ 的一个线性核心 $\mathcal D\subset D(G)$，即任何 $x\in D(G)$ 都能用 $\mathcal D$ 中同时逼近 $x$ 与 $Gx$ 的序列逼近，并且
$$
     \lim_{h\downarrow0}\frac{F(h)y-y}{h}=Gy\qquad(y\in\mathcal D).
 \tag{47.3}
$$
那么对每个 $x\in X$ 与 $T<\infty$，
$$
                 \lim_{n\to\infty}\sup_{0\le t\le T}
                                \|F(t/n)^n x-S(t)x\|=0 .
 \tag{47.4}
$$

**证明。** 令 $A_h=(F(h)-I)/h$，它生成收缩半群。对任意 $\lambda>0$、$y\in\mathcal D$，
$$
 R(\lambda,A_h)(\lambda I-G)y-y
          =R(\lambda,A_h)(A_h-G)y\longrightarrow0 .
$$
$\mathcal D$ 按图范数稠密，且 $\lambda I-G$ 满射，因此 $(\lambda I-G)\mathcal D$ 在 $X$ 稠密。各预解一致有界，所以 $R(\lambda,A_h)$ 对每个向量强趋于 $R(\lambda,G)$。

固定 $t>0,m\ge1$，取 $\lambda=m/t$。预解强收敛以及一致有界性可以逐次传给固定 $m$ 次幂。对 $y\in\mathcal D$ 用 (47.2) 分别近似 $e^{tA_h}y$ 和 $S(t)y$，误差的上界是 $t(\|A_hy\|+\|Gy\|)/\sqrt m$。由 (47.3)，$\|A_hy\|$ 在 $h$ 小时有统一界；先令 $h\downarrow0$，再令 $m\to\infty$，得到逐时的半群收敛。两条轨道在 $[0,T]$ 上分别以 $\|A_hy\|,\|Gy\|$ 为 Lipschitz 常数，故用一个有限时间网格把收敛提升为对 $[0,T]$ 一致。

最后对 $0<t\le T$，令 $h=t/n$，由 (47.1)
$$
          \|F(t/n)^n y-e^{tA_{t/n}}y\|
                      \le\frac{t}{\sqrt n}\|A_{t/n}y\|.
$$
右边对整个窗口趋零；$t=0$ 两边相等。已证 $\mathcal D$ 上的结论，再用 $\mathcal D$ 在 $X$ 中稠密、乘积与极限都是收缩，将结论传给所有 $x$。$\square$

这条证明将三件事分开：小步切向决定预解，隐式 Euler 将预解传给半群，Poisson 步数界再回到固定次数的乘积。原始结果参看 [Chernoff 的乘积公式论文](https://doi.org/10.1016/0022-1236(68)90020-7)。

## 47.3 两条各自可算的演化怎样合成

**推论 47.4（收缩版 Lie–Trotter 公式）。** 若 $A,B$ 各生成强连续收缩半群 $S_A,S_B$，在某个线性子空间 $\mathcal D\subset D(A)\cap D(B)$ 上，$(A+B)|_{\mathcal D}$ 的闭包 $G$ 生成强连续收缩半群 $S_G$，则
$$
                 (S_A(t/n)S_B(t/n))^n x\longrightarrow S_G(t)x
$$
对 $t$ 的任意有限窗口一致。反过来排列两因子也有相同强极限。

**证明。** 令 $F(h)=S_A(h)S_B(h)$，它是收缩，且
$$
 \frac{F(h)y-y}{h}
 =S_A(h)\frac{S_B(h)y-y}{h}+\frac{S_A(h)y-y}{h}\longrightarrow By+Ay.
$$
闭包假设使 $\mathcal D$ 成为 $G$ 的核心，因而可用定理 47.3。交换 $A,B$ 仍有同一个一阶切向。$\square$

结论没有说 $D(A)\cap D(B)$ 上的和自动生成半群，也没有说强收敛会变成算子范数收敛；后一问题会在下一章用高频例子区分。

## 习题

<div data-mb-exercise="ch47-ex01">

**47.1** 取 $X=\mathbb R$、$V=-I$ 和 $x=1$，算出 (47.1) 左边。说明为什么 (47.1) 在 $V$ 固定时并不保证两种步数下的结果越来越接近。

</div>

<div data-mb-exercise="ch47-ex02">

**47.2** 取 $G=-aI$、$a\ge0$，将 (47.2) 的左边化成两个标量的差；当 $a,t$ 固定，计算它精确到 $m^{-1}$ 阶的首项，与抽样方差给出的界比较。

</div>

<div data-mb-exercise="ch47-ex03">

**47.3** 在 $L^p(0,\infty)$（$1\le p<\infty$）上，$S(t)f(s)=e^{-ts}f(s)$。设 $F(h)f(s)=(1+hs)^{-1}f(s)$，用定义域向量的截断核心验证 (47.4)，再写一个逐点加支配收敛的核对。

</div>

<div data-mb-exercise="ch47-ex04">

**47.4** 在 $L^2(0,\infty)$ 上对 $h\ge0$ 定义右移 $R_hf(x)=1_{\{x\ge h\}}f(x-h)$ 和左移 $L_hf(x)=f(x+h)$。直接比较 $R_hL_h$ 与 $L_hR_h$。取 $h=t/n$，证明相应 $n$ 次乘积都强趋于恒等，但其中一种不在算子范数中收敛（$t>0$）。

</div>

<div data-mb-exercise="ch47-ex05">

**47.5** 在 $L^2(0,1)$ 上，一个右移半群作周期回绕，另一个右移半群在左端补零并丢弃移出的一段。两者在 $C_c^\infty(0,1)$ 上的生成元相同。说明为什么单有稠密的切向测试集不能替代定理 47.3 的核心假设。

</div>

[本章习题解答](SOLUTIONS.md#第四十七章)
