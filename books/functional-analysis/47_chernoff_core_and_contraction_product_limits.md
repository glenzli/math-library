# 第四十七章　Chernoff 乘积公式与生成元核心

Chernoff 乘积公式从收缩算子族在生成元核心上的一阶一致性出发，建立离散乘积对强连续收缩半群的逼近。本章利用 Poisson 分布估计固定步数误差，经由预解强收敛与隐式 Euler 逼近建立半群收敛，进而证明离散乘积在紧时间区间上的一致强收敛，并推出收缩版 Lie–Trotter 公式。

## 47.1 Poisson 平均与固定步数误差

在 Banach 空间 $X$ 上称 $\|V\|\le1$ 的有界线性算子为收缩。对这样的 $V$，以下引理估计 $n$ 次迭代与步数服从 Poisson 分布的迭代平均之间的误差。

**引理 47.1（Chernoff 的平方根步数界）。** 对正整数 $n$ 与 $x\in X$，
$$
 \|V^n x-e^{n(V-I)}x\|\le\sqrt n\,\|(V-I)x\|.
 \tag{47.1}
$$

**证明。** 指数用绝对收敛的级数定义。因为 $I$ 与 $V$ 交换，
$e^{n(V-I)}x=e^{-n}\sum_{k\ge0}n^kV^kx/k!$。对任意两个迭代次数 $k,n$，将两次迭代之差表示为相邻迭代差的望远镜和，用收缩性得到
$\|V^k x-V^n x\|\le |k-n|\|(V-I)x\|$。上式的权重是均值和方差都为 $n$ 的 Poisson 概率，所以应用三角不等式和 Cauchy–Schwarz 即得 $\mathbb E|k-n|\le \sqrt n$。$\square$

若 $h>0$、$V=F(h)$ 为有界线性收缩算子，则 $A_h=(F(h)-I)/h$ 是有界线性算子，$e^{tA_h}$ 对 $t\ge0$ 为收缩半群，因为在指数展开中将参数 $n$ 替换为 $t/h$ 即得 $F(h)$ 各次幂的 Poisson 加权平均。因而可以用相应的有界生成元半群研究离散乘积极限。

## 47.2 预解强收敛与 Chernoff 乘积公式

以下记 $R(\lambda,G)=(\lambda I-G)^{-1}$，对收缩强连续半群的生成元 $G$ 有 $\|R(\lambda,G)\|\le1/\lambda$（$\lambda>0$）；参见[收缩半群一章](22_contraction_semigroups_and_hille_yosida_approximation.md)。

**引理 47.2（隐式 Euler 逼近的误差估计）。** 若 $S(t)$ 是生成元为 $G$ 的强连续收缩半群，$y\in D(G)$，则对 $t>0$、整数 $m\ge1$，
$$
           \|(I-(t/m)G)^{-m}y-S(t)y\|
                      \le \frac{t}{\sqrt m}\|Gy\|.
 \tag{47.2}
$$

**证明。** 由预解的 Laplace 积分公式可将单步隐式 Euler 算子表示为
$$
      (I-(t/m)G)^{-1}y=\int_0^\infty e^{-r}S(tr/m)y\,dr .
$$
由半群性质和 Fubini 定理，$m$ 次隐式步等于 $\mathbb E S(T)y$，其中 $T$ 为 $m$ 个独立、参数为一的指数随机变量之和乘以 $t/m$。它的均值为 $t$，方差为 $t^2/m$。对定义域向量，强导数为 $S(s)Gy$，所以 $\|S(T)y-S(t)y\|\le |T-t|\|Gy\|$。取期望并应用 Cauchy–Schwarz 不等式即得结论。$\square$

**定理 47.3（收缩版 Chernoff 乘积公式）。** 令 $G$ 生成强连续收缩半群 $S$，$(F(h))_{h\ge0}$ 为有界线性收缩算子族，$F(0)=I$。假设存在 $G$ 的一个线性核心 $\mathcal D\subset D(G)$，即任何 $x\in D(G)$ 都能用 $\mathcal D$ 中同时逼近 $x$ 与 $Gx$ 的序列逼近，并且
$$
     \lim_{h\downarrow0}\frac{F(h)y-y}{h}=Gy\qquad(y\in\mathcal D).
 \tag{47.3}
$$
那么对每个 $x\in X$ 与 $0\le T<\infty$，
$$
                 \lim_{n\to\infty}\sup_{0\le t\le T}
                                \|F(t/n)^n x-S(t)x\|=0 .
 \tag{47.4}
$$

**证明。** 对 $h>0$，令 $A_h=(F(h)-I)/h$，它生成收缩半群。由核心假设，$\mathcal D$ 关于图范数 $\|x\|+\|Gx\|$ 在 $D(G)$ 中稠密。对任意 $\lambda>0$、$y\in\mathcal D$，
$$
 R(\lambda,A_h)(\lambda I-G)y-y
          =R(\lambda,A_h)(A_h-G)y\longrightarrow0 .
$$
$\mathcal D$ 按图范数稠密，且 $\lambda I-G$ 满射，因此 $(\lambda I-G)\mathcal D$ 在 $X$ 稠密。由预解算子的一致有界性， $R(\lambda,A_h)$ 对每个向量强趋于 $R(\lambda,G)$。

固定 $t>0,m\ge1$，取 $\lambda=m/t$。预解强收敛以及一致有界性蕴含固定 $m$ 次幂的强收敛。对 $y\in\mathcal D$ 用 (47.2) 分别逼近 $e^{tA_h}y$ 和 $S(t)y$，误差的上界是 $t(\|A_hy\|+\|Gy\|)/\sqrt m$。由 (47.3)，$\|A_hy\|$ 在 $h$ 小时有统一界；先令 $h\downarrow0$，再令 $m\to\infty$，得到每个固定时刻的半群强收敛。两条半群轨道在 $[0,T]$ 上分别以 $\|A_hy\|,\|Gy\|$ 为 Lipschitz 常数，由有限时间网及等度连续性，收敛在 $[0,T]$ 上一致。

最后对 $0<t\le T$，令 $h=t/n$，由 (47.1)
$$
          \|F(t/n)^n y-e^{tA_{t/n}}y\|
                      \le\frac{t}{\sqrt n}\|A_{t/n}y\|.
$$
右端在该时间区间上一致趋零；$t=0$ 两边相等。由于结论已经对 $\mathcal D$ 上的向量成立，再由 $\mathcal D$ 在 $X$ 中的稠密性以及近似乘积与极限半群的收缩性，可将结论推广至所有 $x$。$\square$

证明依次利用核心上的一阶一致性建立预解强收敛，利用隐式 Euler 逼近建立半群收敛，最后利用 Poisson 步数误差界导出固定步数的乘积极限。原始结果参看 [Chernoff 的乘积公式论文](https://doi.org/10.1016/0022-1236(68)90020-7)。

## 47.3 Lie–Trotter 乘积公式

**推论 47.4（收缩版 Lie–Trotter 公式）。** 若 $A,B$ 各生成强连续收缩半群 $S_A,S_B$，在某个线性子空间 $\mathcal D\subset D(A)\cap D(B)$ 上，$(A+B)|_{\mathcal D}$ 的闭包 $G$ 生成强连续收缩半群 $S_G$，则
$$
                 (S_A(t/n)S_B(t/n))^n x\longrightarrow S_G(t)x
$$
关于 $t$ 在任意紧时间区间上一致。交换两个因子的次序仍有相同强极限。

**证明。** 令 $F(h)=S_A(h)S_B(h)$，它是收缩，且
$$
 \frac{F(h)y-y}{h}
 =S_A(h)\frac{S_B(h)y-y}{h}+\frac{S_A(h)y-y}{h}\longrightarrow By+Ay.
$$
闭包假设使 $\mathcal D$ 成为 $G$ 的核心，因而可用定理 47.3。交换 $A,B$ 仍有相同的一阶导数极限。$\square$

注意，该结论并不保证 $D(A)\cap D(B)$ 上的和必然生成半群，也不保证强收敛可加强为算子范数收敛；下一章将给出高频反例。

## 习题

<div data-mb-exercise="ch47-ex01">

**47.1** 取 $X=\mathbb R$、$V=-I$ 和 $x=1$，计算 (47.1) 左边。说明为什么 (47.1) 在 $V$ 固定时并不保证两种步数下的结果趋于一致。

</div>

<div data-mb-exercise="ch47-ex02">

**47.2** 取 $G=-aI$、$a\ge0$，将 (47.2) 的左边表示为标量差的绝对值；当 $a,t$ 固定，计算它精确至 $m^{-1}$ 阶的渐近主项，与由随机时间的方差所得的上界比较。

</div>

<div data-mb-exercise="ch47-ex03">

**47.3** 在 $L^p(0,\infty)$（$1\le p<\infty$）上，$S(t)f(s)=e^{-ts}f(s)$。设 $F(h)f(s)=(1+hs)^{-1}f(s)$，用定义域向量的截断核心验证 (47.4)，再用逐点收敛与支配收敛给出直接证明。

</div>

<div data-mb-exercise="ch47-ex04">

**47.4** 在 $L^2(0,\infty)$ 上对 $h\ge0$ 定义右移 $R_hf(x)=1_{\{x\ge h\}}f(x-h)$ 和左移 $L_hf(x)=f(x+h)$。直接比较 $R_hL_h$ 与 $L_hR_h$。取 $h=t/n$，证明相应 $n$ 次乘积都强趋于恒等，但其中一种不在算子范数中收敛（$t>0$）。

</div>

<div data-mb-exercise="ch47-ex05">

**47.5** 在 $L^2(0,1)$ 上，一个右移半群作周期回绕，另一个右移半群在左端补零并丢弃移出的一段。两者在 $C_c^\infty(0,1)$ 上的生成元相同。说明为什么单有稠密的切向测试集不能替代定理 47.3 的核心假设。

</div>

[本章习题解答](SOLUTIONS.md#第四十七章)
