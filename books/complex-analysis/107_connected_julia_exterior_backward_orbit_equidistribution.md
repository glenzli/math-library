# 第一百零七章　连通填充 Julia 集的逃逸点前像等分布

第105章利用连续外等势线的归一化角度测度构造了连通填充 Julia 集的边界不变概率 $\mu$。本章证明，对任意固定逃逸点，其各次迭代的全部前像的等权测度具有同一弱极限。在全局 Böttcher 坐标下，各前像精确对应于外圆的均匀根网格。由上章的 Hardy 一致采样界，可将临近单位圆的离散网格平均与几乎处处定义的 Julia 边界测度联系起来，而无须假设边界映射处处连续。

## 107.1 外域前像的根网格表示

保持第104、105章条件：$p$ 为首一次数 $d\ge2$ 的多项式，填充 Julia 集 $K$ 连通，$\Phi:A_\infty\cup\{\infty\}\to\{|w|>1\}\cup\{\infty\}$ 为全局 Böttcher 共形映射，$\Psi=\Phi^{-1}$。任取 $z_0\in A_\infty\subset\mathbb C$，令

$$
w_0=\Phi(z_0)=e^{c+i\vartheta},\qquad c>0.
$$

由逃逸域的完全不变性，方程 $p^{\circ n}(z)=z_0$ 的所有根均位于逃逸域。利用共轭关系 $\Phi(p^{\circ n}(z))=\Phi(z)^{d^n}$，这些根与方程 $w^{d^n}=w_0$ 在外单位圆盘内的解一一对应。令 $N=d^n$，则全部前像点为

$$
z_{n,j}=\Psi(R_N e^{it_j}),\qquad
R_N=e^{c/N},\quad t_j=\frac{\vartheta+2\pi j}{N},\quad 0\le j<N.
$$

这些前像点互不相同，且均为单根。由于外域上的 $\Phi$ 与 $\Psi$ 均为共形映射，幂映射在非零点的导数亦非零，故对共轭关系求导即得 $p^{\circ n}$ 在各前像点的导数非零。因此定义等权前像测度

$$
\nu_n=\frac1N\sum_{j=0}^{N-1}\delta_{z_{n,j}}.
$$

其问题是 $\nu_n$ 在 $n\to\infty$ 时的弱极限。

## 107.2 Laurent 截断的离散尾控制

由第105章，$H(\zeta)=\Psi(1/\zeta)-1/\zeta$ 为有界解析圆盘函数，因此属于 $H^2$。写 $H(\zeta)=\sum_{k\ge0}b_k\zeta^k$，令

$$
H_L(\zeta)=\sum_{k=0}^L b_k\zeta^k,\qquad
\Psi_L(w)=w+H_L(1/w),\qquad
e_L=\sum_{k>L}|b_k|^2.
$$

$e_L\to0$。在 $w_{n,j}=R_N e^{it_j}$ 处，取倒数得到网格 $R_N^{-1}e^{-it_j}=e^{-c/N}e^{-it_j}$，它仍为均匀网格（旋转角取反并重新排列指标）。对 Hardy 尾 $H-H_L$ 应用第106章，

$$
\frac1N\sum_j|\Psi(w_{n,j})-\Psi_L(w_{n,j})|^2
\le\frac{e_L}{1-e^{-2c}}.
$$

另一方面，由第105章的径向落点 $\ell(\theta)$ 及 Hardy 边界值，

$$
\ell(\theta)=e^{i\theta}+H^*(e^{-i\theta})\quad\text{几乎处处},
$$

所以

$$
\int|\ell(\theta)-\Psi_L(e^{i\theta})|^2dm(\theta)=e_L.
$$

两式分别给出离散前像点与连续外角边界值相对于同一有限 Laurent 表示的均方误差控制。第一式不预设各前像角对应的边界落点存在，因为它直接在外域中评价有限点列，而非在各角度取径向边界值。

## 107.3 连续测试函数的截断误差

固定有界连续函数 $f:\mathbb C\to\mathbb R$，记 $B=\|f\|_\infty$。对充分大的 $n$，有 $1<R_N\le2$，故真实前像点 $z_{n,j}$ 均位于某固定闭圆盘内（由第105章证明的外环带 $1<|w|\le2$ 的逆像统一模界）。此外径向落点 $\ell$ 也位于同一圆盘内。记该圆盘半径为 $B_0$，并取 $0<\epsilon\le1$。若截断近似点与真实点之间的距离不超过 $\epsilon$，则两点均位于半径 $B_0+1$ 的固定闭圆盘内，故可利用 $f$ 在此圆盘上的连续模 $\omega_f(\epsilon)$ 估计。

对离散样本，距离超过 $\epsilon$ 的点所占比例由 Markov 不等式及上节均方估计控制：

$$
\frac1N\#\{j:|\Psi(w_{n,j})-\Psi_L(w_{n,j})|>\epsilon\}
\le\frac{e_L}{\epsilon^2(1-e^{-2c})}.
$$

对于其余点，函数值之差至多 $\omega_f(\epsilon)$；对异常点，用全局上界 $2B$。故

$$
\left|\int f\,d\nu_n-\frac1N\sum_j f(\Psi_L(w_{n,j}))\right|
\le\omega_f(\epsilon)+\frac{2B e_L}{\epsilon^2(1-e^{-2c})}.
$$

该估计无须对全部截断映射 $\Psi_L$（随 $L$ 改变）的像预先建立统一模界。对近似误差较小的点可在固定紧圆盘上使用连续模，而误差较大的点则由全局界 $2B$ 控制。同理，对连续角度测度应用第二个均方估计得

$$
\left|\int f(\ell(\theta))dm-\int f(\Psi_L(e^{i\theta}))dm\right|
\le\omega_f(\epsilon)+2B e_L/\epsilon^2.
$$

## 107.4 Laurent 截断的网格平均与前像测度弱极限

先固定 $L$。因 $\Psi_L$ 为有限 Laurent 多项式，其在紧环带 $1\le|w|\le2$ 上连续且一致连续。当 $R_N\downarrow1$ 时，差 $\Psi_L(R_Ne^{i\theta})-\Psi_L(e^{i\theta})$ 对角度 $\theta$ 一致趋零。对固定 $L$，相应像均位于某个紧集内，故 $f$ 的一致连续性保证复合函数之差同样一致趋零。函数 $f(\Psi_L(e^{i\theta}))$ 为连续周期函数，旋转的均匀网格 Riemann 平均仍趋于均匀角度积分；可逐段比较长度为 $2\pi/N$ 的小弧上采样值与弧平均。因而

$$
\frac1N\sum_j f(\Psi_L(R_Ne^{it_j}))
\longrightarrow \int f(\Psi_L(e^{i\theta}))dm.
$$

联合上一节的两个误差估计，并注意 $\mu=\ell_*m$，得到

$$
\limsup_{n\to\infty}\left|\int f\,d\nu_n-\int f\,d\mu\right|
\le 2\omega_f(\epsilon)
+\frac{2B e_L}{\epsilon^2}\left(1+\frac1{1-e^{-2c}}\right).
$$

先固定 $\epsilon$，令 $L\to\infty$（因 $e_L\to0$），再令 $\epsilon\downarrow0$（利用固定紧圆盘上的一致连续性），右端趋于零。因此

$$
\boxed{\nu_n\Rightarrow\mu\quad\text{对任意固定 }z_0\in A_\infty.}
$$

这即连通填充 Julia 集的逃逸点前像等分布结论，其适用范围不包含 $z_0\in K$，且不要求 Julia 边界为 Jordan 曲线。若 $z_0$ 取值于外域的任一固定紧子集，则由相同论证得到对这些目标点的一致收敛：相应 $c=\log|\Phi(z_0)|$ 取值于固定的正紧区间内，离散尾估计与有限截断的径向收敛均可统一控制，而旋转网格的 Riemann 误差对初相位一致。确切地说，若 $L_0\subset A_\infty$ 为任一非空紧集，记目标点为 $z_0$ 时的前像测度为 $\nu_{n,z_0}$，则对任意有界连续函数 $f$ 都有 $\sup_{z_0\in L_0}|\int f\,d\nu_{n,z_0}-\int f\,d\mu|\to0$。

## 107.5 单项式与 Chebyshev 模型的显式前像极限

当 $p(z)=z^d$ 时，$K$ 为闭单位圆盘，$\Psi(w)=w$。故前像测度恰为半径 $|z_0|^{1/d^n}\downarrow1$ 的均匀角网格上的等权测度，由连续函数的 Riemann 平均，其弱极限为单位圆的均匀角度概率。这与第103章的周期点等权测度极限一致。

当 $p(z)=z^2-2$ 时，$K=[-2,2]$，且 $\Psi(w)=w+w^{-1}$。映射 $\Psi$ 为外单位圆盘到 $\mathbb C\setminus[-2,2]$ 的共形映射：方程 $w^2-zw+1=0$ 的两根互为倒数，对 $z\notin[-2,2]$ 不可能有单位圆上的根，故恰有一个外单位圆盘中的根；导数 $1-w^{-2}$ 在外圆盘内无零点。由于无穷远处首项为 $w$，该函数即归一化外域逆映射。此时 $H(\zeta)=\zeta$ 为一次多项式，在 $L=1$ 后的尾项恒为零。故前像测度的弱极限直接为 $2\cos\theta$ 的均匀角度推前测度，即第102章的弧正弦测度。一般模型的外域逆映射未必能处处连续延拓至单位圆，故需要上述 Hardy 采样估计。

## 107.6 习题

<div data-mb-exercise="ch107-ex01">

证明固定逃逸点的第 $n$ 次全部前像恰为本章的均匀外圆网格，并验证根数及每个根的重数。

</div>

<div data-mb-exercise="ch107-ex02">

利用第106章 Hardy 采样界证明逆 Böttcher 映射的有限 Laurent 截断在前像点上的均方误差界，并证明相应边界均方误差等式。

</div>

<div data-mb-exercise="ch107-ex03">

从均方误差界推导任意有界连续测试函数的离散平均误差上界和边界平均误差上界。解释为何无需预先控制所有截断近似的统一上界。

</div>

<div data-mb-exercise="ch107-ex04">

证明固定 Laurent 截断的均匀网格平均收敛，再结合上一题证明真实前像测度弱收敛。说明对外域紧子集中的目标点为何也能一致处理。

</div>

<div data-mb-exercise="ch107-ex05">

核对 $p(z)=z^2-2$ 的标准外逆映射 $\Psi(w)=w+w^{-1}$ 及前像网格，直接求出极限测度，并与前章的弧正弦测度比较。

</div>

[本章习题解答](SOLUTIONS.md#第一百零七章)
