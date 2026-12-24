# 第一百零七章　连通 Julia 集的外域前像等分布

第105章通过连续外等势线的均匀角度测度构造了连通填充 Julia 集的不变概率 $\mu$。如果选择一个固定逃逸点，向后迭代全部前像，是否也会由这些有限点的等权平均产生同样测度？本章证明对于任意固定逃逸点答案是肯定的。难点并不是前像点数（它们在全局 Böttcher 坐标下恰为均匀根网格），而是从临近圆周的离散网格传到没有连续边界延拓假设的 Julia 集。本章利用上一章的 Hardy 一致采样界解决它。

## 107.1 前像网格的精确形式

保持第104、105章条件：$p$ 为首一次数 $d\ge2$ 的多项式，填充 Julia 集 $K$ 连通，$\Phi:A_\infty\cup\{\infty\}\to\{|w|>1\}\cup\{\infty\}$ 为全局 Böttcher 共形映射，$\Psi=\Phi^{-1}$。任取 $z_0\in A_\infty\subset\mathbb C$，令

$$
w_0=\Phi(z_0)=e^{c+i\vartheta},\qquad c>0.
$$

由逃逸域完全不变性，$p^{\circ n}(z)=z_0$ 的所有根都必须在逃逸域中。又由共轭关系 $\Phi(p^{\circ n}(z))=\Phi(z)^{d^n}$，这些根与方程 $w^{d^n}=w_0$ 在外单位圆盘的解一一对应。设 $N=d^n$，则准确的前像点组为

$$
z_{n,j}=\Psi(R_N e^{it_j}),\qquad
R_N=e^{c/N},\quad t_j=\frac{\vartheta+2\pi j}{N},\quad 0\le j<N.
$$

这些点互异且都是单根。因为外域上 $\Phi$ 与 $\Psi$ 共形，幂映射在非零点的导数不为零，对共轭关系微分便知 $p^{\circ n}$ 在各前像点的导数不为零。因此有意义的等权前像测度为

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

这两条估计同时控制离散前像点和连续外角边界值接近同一个有限 Laurent 表示的程度。尤其第一式并没有把每个前像角的真实边界落点当作存在；它直接在外域评价有限点列，因而绕过了例外方向的不确定性。

## 107.3 从均方尾控制到连续测试函数

固定有界连续 $f:\mathbb C\to\mathbb R$，记 $B=\|f\|_\infty$。对足够大的 $n$，$1<R_N\le2$，所以真实前像点 $z_{n,j}$ 都在某个固定闭圆盘中（第105章已经证明外环带 $1<|w|\le2$ 的逆映像有统一模界）。此外径向落点 $\ell$ 也在同一闭圆盘内。记该圆盘半径为 $B_0$，取 $0<\epsilon\le1$。若近似点与真实点的距离不超过 $\epsilon$，则两点都在半径 $B_0+1$ 的固定闭圆盘内，可以使用 $f$ 在此圆盘上的连续模 $\omega_f(\epsilon)$。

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

这一步不需要对所有 $\Psi_L$（随 $L$ 变化）的取值给出全局统一模界；只要近似点足够靠近真实点就可使用固定紧圆盘，异常近似则由 $2B$ 控制。类比地，对连续角度概率，第二个均方估计给

$$
\left|\int f(\ell(\theta))dm-\int f(\Psi_L(e^{i\theta}))dm\right|
\le\omega_f(\epsilon)+2B e_L/\epsilon^2.
$$

## 107.4 固定截断的均匀网格极限

先固定 $L$。因为 $\Psi_L$ 是有限 Laurent 多项式，在 $1\le|w|\le2$ 上连续且一致连续；因此当 $R_N\downarrow1$ 时，$\Psi_L(R_Ne^{i\theta})-\Psi_L(e^{i\theta})$ 对 $\theta$ 一致趋零。对固定 $L$，其像包含在某个紧集内，故 $f$ 的连续性保证函数复合的差同样一致趋零。函数 $f(\Psi_L(e^{i\theta}))$ 是连续周期函数，旋转后的均匀网格仍给出 Riemann 平均趋于角度均匀积分（比较每个长度 $2\pi/N$ 的小弧上的采样值与弧平均即可）。于是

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

先固定 $\epsilon$ 并令 $L\to\infty$（因 $e_L\to0$），再令 $\epsilon\downarrow0$（由固定紧圆盘上的一致连续性），右端趋于零。于是

$$
\boxed{\nu_n\Rightarrow\mu\quad\text{对任意固定 }z_0\in A_\infty.}
$$

这是连通填充 Julia 集的逃逸点前像等分布结论。它不包含 $z_0\in K$ 的情况，也未假定 Julia 边界为 Jordan 曲线。对于 $z_0$ 在外域的任意固定紧子集中的情形，同样的证明给对这些目标点一致的结论：其 $c=\log|\Phi(z_0)|$ 落在固定正紧区间，离散尾常数与有限截断的径向收敛均可统一，而旋转网格 Riemann 误差对初相位一致。

## 107.5 两个显式模型的校验

若 $p(z)=z^d$，$K$ 为闭单位圆盘，$\Psi(w)=w$，所以前像测度就是半径 $|z_0|^{1/d^n}\downarrow1$ 的均匀角网格点平均。其弱极限显然是单位圆均匀角概率，与第103章算出的周期点测度极限一致。

若 $p(z)=z^2-2$，$K=[-2,2]$ 且 $\Psi(w)=w+w^{-1}$。确实 $\Psi$ 为外单位圆盘到 $\mathbb C\setminus[-2,2]$ 的共形映射：方程 $w^2-zw+1=0$ 的两个根互为倒数，对 $z\notin[-2,2]$ 不会在单位圆上，因此恰有一个根在外单位圆盘；导数 $1-w^{-2}$ 在外圆盘不为零。其在无穷远的首项为 $w$，故等于标准外逆映射。此时 $H(\zeta)=\zeta$ 为一次多项式，尾部在 $L=1$ 后精确为零，前像平均极限直接化为 $2\cos\theta$ 的推前测度，即第102章的弧正弦测度。一般模型的逆映射未必在单位圆上处处连续，故上一章的 Hardy 采样估计不能简单省略。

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
