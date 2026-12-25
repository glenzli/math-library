# 第一百六十七章 矩阵谱平滑中的曲率和续算步幅

上一章的平滑导数没有在零特征值处失去可逆性的好估计，可是 Newton 方法不仅受导数大小影响，还受导数变化影响。矩阵不交换时，曲率是否还会按标量的 $1/\mu$ 增长？如果能给出不随矩阵大小和谱间距恶化的统一界，就可以事先计算缩小平滑参数的步幅，而不是每次试到迭代失败才缩回去。

## 167.1 二次求导仍只要求解 Sylvester 方程

沿用 $\mathbb S^n$、Frobenius 内积，记 $\|\cdot\|_F$ 为矩阵范数、$\|\cdot\|_{\mathrm{op}}$ 为作用在 $\mathbb S^n$ 上的线性算子诱导范数。给定 $\mu>0$，定义 $R(Z)=(Z^2+4\mu^2 I)^{1/2}$、$P_\mu(Z)=(Z+R(Z))/2$。由[第166章](166_psd_spectral_smoothing_central_path_bias.md)，$R$ 的导数 $Y_H=DR(Z)[H]$ 是

$$
R Y_H+Y_H R=ZH+HZ .
$$

在 $Z$ 的特征基中，系数 $(\lambda_i+\lambda_j)/(r_i+r_j)$ 的绝对值小于1（$r_i=\sqrt{\lambda_i^2+4\mu^2}$），所以 $\|Y_H\|_F\le\|H\|_F$。此外 $R\succeq2\mu I$，故 Sylvester 逆的范数至多 $1/(4\mu)$。

想再求一次导数，先注意 $Y_H$ 的公式为连续可微矩阵函数的组合：$R$ 已可微，而逆算子的可微性来自 $\mathcal T_{R'}^{-1}-\mathcal T_R^{-1}=-\mathcal T_R^{-1}(\mathcal T_{R'}-\mathcal T_R)\mathcal T_{R'}^{-1}$；将 $\mathcal T_{R'}-\mathcal T_R$ 展开成线性增量和小余项，且两逆都连续有界，即给逆的一阶导数。因此可对 Sylvester 方程沿第二个对称方向 $K$ 求导，记 $W=D^2R(Z)[H,K]$，得到

$$
RW+WR=KH+HK-Y_KY_H-Y_HY_K .
$$

这不是标量二阶求导后用一个系数乘 $HK$；两个乘积次序都出现，且由交换次序的配对保持实对称。

**定理（与谱间距无关的曲率上界）。** 对 $\mu>0$ 和所有 $Z,H,K\in\mathbb S^n$，

$$
\|D^2P_\mu(Z)[H,K]\|_F\le \frac{1}{2\mu}\|H\|_F\|K\|_F.
$$

因此 $\|DP_\mu(Z)-DP_\mu(Z')\|_{\mathrm{op}}\le\|Z-Z'\|_F/(2\mu)$。

**证明。** 上述右端四个乘积分别由 $\|UV\|_F\le\|U\|_F\|V\|_F$ 和 $\|Y_H\|_F\le\|H\|_F$ 控制，故其范数至多 $4\|H\|_F\|K\|_F$。乘 Sylvester 统一逆界得到 $\|W\|_F\le\|H\|_F\|K\|_F/\mu$。因为 $D^2P_\mu=W/2$，即得第一式。沿线段积分二阶导数并对单位方向取上确界，得第二式。证毕。

在 $Z=0$，$R=2\mu I$ 且 $Y_H=0$，实际有 $D^2P_\mu(0)[H,K]=(HK+KH)/(8\mu)$。取 $H=K$ 为 Frobenius 范数1的秩一正交投影，得到 $1/(4\mu)$ 的曲率；所以虽然上面的常数不必最优，$1/\mu$ 阶本身不能省掉。

## 167.2 根的移动与 Newton 曲率分别收费

设 $F(X)=AX+b$ 为 $\mathbb S^n$ 上仿射场，其中 $A$ 是该空间上的实线性算子，满足 $\langle X,AX\rangle\ge m\|X\|_F^2$、$\|A\|_{\mathrm{op}}\le L$、$0<m\le L$。固定 $\beta\in\mathbb S^n,a>0$，令

$$
g_\mu(Z)=Z+(aA-I)P_\mu(Z)+a(b-\beta),\qquad
G_\mu(Z)=I-DP_\mu(Z)+aA\,DP_\mu(Z).
$$

令 $Z_\mu$ 为其唯一根（$\mu=0$ 时取硬投影，由第147章和第166章确知良定）。记 $\kappa=\|aA-I\|_{\mathrm{op}}$、$K=K_a=1+q_a/(am)$，$q_a=\sqrt{1-2am+a^2L^2}$。第148章的统一逆界适用于此处：只要选 $\mathbb S^n$ 的一组正交基，它就是该章的有限维矩阵问题，而 $DP_\mu$ 已知为自伴且在 $[0,I]$。因此 $\|G_\mu^{-1}\|_{\mathrm{op}}\le K$。

对固定 $Z$，$P_\mu(Z),P_\nu(Z)$ 可在同一特征基计算；标量正部的平滑参数 Lipschitz 常数为1（$\partial_\mu p_\mu(s)=2\mu/\sqrt{s^2+4\mu^2}\le1$，用连续性包括零尺度）。所以根的漂移有界：

$$
\|g_\mu(Z)-g_\nu(Z)\|_F\le\kappa\sqrt n|\mu-\nu|,\qquad
\|Z_\mu-Z_\nu\|_F\le M|\mu-\nu|,\quad M=K\kappa\sqrt n.
$$

后一式用新方程的统一逆误差界在旧根处估计。与第一节的曲率估计结合，沿线段积分 $g_\mu$ 的 Jacobian 后，得到精确 Newton 候选 $Z^+=Z-G_\mu(Z)^{-1}g_\mu(Z)$ 满足

$$
\|Z^+-Z_\mu\|_F\le \frac c\mu \|Z-Z_\mu\|_F^2,\qquad c=\frac{K\kappa}{4}.
$$

证明是 $\|G_\mu(Z)-G_\mu(Z')\|_{\mathrm{op}}\le\kappa\|Z-Z'\|_F/(2\mu)$，对向根线段的误差积分产生因子 $1/2$，再乘 $K$。这里有两个独立量：移动参数影响 $M$，固定参数的局部曲率影响 $c/\mu$；后者的界不含矩阵阶数。

## 167.3 一次校正保持的相对尺度误差

若 $\kappa=0$，则 $g_\mu(Z)=Z+a(b-\beta)$ 对所有尺度完全相同，直接求根并投影即可。以下设 $\kappa>0$，取

$$
\eta=\frac1{8c},\qquad
0<\sigma<1,\qquad 1-\sigma\le\frac{\eta}{M+2\eta}.
$$

初始 $\mu_0>0$ 与近似 $W^0$ 通过 $K\|g_{\mu_0}(W^0)\|_F\le\eta\mu_0$ 的认证。对 $\mu_{k+1}=\sigma\mu_k$，从 $W^k$ 做一个新尺度 Newton 校正。若当前 $\|W^k-Z_{\mu_k}\|_F\le\eta\mu_k$，则到新根的预报距离至多 $[\eta+M(1-\sigma)]\mu_k\le2\eta\mu_{k+1}$。由前节精确校正误差估计，下一误差至多 $4c\eta^2\mu_{k+1}=\eta\mu_{k+1}/2$。

若线性系统只解到残差范数不超过 $\eta\mu_{k+1}/(2K)$，该步与精确步之差至多 $\eta\mu_{k+1}/2$，仍保持 $\|W^{k+1}-Z_{\mu_{k+1}}\|_F\le\eta\mu_{k+1}$。归纳即给全部尺度的同一不变量。最终返回硬投影 $P_0(W^k)$ 时，

$$
\|P_0(W^k)-P_0(Z_0)\|_F\le(\eta+M)\mu_k .
$$

上述推导采用第154章同一归纳结构，但需要新的非交换曲率证明；尤其这里漂移系数中出现的是 $\sqrt n$，不是矩阵空间维数 $n(n+1)/2$ 的平方根。它控制的是 $n$ 个谱值的误差。

## 习题

<div data-mb-exercise="ch167-ex01">

求 $D^2P_\mu(0)[H,K]$，对 $2\times2$ 的 $H=\operatorname{diag}(1,-1)$ 与 $K=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 核对混合二阶项是否为零。再取 $H=K$ 为秩一正交投影，求范数。

</div>

<div data-mb-exercise="ch167-ex02">

令 $n=4$、$F(X)=2X$、$\beta=0,a=1$。算出 $K,\kappa,M,c,\eta$，写出允许的续算比例条件。求精确 $Z_\mu$ 并同理论漂移系数对照。

</div>

<div data-mb-exercise="ch167-ex03">

证明 $\sqrt n$ 是关于平滑参数的全局 Frobenius Lipschitz 最佳常数，即不能在所有 $Z,\mu,\nu$ 上改小。为何这与空间中对称矩阵独立元素数量无关？

</div>

<div data-mb-exercise="ch167-ex04">

在第167.3节的不变量下，给出一个固定相对线性残差系数（即线性系统残差范数除以当前新尺度方程残差范数的上界），足以保持下一步不变量。使用第166章的映射范数上界，说明为何该系数不必随 $\mu$ 变化。

</div>

<div data-mb-exercise="ch167-ex05">

取 $F(X)=X+B,a=1$、任意对称 $B,\beta$。分别求所有 $Z_\mu$、硬投影返回值及真正平滑可行值，并说明为什么在这个情形没有必要续算很多平滑阶段。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十七章)
