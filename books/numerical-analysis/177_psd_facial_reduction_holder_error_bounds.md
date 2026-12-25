# 第一百七十七章 面约化次数怎样影响可行误差界

若仿射切片中存在严格正定点，小等式残差可以用一次线性修正加混合修复，移动量具有与残差成正比的可证上界。但没有严格可行点时，即使候选矩阵本身始终半正定，残差小也未必意味着离原可行集线性地近。第175章的近面估计中已经出现平方根；多个依次出现的暴露面可能反复引入平方根。本章把这一现象变成一个显式的误差认证，并构造恰好不能改善指数的矩阵序列。

## 177.1 累积面约化所需的距离

设 $C=\{X\succeq0:\mathcal BX=c\}$ 非空，并且已经按照[第176章](176_psd_finite_facial_reduction_certificate.md)得到长度为 $s\ge0$ 的一条精确面约化链。记 $Q_0=I_n$，$Q_{k+1}=Q_kR_k$（$0\le k<s$），其中 $R_k$ 是非零半正定暴露矩阵

$$
W_k=\mathcal B_k^*y_k,\qquad
\mathcal B_k Z=\mathcal B(Q_kZQ_k^T),\qquad
\langle y_k,c\rangle=0
$$

的核标准正交基，且 $\mu_k>0$ 是 $W_k$ 的最小正特征值的一个已知正下界。设最终维数 $r_s$ 为0，或者最终压缩等式具有严格正定参考点。前者表示唯一可行点是0。

对任意候选 $X\succeq0$，假定 $\operatorname{tr}X\le T$（$T>0$ 固定）。令

$$
P_k=Q_kQ_k^T,\quad X_k=Q_k^TXQ_k,\quad
H_k=Q_kX_kQ_k^T=P_kXP_k,\quad d_k=\|X-H_k\|_F.
$$

零维时 $H_k=0$。这些矩阵均半正定且 $\operatorname{tr}X_k\le T$：在标准正交基补全后，所取主块的迹不大于全体非负对角元之和。亦有 $X_{k+1}=R_k^TX_kR_k$，故一次近面距离认证给出

$$
\begin{aligned}
\|H_{k+1}-H_k\|_F
&=\|X_k-R_kR_k^TX_kR_kR_k^T\|_F\\
&\le \sqrt{2T\|y_k\|\,\|\mathcal BH_k-c\|/\mu_k}.
\end{aligned}
$$

这里使用的是 $\operatorname{tr}(W_kX_k)=\langle y_k,\mathcal BH_k-c\rangle$ 和[第175章](175_psd_vi_exposed_face_compression.md)的近面界，而非假定 $H_k$ 已经满足等式。因此设 $\delta=\|\mathcal BX-c\|$、$B_0=\|\mathcal B\|$，则

$$
d_{k+1}\le d_k+\sqrt{\frac{2T\|y_k\|}{\mu_k}(\delta+B_0 d_k)}.
$$

右边所有常数都可由精确的证书和候选迹上界给出。若实际逐步重算残差，直接使用前一条更紧的界即可。

## 177.2 一次平方根对应一个误差指数的折减

定义非负常数序列

$$
D_0=0,\qquad D_{k+1}=D_k+\sqrt{2T\|y_k\|(1+B_0D_k)/\mu_k}.
$$

**命题（有限暴露链的统一近面估计）。** 在上述假设下，当 $0\le\delta\le1$ 时，每个 $0\le k\le s$ 都满足 $d_k\le D_k\delta^{2^{-k}}$。

**证明。** $d_0=0$。若已知第 $k$ 步的界，对 $0<\delta\le1$ 有 $\delta\le\delta^{2^{-k}}$，故

$$
\delta+B_0d_k\le(1+B_0D_k)\delta^{2^{-k}} .
$$

平方根后的指数为 $2^{-(k+1)}$，同时 $\delta^{2^{-k}}\le\delta^{2^{-(k+1)}}$，所以代入递推正好得到 $D_{k+1}$。若 $\delta=0$，候选已经可行，全部 $H_k=X$（或由同一递推直接得 $d_k=0$）。证毕。

这个指数是对给定证书链的保证，而不是仅从矩阵维数得出的必然损失。较短或更强的可证暴露链会有更好的指数，也可能因为候选实际的块耦合较小而得到更好的逐次认证。

## 177.3 从终点支撑空间修回精确可行集

若 $r_s=0$，$c=0$，$\operatorname{dist}(X,C)=\|X\|_F=d_s$，已得到全部结论。若 $r_s>0$，设已有压缩参考点 $\overline Z\succeq\gamma I$、$\mathcal B_s\overline Z=c$（$\gamma>0$），将压缩等式换成满射坐标 $\widetilde{\mathcal B}$ 与 $\widetilde c$，见第175章。在至少有一条独立等式时，取其伴随范数正下界 $\sigma>0$。由于 $H_s$ 与 $X_s$ 的残差在等式像空间内，换坐标不增加范数，故

$$
\|\widetilde{\mathcal B}X_s-\widetilde c\|
\le\delta+B_0d_s.
$$

第174章的最小范数等式修正 $U$ 满足 $\|U\|_F\le(\delta+B_0d_s)/\sigma$。由于原 $X_s\succeq0$，可以取负谱下界 $\delta_U=\|U\|_F$ 并向 $\overline Z$ 混合，参数 $\alpha=\delta_U/(\gamma+\delta_U)\le\|U\|_F/\gamma$。同时 $\|X_s\|_F\le\operatorname{tr}X_s\le T$。因此得到一个明确的精确可行候选（不必严格正定）

$$
Z^\sharp=(1-\alpha)(X_s+U)+\alpha\overline Z,\qquad
\|Z^\sharp-X_s\|_F\le\|U\|_F\bigl(1+(\|\overline Z\|_F+T)/\gamma\bigr).
$$

恢复 $X^\sharp=Q_sZ^\sharp Q_s^T$ 后，三角不等式及等距性给

$$
\operatorname{dist}(X,C)\le\|X-X^\sharp\|_F
\le d_s+K(\delta+B_0d_s),
\qquad K=\frac{1+(\|\overline Z\|_F+T)/\gamma}{\sigma}.
$$

若没有独立等式，$U=0,\alpha=0$，可取 $K=0$。故最终统一估计为

$$
\operatorname{dist}(X,C)\le\bigl[D_s+K(1+B_0D_s)\bigr]\delta^{2^{-s}},
\quad 0\le\delta\le1.
$$

这里距离是对具体可行集的实际 Frobenius 距离；界不仅存在，证明中还构造了可行近点。迹限制是统一常数成立的条件之一，并非只靠残差就能得到固定常数。

## 177.4 指数反复减半有时无法避免

任给整数 $s\ge1$，取 $n=s+1$，等式为

$$
X_{11}=0,\quad X_{ii}-X_{i-1,n}=0\ (2\le i\le s),
\qquad\operatorname{tr}X=1.
$$

第一次暴露删去第1行列；于是下一条等式变成对应的零对角限制。依次反复暴露，可以删去前 $s$ 行列，最终只剩 $X_*=e_ne_n^T$。确实这是唯一可行点，且链长 $s$。

对 $0<t\le1$，定义 $v_n=1$、$v_i=t^{2^{s-i}}$（$1\le i\le s$）、$N=v^Tv$，候选为 $X(t)=vv^T/N$。它半正定且迹为1。因为 $v_i^2=v_{i-1}v_n$（$2\le i\le s$），除了第一条等式外全部精确成立。所以

$$
\delta(t)=t^{2^s}/N,\qquad
\|X(t)-X_*\|_F\ge\sqrt2\,t/N
$$

（仅数第 $(s,n)$ 与 $(n,s)$ 两个非对角元的平方）。当 $t\downarrow0$，$N\to1$。因此若想对这个固定问题、固定迹为1的候选建立指数 $a>2^{-s}$ 的统一界 $\operatorname{dist}(X(t),C)\le M\delta(t)^a$，两边相除后右侧常数至少需要

$$
M\ge\sqrt2\,t^{1-2^s a} N^{a-1}\longrightarrow+\infty,
$$

矛盾。指数 $2^{-s}$ 在这个族中不是估计技巧导致的多余损失，而是确实存在的可行性条件性障碍。其中 $s=1$ 是单次暴露平方根反例，$s=2$ 给出四次根反例。它们的残差非常小的同时仍可能携带明显的支撑空间外耦合。

## 习题

<div data-mb-exercise="ch177-ex01">

在第177.1–177.2节中证明若将某一对 $(W_k,y_k)$ 同时乘正数，使用最佳正特征值下界时 $D_{k+1}$ 的递推常数不改变。说明采用其它范数缩放时为何仍需核对伴随与证书。

</div>

<div data-mb-exercise="ch177-ex02">

当只有一次暴露且最终没有独立等式时，写出第177.3节的最终距离证书。具体在 $n=2$、等式 $X_{11}=0$、$\operatorname{tr}X\le T$ 的候选条件下计算（这里迹上界是对候选的限制，不是等式）。再用第175章第四题的秩一候选证明指数不能改善。

</div>

<div data-mb-exercise="ch177-ex03">

在第177.4节取 $s=2$，明确写出矩阵 $X(t)$、残差和它到 $X_*$ 的精确 Frobenius 距离。证明距离除以 $\delta(t)^{1/4}$ 后趋于 $\sqrt2$。

</div>

<div data-mb-exercise="ch177-ex04">

对第177.4节一般的 $s$，证明在原仿射等式中任一非零零值暴露证书都只能删去第1坐标；在后续压缩问题中也同样每次只能删去下一个坐标。这里不允许用已知可行点直接猜测最终支撑空间代替逐步证书。

</div>

<div data-mb-exercise="ch177-ex05">

若对称候选 $G$ 不一定半正定，但已知其负谱部分的 Frobenius 范数至多 $\epsilon$，且 $X=P_+(G)$ 的迹至多 $T$，证明可用 $\delta'=\|\mathcal BG-c\|+\|\mathcal B\|\epsilon$ 作为本章残差上界（假定 $\delta'\le1$），并给出 $G$ 到原可行集的上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十七章)
