# 习题解答

## 逆极限与求逆

<div data-mb-solution="projective-limits-identification-answer" data-mb-for="projective-limits-identification">

**1.1** 任意序列 $x=(x_j)_{j\ge1}$ 送到窗列 $((x_1,\ldots,x_n))_{n\ge1}$。反向若 $a=(a_n)$ 相容，令 $x_j$ 为 $a_j$ 的第 $j$ 个坐标。对 $n\ge j$，连续忘掉 $n-j$ 个末坐标说明 $a_n$ 的第 $j$ 项也是 $x_j$；因此恢复出的序列截断后正好等于原窗列。两个方向的运算均逐坐标进行，故为互逆保幺同态。$p_m(a)$ 与前 $m$ 个 $|x_j|$ 的最大值相等，所以两向都连续。

</div>

<div data-mb-solution="projective-limits-no-surjectivity-answer" data-mb-for="projective-limits-no-surjectivity">

**1.2** $r_n$ 的像是对角线，故不含 $(1,0)$，不是满射。相容列每项都是后项的像，因而可写为 $a_n=(u_n,u_n)$，而 $r_n(a_{n+1})=a_n$ 变成 $u_{n+1}=u_n$。逆极限因而与 $\mathbb C$ 等同，保幺同态 $u\mapsto((u,u))_{n\ge1}$ 在每个最大范数窗口下都有 $p_m=|u|$，给出通常拓扑。它的可逆元恰为 $u\ne0$，对应逆窗列为 $((u^{-1},u^{-1}))_{n\ge1}$。

</div>

<div data-mb-solution="projective-limits-matrix-shear-answer" data-mb-for="projective-limits-matrix-shear">

**1.3** 第 $n$ 项的逆为 $\begin{pmatrix}1&-n\\0&1\end{pmatrix}$，两个乘法次序都给出单位阵。两列都在逐窗口代数中，且彼此为逆，因为每个窗口只含有限多项。对 Euclidean 算子范数，用单位向量 $(0,1)$ 检验，原矩阵和逆矩阵的像分别为 $(n,1)$ 和 $(-n,1)$，均长 $\sqrt{n^2+1}$。因此两个算子范数序列都无统一上界。

</div>

<div data-mb-solution="projective-limits-pointwise-neumann-answer" data-mb-for="projective-limits-pointwise-neumann">

**1.4** 对每个 $n$，$0\le u_n<1$，所以坐标和等于 $(1-u_n)^{-1}=n$。若只看前 $m$ 项，对部分和 $\sum_{j=0}^N u^j$ 的尾部误差有
$$
\max_{n\le m} n u_n^{N+1}\le m(1-1/m)^{N+1}\longrightarrow0.
$$
这证明逐窗口收敛。若在 $\ell^\infty$ 范数下收敛，级数的项 $u^j$ 必在该范数下趋于零。但任一 $j\ge1$ 都有 $\sup_n u_n^j=1$，因 $u_n\to1$，所以不会收敛。逐窗口极限 $(n)_n$ 本来也不在 $\ell^\infty$ 中。

</div>

<div data-mb-solution="projective-limits-commutation-answer" data-mb-for="projective-limits-commutation">

**1.5** 若 $d_0^{-1}$ 存在，将 $d_0 d_0^{-1}=d_0^{-1}d_0=1_D$ 送入保幺同态 $g$，说明 $g(d_0^{-1})$ 是 $g(d_0)$ 的双侧逆。反例取 $D=\mathbb C^2$、$A_n=\mathbb C$、每个限制同态是恒等，且 $g_n(u,v)=u$。这些 $g_n$ 都满射且相容。$d_0=(1,0)$ 在 $D$ 中没有逆，但它的像是 $A$ 的单位元。

</div>

## 谱与形式幂级数

<div data-mb-solution="projective-spectra-formal-inverse-answer" data-mb-for="projective-spectra-formal-inverse">

**2.1** 常数项为 $b_0=1$，再由 $b_1=-2b_0$、$b_k=-2b_{k-1}+b_{k-2}$（$k\ge2$），得前五个系数 $1,-2,5,-12,29$。乘回去时 $z$ 至 $z^4$ 的系数分别为 $-2+2$、$5-4-1$、$-12+10+2$、$29-24-5$，均为零，常数项为一。因此在 $B_5$ 中确为逆。

</div>

<div data-mb-solution="projective-spectra-ideal-lattice-answer" data-mb-for="projective-spectra-ideal-lattice">

**2.2** $z^3+z^4=z^3(1+z)$，括号内为单位；$2z^2-z^5=z^2(2-z^3)$，括号内也为单位。故 $I=(z^3)\subset(z^2)=J$，从而 $I+J=(z^2)$、$I\cap J=(z^3)$。模 $(z^2)$ 后，每个类都有唯一的 $a+bz$ 代表，且
$$
(a+bz)(c+dz)=ac+(ad+bc)z\pmod {z^2}.
$$
这里 $z$ 的类非零但平方为零，给出一个二维代数而非两个独立标量坐标。

</div>

<div data-mb-solution="projective-spectra-two-limit-points-answer" data-mb-for="projective-spectra-two-limit-points">

**2.3** 逐窗口谱为 $\{(-1)^n+1/n:n\ge1\}$，各坐标没有相等于 $1$ 或 $-1$。偶数子列趋于 $1$，奇数子列趋于 $-1$。任何由无限不同指标逼近的极限都可以进一步选择同奇偶性子列，所以这两点之外没有新的极限点。$\ell^\infty$ 谱是逐窗口谱与 $\{1,-1\}$ 的并。$\lambda=1$ 时 $\lambda-a_n=-1/n$ 沿偶数成立，倒数为 $-n$；$\lambda=-1$ 时同样沿奇数成立。两情形都没有有界倒数。

</div>

<div data-mb-solution="projective-spectra-nilpotent-wall-answer" data-mb-for="projective-spectra-nilpotent-wall">

**2.4** 把 $B$ 看成常系的逆极限（每个 $A_n=B$，限制为恒等），由定理 2.3，存在性等价于 $u$ 在 $B$ 中幂零。反例取 $B=\mathcal L(\ell^2)$，令 $S e_n=e_{n+1}/n$。这些像在不同坐标上正交，故 $S$ 从有限支撑序列延拓为有界算子。$S^k$ 将 $e_n$ 乘以 $1/[n(n+1)\cdots(n+k-1)]$ 后移到 $e_{n+k}$。同样由正交性及 $n=1$ 处取得最大系数，$\|S^k\|=1/k!$ 对 $k\ge1$。于是对每个 $\lambda\ne0$，级数
$$
\sum_{k\ge0}\lambda^{-k-1}S^k
$$
在算子范数下绝对收敛，乘以 $\lambda I-S$ 得单位算子：有限级数的乘积为 $I-\lambda^{-N-1} S^{N+1}$，余项趋于零；反向乘法同样成立，因为每项都是 $S$ 的幂。$S$ 的像没有首坐标，故它不满射且 $0$ 属于谱。$S^k e_1=e_{k+1}/k!\ne0$，故不幂零。由此给出谱为 $\{0\}$ 但不支持连续形式代入的例子。

</div>

<div data-mb-solution="projective-spectra-substitution-orders-answer" data-mb-for="projective-spectra-substitution-orders">

**2.5** 代入 $z^2$ 和 $z+z^2$ 都满足各有限窗内幂零，故可以使用连续代入。先得 $f(z^2)$，再代入 $z+z^2$，结果为 $f((z+z^2)^2)$。因为 $(z+z^2)^2=z^2+2z^3+z^4$，其平方模 $z^5$ 为 $z^4$，三次及以上模 $z^5$ 为零，所求截断是
$$
a_0+a_1z^2+2a_1z^3+(a_1+a_2)z^4.
$$
反次序得到 $f(z^2+z^4)$，相应截断为 $a_0+a_1z^2+(a_1+a_2)z^4$。因此一般不同，取 $f=z$ 就能在 $z^3$ 项看出差异；两种截断当且仅当 $a_1=0$ 时相等。

</div>
