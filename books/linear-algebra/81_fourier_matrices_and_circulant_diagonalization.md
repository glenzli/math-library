# 第八十一章　离散 Fourier 变换与循环矩阵的幺正对角化

离散 Fourier 变换给出循环移位算子的单位正交特征基。所有循环矩阵均为该移位算子的多项式，因而可由同一 Fourier 矩阵幺正对角化。本章利用单位根的正交恒等式建立 Fourier 变换和 Parseval 恒等式，并推导循环矩阵的代数性质、可逆性及谱对称性。

## 81.1 单位根正交性与离散 Fourier 变换

固定整数 $n\ge1$，令 $\omega=\exp(2\pi i/n)$。坐标索引取 $0,1,\ldots,n-1$，涉及下标的加减运算按模 $n$ 解释。对整数 $r$ 有
$$
\sum_{j=0}^{n-1}\omega^{rj}=
\begin{cases}
n,&n\mid r,\\
0,&n\nmid r.
\end{cases}
\tag{81.1}
$$
若 $n\mid r$ 则每项为 $1$；否则 $\omega^r\ne1$，将几何级数和乘以 $1-\omega^r$ 得 $1-\omega^{rn}=0$。当 $n=1$ 时只有第一种情形。

在 $\mathbb C^n$ 中采用内积 $\langle x,y\rangle=x^*y$，定义归一化 Fourier 矩阵
$$
F_{kj}=\frac{1}{\sqrt n}\omega^{-kj},
\qquad 0\le k,j<n.
$$
此处 $*$ 表示共轭转置，前向变换采用负号约定。记 $\hat x=Fx$。

**命题 81.1（幺正性与 Parseval 恒等式）。** $F$ 是幺正矩阵，
$$
F^*F=FF^*=I,\qquad x=F^*\hat x,\qquad
\sum_{j=0}^{n-1}|x_j|^2=\sum_{k=0}^{n-1}|\hat x_k|^2.
\tag{81.2}
$$

**证明。** 逐元素计算，
$$
(F^*F)_{j\ell}=\frac1n\sum_{k=0}^{n-1}\omega^{k(j-\ell)}=\delta_{j\ell},
$$
由 (81.1) 得左侧乘积为恒等矩阵。由于矩阵为方阵，$F^*=F^{-1}$，故另一侧乘积亦为恒等矩阵。将 $\hat x=Fx$ 代入并左乘 $F^*$ 得反变换；再计算 $\|Fx\|_2^2=x^*F^*Fx=\|x\|_2^2$，即得末一等式（有限维 Parseval 恒等式）。$\square$

## 81.2 循环移位的共同特征基

令 $S$ 表示向右循环移位：
$$
(Sx)_j=x_{j-1\bmod n}.
$$
对每个 $k\in\{0,\ldots,n-1\}$，定义列向量
$$
v^{(k)}_j=n^{-1/2}\omega^{kj}.
$$
这些向量是 $F^*$ 的各列，构成一组标准正交基。直接计算
$$
(S v^{(k)})_j=v^{(k)}_{j-1}
=\omega^{-k}v^{(k)}_j.
$$
因此
$$
FSF^*=\operatorname{diag}(\omega^{-k})_{0\le k<n}.
\tag{81.3}
$$
特别地，$S^n=I$，且这 $n$ 个特征值互异。

给定 $a=(a_0,\ldots,a_{n-1})^\top$，定义循环矩阵（circulant matrix）
$$
C(a)=\sum_{r=0}^{n-1}a_rS^r.
$$
展开可得其作用
$$
(C(a)x)_j=\sum_{r=0}^{n-1}a_r x_{j-r\bmod n}.
\tag{81.4}
$$
即 $C(a)_{j\ell}=a_{j-\ell\bmod n}$，第一列是 $a$。它是由循环移位生成的矩阵；这与第四十八章所说的具有循环向量的矩阵概念不同。

**定理 81.2（循环矩阵的幺正对角化）。** 对任意 $a$，
$$
FC(a)F^*=\operatorname{diag}(\lambda_0,\ldots,\lambda_{n-1}),
\qquad
\lambda_k=\sum_{r=0}^{n-1}a_r\omega^{-kr}=\sqrt n(Fa)_k.
\tag{81.5}
$$

**证明。** 由 $F^*F=I$ 与 (81.3)，对每个 $r\ge0$，
$$
FS^rF^*=\operatorname{diag}(\omega^{-kr})_{k=0}^{n-1}.
$$
将这些对角矩阵按系数 $a_r$ 作线性组合即得结论。$\square$

因此每个循环矩阵都是正规矩阵并可由相同的 Fourier 基幺正对角化。循环矩阵之间彼此交换，因为变换后的对角矩阵交换。

反过来，若方阵 $M$ 满足 $MS=SM$，则 $S$ 的每个一维特征空间均为 $M$ 的不变子空间：对于特征向量 $v$，$SMv=MSv=\lambda Mv$。因此 $FMF^*$ 为对角矩阵。令其对角元素构成的列向量为 $\eta$，取 $a=n^{-1/2}F^*\eta$，按 (81.5) 得 $M=C(a)$。故循环矩阵恰为所有与该循环移位算子交换的方阵。

## 81.3 循环矩阵的秩、行列式与逆

因为 (81.5) 是相似变换，$C(a)$ 的秩和行列式由其特征值确定：
$$
\operatorname{rank}C(a)=\#\{k:\lambda_k\ne0\},\qquad
\det C(a)=\prod_{k=0}^{n-1}\lambda_k.
$$
若全部 $\lambda_k$ 都非零，则它的逆仍为循环矩阵：
$$
C(a)^{-1}=C(b),\qquad
b=\frac1{\sqrt n}F^*(\lambda_k^{-1})_{k=0}^{n-1}.
\tag{81.6}
$$
因为 $C(b)$ 经 Fourier 相似变换后的对角项为 $\lambda_k^{-1}$。若存在零特征值，则 $C(a)x=y$ 有解当且仅当 $\hat y_k=0$ 对所有 $\lambda_k=0$ 的 $k$ 成立；在非零特征值处令 $\hat x_k=\hat y_k/\lambda_k$，零特征值对应的坐标可任取，再经逆变换即得全体解。

## 81.4 实循环矩阵与谱对称性

若 $a$ 是实向量，利用 $\overline{\omega}=\omega^{-1}$ 得
$$
\lambda_{n-k\bmod n}=\overline{\lambda_k}.
$$
所以实循环矩阵的非实特征值成共轭对出现。在 $a$ 为实向量的条件下，由 $C(a)_{j\ell}=a_{j-\ell\bmod n}$，矩阵 $C(a)$ 对称当且仅当 $a_{j-\ell\bmod n}=a_{\ell-j\bmod n}$ 对所有 $j,\ell$ 成立，亦即 $a_r=a_{-r\bmod n}$ 对所有 $r$ 成立。此时由实对称矩阵的谱定理，所有 $\lambda_k$ 均为实数。

例如 $n=4$ 时 $\omega=i$，取 $a=(2,1,0,1)$。计算得 $\lambda=(4,2,0,2)$，故该矩阵的秩为 $3$，核为 $v^{(2)}$ 所张成的一维空间，即由交替符号向量 $(1,-1,1,-1)^\top$ 张成的空间。由实对称矩阵的谱定理，半正定性等价于每个 $\lambda_k$ 均非负。

## 习题

<div data-mb-exercise="ch81-ex01">

**81.1** 取 $n=4,x=(1,2,0,0)^\top$，按负号和 $1/\sqrt n$ 归一化约定直接计算 $\hat x$，并验证有限维 Parseval 恒等式。

</div>

<div data-mb-exercise="ch81-ex02">

**81.2** 取 $n=3,x=(1,2,3)^\top$，写出向右循环移位的矩阵和 $Sx$。使用 $\omega=\exp(2\pi i/3)$ 验证 $v^{(1)}$ 的特征值，并比较 $F(Sx)$ 的频率索引一的坐标与 $Fx$ 的对应坐标。

</div>

<div data-mb-exercise="ch81-ex03">

**81.3** 计算 $n=4$、$a=(2,1,0,1)^\top$ 的循环矩阵的四个特征值、秩、行列式和核空间，最后直接验证一个核向量。

</div>

<div data-mb-exercise="ch81-ex04">

**81.4** 取 $n=3,a=(2,1,0)^\top$，证明 $C(a)$ 可逆，并通过循环系数方程求逆矩阵的第一列，检验所得逆对应的循环矩阵的乘积。

</div>

<div data-mb-exercise="ch81-ex05">

**81.5** 对 $n=4,a=(1,2,3,2)^\top$，判断 $C(a)$ 是否实对称，计算全部特征值，并据此判断其是否半正定和可逆。

</div>
