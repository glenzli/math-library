# 第七十二章　Poisson 化的 Plancherel 分布：最长行分布的精确 Toeplitz 行列式

宏观极限形状已经给出了最长行的下侧界，但要得到常数二的精确上侧界，需要能直接控制边界粒子的位置。首先作一个有用的换元：不再固定杨图格数，而让它服从一个 Poisson 随机变量。这样标准杨表公式中的阶乘归一因子与 Poisson 权重合并，杨图概率变成两个倒阶乘行列式的乘积。限制杨图行数以后，这些行列式恰好可解释为同一矩阵的子行列式平方，因而无穷求和可以通过 Cauchy–Binet 变成一张有限 Toeplitz 行列式。这一步给出精确分布公式，同时为下一章把杨图解释成行列式点过程打下基础。

## 72.1 Poisson 化使权重成为行列式平方

固定实参数 $t>0$，取 $N$ 为均值 $t^2$ 的 Poisson 随机变量。条件于 $N=n$，令划分服从秩 $n$ 的 Plancherel 分布 $\pi_n$。所得无固定秩的概率分布为
$$
 \mathbb P_t(\lambda)=e^{-t^2}
       t^{2|\lambda|}\left(\frac{f^\lambda}{|\lambda|!}\right)^2.
$$
这是概率测度，因为逐秩的平方和 $\sum_{\lambda\vdash n}(f^\lambda)^2=n!$ 与 Poisson 级数给总和一。

设 $\ell\ge1$，限制图的行数 $\ell(\lambda)\le\ell$，将行长补零到 $\ell$ 项。定义严格递减的整数位置
$$
 x_i=\lambda_i-i,\qquad i=1,\ldots,\ell.
$$
于是 $x_\ell\ge-\ell$。反过来，任取 $\ell$ 个互异整数处于 $\{-\ell,-\ell+1,\ldots\}$ 中，按严格递减排列为 $x_1,\ldots,x_\ell$，则 $x_i\ge-i$，因此 $\lambda_i=x_i+i$ 是非负且非增的行长。这是一个双射。

定义矩阵 $A_t$，行标为所有 $x\in\mathbb Z$，列标为 $j=1,\ldots,\ell$，矩阵项为
$$
 A_t(x,j)=
 \begin{cases}
 \dfrac{t^{x+j}}{(x+j)!},&x+j\ge0,\\
 0,&x+j<0.
 \end{cases}
$$
它在 $x<-\ell$ 的行全零。[斜标准表倒阶乘行列式](10_standard_tableaux_and_hook_lengths.md)取直图情形给
$$
 \frac{f^\lambda}{|\lambda|!}
 =\det\left(\frac1{(\lambda_i-i+j)!}\right)_{1\le i,j\le\ell}.
$$
对所选行 $X=\{x_1,\ldots,x_\ell\}$，在每个非零行列式展开项中，$t$ 的总指数为 $\sum_i x_i+\sum_j j=|\lambda|$。因此
$$
 t^{|\lambda|}\frac{f^\lambda}{|\lambda|!}
 =\det A_t[X,\{1,\ldots,\ell\}]
$$
（行序按位置递减；其他行序只相差符号）。所以无归一因子的 Poisson 化权重恰是子行列式的平方。

## 72.2 Cauchy–Binet 给出有限 Toeplitz 行列式

矩阵每列属于 $\ell^2(\mathbb Z)$，因为阶乘使平方级数收敛。设有限 Gram 矩阵为
$$
 G_\ell(t)=A_t^*A_t,\qquad
 G_{ij}=\sum_{x\in\mathbb Z}A_t(x,i)A_t(x,j).
$$
由于选取行 $x=-1,\ldots,-\ell$、按 $x=-i$ 排列，其行列式为一（对应上三角矩阵，主对角一），各列线性无关，$G_\ell(t)$ 正定。

在有限行范围 $[-\ell,M]$ 中应用 Cauchy–Binet：
$$
 \det(A_{t,M}^*A_{t,M})
 =\sum_{\substack{X\subseteq[-\ell,M]\\|X|=\ell}}
         (\det A_t[X,\{1,\ldots,\ell\}])^2 .
$$
当 $M\to\infty$，Gram 各条目收敛到 $G_\ell(t)$，行列式因连续性收敛；右侧由非负项单调收敛到所有行集的和。这就严谨地处理了无穷行矩阵的 Cauchy–Binet 极限。

令 $q=|i-j|$，逐项换下标得到
$$
 G_{ij}=\sum_{k\ge0}\frac{t^{2k+q}}{k!(k+q)!}
       = I_q(2t),
$$
其中最后一式记作第一类修正 Bessel 函数的相应级数；本章只需要这个绝对收敛的定义。因为条目仅依赖 $i-j$，$G_\ell(t)$ 是 Toeplitz 矩阵。于是得到
$$
 \mathbb P_t(\ell(\lambda)\le\ell)
 =e^{-t^2}\det(I_{|i-j|}(2t))_{1\le i,j\le\ell}.
$$
标准表的转置给 $f^{\lambda'}=f^\lambda$，故该概率也等于第一行长度不超过 $\ell$ 的概率。因此
$$
 \boxed{\displaystyle
 \mathbb P_t(\lambda_1\le\ell)
  =e^{-t^2}\det(I_{|i-j|}(2t))_{1\le i,j\le\ell}.}
$$
这通常称为 Poisson 化 Plancherel 分布的 Gessel 行列式公式。$\ell=0$ 时使用空行列式一，得到空图的概率 $e^{-t^2}$；$t=0$ 则由连续性得到只在空图处有质量的极限。

## 72.3 同一行列式的积分表示

将 $z=e^{i\varphi}$ 代入
$$
 e^{t(z+z^{-1})}
   =\left(\sum_{a\ge0}\frac{t^a z^a}{a!}\right)
    \left(\sum_{b\ge0}\frac{t^b z^{-b}}{b!}\right),
$$
可知其 Fourier 系数为
$$
 I_{|q|}(2t)=\frac1{2\pi}\int_0^{2\pi}
             e^{2t\cos\varphi}e^{-iq\varphi}\,d\varphi .
$$
故 $G_\ell(t)$ 是函数 $1,z,\ldots,z^{\ell-1}$ 在加权单位圆上的 Gram 矩阵。对 Gram 行列式按两个置换展开再逐项积分，可得
$$
 \det G_\ell(t)
 =\frac1{\ell!(2\pi)^\ell}
    \int_{[0,2\pi]^\ell}
       \left|\det(z_a^{j-1})_{a,j=1}^\ell\right|^2
       \prod_{a=1}^\ell e^{2t\cos\varphi_a}\,d\varphi_a,
 \qquad z_a=e^{i\varphi_a}.
$$
证明中两个置换的相对置换固定后，重新标记全部积分变量可将其中一个变为恒等置换；共有 $\ell!$ 种原置换给同一个 Gram 行列式展开项，故前面的 $\ell!$ 正好消去。Vandermonde 公式进一步将绝对值平方写成
$\prod_{a<b}|z_a-z_b|^2$。

这个积分表示和 Toeplitz 行列式是同一个精确事件概率的两种表示，本身尚未给出大 $t$ 时边缘的渐近阶。后面将选另一条路线：先把有限行矩阵的子行列式平方理解为正交投影点过程，再让行数上界趋于无穷，从而得到直接适合边缘尾概率的核。

## 习题

<div data-mb-exercise="ch72-ex01">

证明大小为 $\ell$ 的严格递减位置集 $x_1>\cdots>x_\ell\ge-\ell$ 与不超过 $\ell$ 行的杨图之间的一一对应，并验证总格数为 $\sum_i(x_i+i)$。

</div>

<div data-mb-exercise="ch72-ex02">

对 $\ell=2,\lambda=(2,1)$，写出选行位置、$A_t$ 的相应二行子矩阵及其行列式，核对它等于 $t^3 f^{(2,1)}/3!$。

</div>

<div data-mb-exercise="ch72-ex03">

取 $\ell=1$，从 Poisson 化权重直接计算图只有一行（允许空图）的概率，再从 Toeplitz 行列式计算同一概率，核对一致。

</div>

<div data-mb-exercise="ch72-ex04">

令 $\ell=2$，求 $\mathbb P_t(\lambda_1\le2)$ 的二阶行列式表达式。说明为何即使两个 Bessel 函数的数值接近，行列式仍严格为正。

</div>

<div data-mb-exercise="ch72-ex05">

利用指数级数在单位圆上的绝对收敛展开，证明 $e^{2t\cos\varphi}$ 的第 $q$ 个 Fourier 系数为 $I_{|q|}(2t)$，并核对 $q=0,1$ 两例。

</div>
