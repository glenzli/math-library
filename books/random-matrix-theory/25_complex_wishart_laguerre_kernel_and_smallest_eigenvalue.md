# 第二十五章　复 Wishart 的 Laguerre 核与最小特征值精确分布

上一章从高斯矩阵的 QR 分解得到了有限维 Wishart 矩阵密度。现在只保留这个正定矩阵的特征值，利用第十、十一章已建立的 Hermitian 特征值 Jacobian 和正交多项式方法，得到相应的 Laguerre 随机矩阵系综。这里特别计算方形复高斯矩阵与多一行矩形矩阵的最小特征值分布；这两个有限维公式比直接调用大维数谱律更精确。

## 25.1 从正定矩阵密度得到 Laguerre 联合密度

取 $m\times n$ 标准复高斯矩阵 $X$，$m\ge n\ge1$，沿用上章的尺度 $\mathbb E|X_{ij}|^2=1$，$W=X^*X$ 未除以 $m$。记
$$
 \alpha=m-n\in\mathbb Z_{\ge0}.
$$
矩阵密度 (24.3) 的可变部分为 $(\det W)^\alpha e^{-\operatorname{tr}W}$，它在酉共轭下保持不变。正定 Hermitian 矩阵的特征值均严格正。特征值重复的集合是判别式为零的代数集合，而判别式不恒为零（可取对角严格递增的正定矩阵），所以关于自由矩阵坐标的 Lebesgue 测度为零。因为矩阵分布有密度，特征值以概率一互异。

第十章的 Hermitian 特征值分解已给出对角化 Jacobian 的特征值部分是 Vandermonde 差的平方：在 $W=U\operatorname{diag}(\lambda_i)U^*$ 下，对于每个非对角方向 $(i,j)$ 的两个实自由坐标，微分乘子是 $\lambda_j-\lambda_i$，从而 Jacobian 因子为 $\prod_{i<j}(\lambda_j-\lambda_i)^2$。这条几何公式不依赖矩阵原密度的函数形式，因此同样适用于正定锥。积分掉酉方向，按无序特征值（随机将 $n$ 个特征值排列标号）写联合密度为
$$
 p_{n,\alpha}(\lambda_1,\ldots,\lambda_n)
 =\frac1{Z_{n,\alpha}}\prod_{i=1}^n
    \lambda_i^\alpha e^{-\lambda_i}
      \prod_{i<j}(\lambda_j-\lambda_i)^2
 \qquad(\lambda_i>0).
 \tag{25.1}
$$
这里 $Z_{n,\alpha}$ 负责整个 $(0,\infty)^n$ 上的归一化。若只在有序区域写密度，则要乘 $n!$。这一区分不会影响最小特征值等对称统计量，但会影响联合密度的归一化常数。

## 25.2 Rodrigues 公式与 Laguerre 多项式的范数

令 $w_\alpha(x)=x^\alpha e^{-x}$（$x>0$）。定义首一多项式
$$
 P_k^{(\alpha)}(x)=(-1)^k x^{-\alpha}e^x
      \frac{d^k}{dx^k}(e^{-x}x^{k+\alpha}),
       \qquad k\ge0 .
 \tag{25.2}
$$
这对应通常的 Laguerre 多项式 $L_k^{(\alpha)}$ 乘上 $(-1)^k k!$。由于 $\alpha$ 是非负整数，Leibniz 公式展开可知右侧是 $k$ 次多项式：全部导数施加在指数项时，得到 $x^k$，其他项的次数严格较低。

**引理 25.1（Laguerre 正交性与平方范数）。** 对权函数 $w_\alpha$，$(P_k^{(\alpha)})_{k\ge0}$ 是首一正交多项式族，其平方范数为
$$
 h_k=\int_0^\infty (P_k^{(\alpha)}(x))^2 w_\alpha(x)\,dx
     =k!\,\Gamma(k+\alpha+1).
 \tag{25.3}
$$

**证明。** 将 (25.2) 乘 $w_\alpha(x)$ 及任意次数小于 $k$ 的多项式 $g(x)$ 后积分。连续分部积分 $k$ 次，符号与 $(-1)^k$ 抵消，得到 $\int_0^\infty e^{-x}x^{k+\alpha}g^{(k)}(x)\,dx=0$。各边界项在无穷远都是指数衰减乘多项式，趋于零；在零点，所出现的 $e^{-x}x^{k+\alpha}$ 的导数次数至多 $k-1$，其展开中 $x$ 的幂至少为 $\alpha+1>0$，所以边界项也为零。此论证也适用 $g=P_k^{(\alpha)}$；因首一，$g^{(k)}=k!$，剩余积分为 $k!\int_0^\infty e^{-x}x^{k+\alpha}dx$，即 (25.3)。$k=0$ 时无需分部积分，直接为 $\Gamma(\alpha+1)$。

**定理 25.2（特征值归一化常数）。**  (25.1) 中所需的常数为
$$
 Z_{n,\alpha}=n!\prod_{k=0}^{n-1} k!\,\Gamma(k+\alpha+1).
 \tag{25.4}
$$

**证明。** 利用 Vandermonde 行列式及首一多项式的三角换基，
$$
 \prod_{i<j}(\lambda_j-\lambda_i)
  =\det[P_{j-1}^{(\alpha)}(\lambda_i)]_{i,j=1}^n.
$$
将平方展开为两个行列式的置换和，对每个 $\lambda_i$ 分别积分。因为各行只使用一个变量，两个列指标不同的积分由正交性为零，所以只有两个置换完全相同时非零。在每个剩余项中符号平方为正一，积分乘积恰为 $\prod_{k=0}^{n-1}h_k$。共有 $n!$ 个相同项，故归一化积分为 $n!\prod_kh_k$。代入引理 25.1 得式 (25.4)。这同时给一个从 Gram 矩阵精确密度到特征值统计的归一化链路。

## 25.3 投影核给出单点谱计数

令
$$
 \phi_k(x)=h_k^{-1/2}P_k^{(\alpha)}(x)\sqrt{w_\alpha(x)},
 \qquad
 K_{n,\alpha}(x,y)=\sum_{k=0}^{n-1}\phi_k(x)\phi_k(y).
 \tag{25.5}
$$
前者在普通 Lebesgue 测度下正交归一，后者是这 $n$ 个函数张成空间的积分投影核。由 (25.4) 及行列式乘法，联合密度可写为 $p_{n,\alpha}(\boldsymbol\lambda)=n!^{-1}\det[K_{n,\alpha}(\lambda_i,\lambda_j)]_{i,j=1}^n$。这里所有函数为实数。与第十一章 Hermite 核的证明相同，任意集合中的期望特征值个数为
$$
 \mathbb E\#\{i:\lambda_i\in A\}=\int_A K_{n,\alpha}(x,x)\,dx .
 \tag{25.6}
$$
可以直接验证：由置换对称性左边等于 $n$ 倍对第一特征值的边缘积分；用两个 $\det[\phi_{j-1}(\lambda_i)]$ 展开，积分掉其他 $n-1$ 个变量，正交性迫使这些位置使用相同列指标。剩下第一位置的列指标有 $n$ 种选择，每种恰出现 $(n-1)!$ 次；前因子 $n/n!$ 消去该重数，得到平方和 (25.5) 的对角。对 $A=(0,\infty)$ 积分得到 $n$，而不是概率归一化的一，因为这是总谱点计数强度。若想选一个均匀随机标号的特征值，其密度需除以 $n$。

## 25.4 最小特征值：方形与多一行时有简单公式

令 $\Lambda=\min_i\lambda_i(W)$。对一般 $\alpha$，求全部特征值同时超过 $t$ 的概率就是将 (25.1) 积分区域改为 $(t,\infty)^n$。作变量代换 $\lambda_i=x_i+t$，Vandermonde 差不变，而指数项多出 $e^{-nt}$，于是
$$
 \Pr(\Lambda>t)
 =\frac{e^{-nt}}{Z_{n,\alpha}}
   \int_{(0,\infty)^n}\prod_i(x_i+t)^\alpha e^{-x_i}
                    \prod_{i<j}(x_j-x_i)^2\,d\boldsymbol x,
 \quad t\ge0 .
 \tag{25.7}
$$
这条公式在有限维完全成立，没有取谱的极限。

**定理 25.3（方形复 Wishart 的最小特征值）。** 当 $m=n$ 即 $\alpha=0$ 时，
$$
 \Pr(\Lambda>t)=e^{-nt}\qquad(t\ge0).
 \tag{25.8}
$$
所以 $\Lambda$ 为速率 $n$ 的指数分布，归一化样本协方差 $W/n$ 的最小特征值为速率 $n^2$ 的指数分布。

**证明。** 在 (25.7) 中令 $\alpha=0$，积分立即等于 $Z_{n,0}$。于是得到 (25.8)。对于归一化矩阵，其最小特征值为 $\Lambda/n$，尾概率 $\Pr(\Lambda/n>t)=\Pr(\Lambda>nt)=e^{-n^2t}$。这说明该尺度下最小特征值恰有 $n^{-2}$ 量级，不需要用大维数谱密度近似尾部证明。

多一行时，积分多了 $\prod_i(x_i+t)$。它与平方 Laguerre 系综的平均特征多项式有关。先证明所需的平均恒等式。

**引理 25.4（平均特征多项式）。** 若随机点 $(\lambda_i)$ 服从 (25.1)，则
$$
 \mathbb E\prod_{i=1}^n(z-\lambda_i)=P_n^{(\alpha)}(z).
 \tag{25.9}
$$

**证明。** 左边为首一 $n$ 次多项式。只需验证它与所有 $z^k$（$0\le k<n$）关于权 $w_\alpha(z)$ 正交，因为首一正交多项式在每个次数唯一：两者差的次数小于 $n$ 且与自身正交，只能为零。

为验证正交性，将左边代入积分 $\int_0^\infty z^k w_\alpha(z)\,dz$ 的加权配对。记 $\Delta_n(\lambda)=\prod_{i<j}(\lambda_j-\lambda_i)$。则 $\Delta_{n+1}(\lambda_1,\ldots,\lambda_n,z)=\Delta_n(\lambda)\prod_i(z-\lambda_i)$。故该配对积分除了常数外变成
$$
 \int \Delta_{n+1}(\boldsymbol\lambda,z)\,
       \Delta_n(\boldsymbol\lambda)z^k
       w_\alpha(z)\prod_iw_\alpha(\lambda_i)\,d\boldsymbol\lambda\,dz.
$$
将 $\Delta_n$ 按单项式行列式展开，每项使用 $\lambda_1,\ldots,\lambda_n$ 的指数 $0,\ldots,n-1$ 各一次，和 $z^k$ 中必有一个指数重复。交换这两个具有相同指数的变量，权函数及单项式保持不变，而 $\Delta_{n+1}$ 反号；积分域亦不变，故该项积分等于自己的负值，为零。所有积分绝对收敛，因为是指数衰减乘多项式。于是所求平均多项式满足正交性，由唯一性即为右端。

**定理 25.5（多一行复 Wishart 的最小特征值）。** 当 $m=n+1$ 时，
$$
 \Pr(\Lambda>t)
  =e^{-nt}\sum_{j=0}^n\binom nj\frac{t^j}{j!}
 \qquad(t\ge0).
 \tag{25.10}
$$

**证明。** 将 $\alpha=1$ 代入 (25.7)。积分与 $Z_{n,1}$ 之比，可写为 $\alpha=0$ 的系综中 $\mathbb E_0\prod_i(x_i+t)$ 除以 $\mathbb E_0\prod_i x_i$，因为分子、分母同样都多出归一化常数 $Z_{n,0}$。平均特征多项式恒等式 (25.9) 使这一比值等于 $P_n^{(0)}(-t)/P_n^{(0)}(0)$。由 (25.2) 在 $\alpha=0$ 下作 Leibniz 展开，
$$
 P_n^{(0)}(z)=(-1)^n n!
       \sum_{j=0}^n\binom nj\frac{(-z)^j}{j!},
 \qquad P_n^{(0)}(0)=(-1)^n n!.
$$
具体地，在 $d^n(e^{-z}z^n)/dz^n$ 的第 $j$ 项中恰有 $j$ 次导数落在指数函数，另 $n-j$ 次落在 $z^n$，产生系数 $\binom nj(-1)^j(n!/j!)$ 以及剩余的 $z^j$；再乘 $(-1)^ne^z$ 即为所给式。取 $z=-t$，常数抵消，得到 (25.10)。

对于 $n=1$ 的多一行例子，尾概率 $e^{-t}(1+t)$ 正是两个独立标准复正态模平方之和的 Gamma 尾概率。对于更高的 $m-n$，仍可按 (25.7) 计算，但平均特征多项式的一次积公式不够直接给出 $\prod_i(x_i+t)^\alpha$ 的期望。关于更一般的 Wishart 最小特征值精确分布，可参看 [Edelman 的研究](https://doi.org/10.1016/0024-3795(91)90076-9)。本章的两个复情形特殊公式已经由平移与正交多项式完整证明。

## 习题

<div data-mb-exercise="ch25-ex01">

对 $n=1$、$m\ge1$，从联合密度 (25.1) 和归一化常数求唯一特征值的分布，验证与 Bartlett 分解相符。

</div>

<div data-mb-exercise="ch25-ex02">

在 $n=2,m=2$ 时，写出特征值的无序联合密度和谱计数强度 $K_{2,0}(x,x)$，并核对强度的积分为二。

</div>

<div data-mb-exercise="ch25-ex03">

设 $X$ 为 $5\times5$ 标准复高斯矩阵。求 $\Pr(\lambda_{\min}(X^*X)>1/5)$、最小特征值的均值，以及归一化矩阵 $X^*X/5$ 的最小特征值均值。

</div>

<div data-mb-exercise="ch25-ex04">

取 $n=2,m=3$。写出最小特征值尾概率和密度，并求其均值。

</div>

<div data-mb-exercise="ch25-ex05">

用 (25.9) 和 (25.2) 计算任意 $m\ge n$ 的复 Wishart 行列式一阶矩，并与 (24.4) 核对。

</div>
