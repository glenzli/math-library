# 第十章　一维自旋环的两点关联，怎么同时看见两条路

第一章以转移矩阵求出一维 Ising 环的配分函数。若想问两只自旋是否同向，就不能只数所有权重，要在转移矩阵的两处插入相应读数。环与直链的一个小区别由此变得清楚：到另一个位置可以沿短的一段，也可以绕剩余的一段，有限环的关联把两条长度都留下了。下面由这条有限公式推得关联长度、总磁化波动和零场响应。

## 10.1　两次读数夹在转移矩阵之间

取 $n\ge3$ 个自旋 $\sigma_i\in\{-1,1\}$，周期条件 $\sigma_n=\sigma_0$。在零场下，构型权重正比于 $\exp(K\sum_i\sigma_i\sigma_{i+1})$，$K\ge0$。按 $+1,-1$ 排自旋状态，令
$$
T=\begin{pmatrix}e^K&e^{-K}\\e^{-K}&e^K\end{pmatrix},
\qquad D=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$
两个特征值为 $\lambda_+=2\cosh K$、$\lambda_-=2\sinh K$，置 $t=\lambda_-/\lambda_+=\tanh K$。最高特征值对应对称方向，另一个对应反对称方向。

**定理 10.1（有限环的两点式）。** 对 $0\le r<n$，
$$
C_n(r)=\mathbb E(\sigma_0\sigma_r)
=\frac{t^r+t^{n-r}}{1+t^n}.
\tag{10.1}
$$
在 $K=0,r=0$ 时仍将 $t^0$ 读作 $1$。

**证明。** 在迹 $\operatorname{tr}(T^n)$ 的按状态求和中，插入 $D$ 会乘以当前自旋的符号。因此两点期望的分子就是 $\operatorname{tr}(DT^rDT^{n-r})$。在 $T$ 的标准正交特征基中，$D$ 把对称向量和反对称向量互换，所以上式为 $\lambda_-^r\lambda_+^{n-r}+\lambda_+^r\lambda_-^{n-r}$。分母为 $\lambda_+^n+\lambda_-^n$，约去 $\lambda_+^n$ 得式子。$r=0$ 时也可直接用 $\sigma_0^2=1$ 检查。证毕。

只有一个自旋的期望为零，因为全体翻号不改变权重。这不等于一对自旋无关：有限正 $K$ 下，(10.1) 在不同点仍是正数。关于转移矩阵和关联的一维计算可对照 [Edinburgh 的统计物理讲义](https://www2.ph.ed.ac.uk/~dmarendu/ASP/Section2.pdf)。

## 10.2　先固定温度，才得到无穷链关联长度

取 $0<K<\infty$，固定 $r$，令 $n\to\infty$，有 $C_n(r)\to t^r$。定义（以格距为单位的）关联长度
$$
\xi(K)=-\frac{1}{\log(\tanh K)},\qquad t^r=e^{-r/\xi(K)}.
$$
所以同一个固定正温下，距离继续增长时关联指数衰减；低温则使这个衰减长度增大。

**命题 10.2（低温量级）。** 当 $K\to\infty$，$\xi(K)\sim \frac12e^{2K}$。

**证明。** 令 $z=e^{-2K}$，$\tanh K=(1-z)/(1+z)$。对数展开得 $\log t=\log(1-z)-\log(1+z)=-2z+O(z^3)$。将其负倒数取主项，便得到所求。证毕。

有限环的 $t^{n-r}$ 项在固定 $r,K$ 下会消失；当 $K$ 也随 $n$ 增大，$t$ 渐近 $1$，它可能和 $t^r$ 同阶。不能用先取无限体积再取低温的算法去替代所有双尺度极限。

## 10.3　平均磁化的方差和零场响应

记 $M_n=n^{-1}\sum_i\sigma_i$。若加入无量纲场 $h$，即把构型权重中的指数另加 $h\sum_i\sigma_i$，令 $\chi_n=\frac{d}{dh}\mathbb E_h M_n|_{h=0}$。若原来给的是具有单位的外场，要先换算成这个 $h$。

**定理 10.3（方差与响应的有限环公式）。** 对有限 $K\ge0$，
$$
\operatorname{Var}(M_n)
=\frac{1+t}{n(1-t)}\frac{1-t^n}{1+t^n},
\qquad
\chi_n=n\,\operatorname{Var}(M_n).
\tag{10.2}
$$
在固定 $K$ 下，$\chi_n\to (1+t)/(1-t)=e^{2K}$。

**证明。** 由于零场均值为零，$\operatorname{Var}(M_n)=n^{-2}\sum_{i,j}\mathbb E(\sigma_i\sigma_j)$。平移对称令每个起点上的第二重和相同，所以它等于 $n^{-1}\sum_{r=0}^{n-1}C_n(r)$。把 (10.1) 两个几何级数加起来，就是首式。求导方面，有限和可逐构型求导：对任意读数 $A$，$\frac{d}{dh}\mathbb E_h A=\operatorname{Cov}_h(A,\sum_i\sigma_i)$。取 $A=M_n$ 就得到第二式。最后令 $n\to\infty$，用 $t<1$ 与 $\tanh K$ 的分式表示即得。证毕。

**例 10.4（两种顺序给两种波动）。** 固定 $n$ 让 $K\to\infty$，顶权重集中到全向上和全向下两个构型，零场对称让二者各占一半，于是 $M_n$ 的方差趋于 $1$。反之，固定任意有限 $K$ 时令 $n\to\infty$，其方差由 (10.2) 趋于 $0$；之后再增大 $K$，此前所得的极限仍是 $0$。这说明我们必须先说清两个参数如何一起变。

## 习题

<div data-mb-exercise="ch10-ex01">

**10.1** 若 $n=4,t=1/2$，求 $C_4(1),C_4(2)$ 及 $\operatorname{Var}(M_4)$。

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 当 $n=3,t=1/3$ 时，算相邻两点的关联与方差。它们为何不同于把无穷链公式 $t^r$ 直接代入？

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 从有限配分权重的商直接推导 $\frac{d}{dh}\mathbb E_h M_n=n\operatorname{Var}_h(M_n)$，说明它不限于零场。

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 求关联长度恰为一个格距时的 $K$，并说明 $K$ 增大时 $\xi$ 的变化方向。

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 用 (10.2) 而不是构型权重，复核当 $K,n$ 按两种顺序趋于无穷时波动的不同极限。

</div>

[习题解答](SOLUTIONS.md#第十章)
