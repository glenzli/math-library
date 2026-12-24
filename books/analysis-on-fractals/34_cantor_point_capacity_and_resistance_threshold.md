# 第三十四章　缩到只剩一个点，跳跃能量还看不看得见它

在二元超度量空间里，长度越来越深的柱集最终只剩一个点。若要迫使能量空间里的函数在这些柱上达到一，最少要付出的能量是否也趋于零？我们在第三十二章已经知道各个 Haar 模态的确切代价，这次把每个尺度上到同一点的波形累加起来，便能读出点容量何时消失，何时还能强制一个可连续读取的点值。

## 34.1 固定的是柱平均，先找它的最小代价

沿用[跳跃 Haar 谱](32_binary_cantor_jump_energy_and_haar_spectra.md)，记 $q=2^\alpha$、第 $n$ 层正特征值为 $\lambda_n$，满足 $\lambda_n\asymp q^n$。对实值函数记
$$
\|f\|_{\mathcal E_1}^2=\|f\|_{L^2(\mu)}^2+\mathcal E(f).
$$
这里必须加入平方积分，否则常函数就能零代价地满足任何一点取一的要求。令 $\mathcal H$ 为具有有限此范数的闭能量空间。长度 $N$ 的柱集 $C_N(x)$ 由 $x$ 的前 $N$ 位确定，$E_Nf$ 为在柱中取平均的函数。定义柱的容量为
$$
\operatorname{cap}_1(C_N(x))=
\inf\{\|f\|_{\mathcal E_1}^2:f\in\mathcal H,\ f\ge1
\text{ 在该柱上几乎处处}\}.
$$
长度零对应全空间。点的容量用这些开闭柱邻域的容量下极限定义；因为任一点的每个开邻域都包含一个这样的柱，这等价于在所有开邻域上取下确界。

定义
$$
k_N(z,x)=1+\sum_{n<N}\frac{h_{x|n}(x)h_{x|n}(z)}{1+\lambda_n},
\qquad K_N=1+\sum_{n<N}\frac{2^n}{1+\lambda_n},
\tag{34.1}
$$
其中 $x|n$ 为 $x$ 的长度 $n$ 前缀，$h_w$ 为第 32 章的归一 Haar 波形。按能量内积计算，$\langle f,k_N(\cdot,x)\rangle_{\mathcal E_1}=E_Nf(x)$；每个层的能量因子恰与分母相消。且 $\|k_N(\cdot,x)\|_{\mathcal E_1}^2=K_N$，因为 $h_{x|n}(x)^2=2^n$。由 Cauchy–Schwarz，若 $f$ 在柱上至少为一，便有
$$
1\le E_N f(x)^2\le K_N\|f\|_{\mathcal E_1}^2.
$$
另一方面，$k_N(z,x)=K_N$ 在整个目标柱上恒成立，取 $f_*=k_N(\cdot,x)/K_N$ 就满足要求且能量恰为 $1/K_N$。因此
$$
\operatorname{cap}_1(C_N(x))=K_N^{-1}.
\tag{34.2}
$$
这一步说明在固定柱平均的松弛问题中找到的极小者，确实满足原来整个柱上至少取一的约束；不能只依据平均值下界就直接宣称容量得到了等号。

## 34.2 容量的三种临界表现

由 $\lambda_n\asymp q^n$ 知 $K_N$ 的尾部各项与 $(2/q)^n$ 同阶，所以当 $N\to\infty$ 时，柱容量有三个不同的表现：
$$
\operatorname{cap}_1(C_N(x))\asymp
\begin{cases}
2^{-(1-\alpha)N},&0<\alpha<1,\\
N^{-1},&\alpha=1,
\end{cases}
\qquad
\lim_{N\to\infty}\operatorname{cap}_1(C_N(x))=K_\infty^{-1}>0
\quad(\alpha>1).
\tag{34.3}
$$
在最后一种情况下 $\mathcal H$ 中的函数都具有唯一连续代表。事实上，对柱平均 $E_N f,E_M f$（$M>N$）之差，用 Haar 系数在每个点作加权 Cauchy–Schwarz，有
$$
|E_Mf(x)-E_Nf(x)|^2\le
\left(\sum_{n=N}^{M-1}\frac{2^n}{1+\lambda_n}\right)
\|f\|_{\mathcal E_1}^2 .
$$
尾级数在 $\alpha>1$ 时趋零，故柱平均一致收敛为连续函数，且因它们在 $L^2$ 中也趋于 $f$，极限就是代表；测度在每个非空开柱上为正，两个连续代表若几乎处处相等即处处相等。反过来，若 $\alpha\le1$，柱函数 $f_*$ 在点取一但能量范数趋于零，说明点值在柱函数上的评价不可能延拓为 $\mathcal H$ 上的连续线性泛函。这里不能用任意修改零测点处的 $L^2$ 代表代替这种经过连续延拓的点值。

## 34.3 不加平方积分，改为比较两个点的差

对不同的 $x,y$，记共有前缀长度为 $m$，用柱函数定义点差阻抗
$$
R(x,y)=\sup_{\mathcal E(f)>0}
\frac{|f(x)-f(y)|^2}{\mathcal E(f)}.
$$
此时常数自然在差中消掉，可以只用原跳跃能量。对 Haar 展开逐项计算这个点差泛函的平方范数：$n<m$ 时两点上的波形值相同；$n=m$ 时处于同一个柱的两个不同子柱，一个波形的差平方是 $4\cdot2^m$；更细的 $n>m$ 时，两点各有一个非零波形且支撑不同，差平方合计为 $2\cdot2^n$。因此
$$
R(x,y)=\frac{4\cdot2^m}{\lambda_m}
+2\sum_{n>m}\frac{2^n}{\lambda_n}.
\tag{34.4}
$$
严谨地说，先在有限深度的柱函数中作加权 Cauchy–Schwarz，并取系数正比于 $(h_w(x)-h_w(y))/\lambda_n$ 的函数得到等号；再让深度趋于无穷，所以 (34.4) 也允许无穷值。

当 $\alpha>1$ 时，$R$ 与 $d(x,y)^{\alpha-1}$ 同阶，而 $\alpha\le1$ 时任意异点的 $R$ 都无穷。在有限的情形，令 $R_m$ 表示共有 $m$ 位的值，(34.4) 给 $R_m-R_{m+1}=4\cdot2^m(1/\lambda_m-1/\lambda_{m+1})>0$，故以 $R(x,x)=0$ 补全后它仍是超度量。于是此时有精确的通用点差估计 $|f(x)-f(y)|^2\le R(x,y)\mathcal E(f)$，由柱平均极限也适用于能量空间的连续代表。相较于原距离，能量看见的点值规则性指数为 $(\alpha-1)/2$，而不是跳跃核本身的指数 $\alpha$。

## 习题

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 取 $\alpha=1$，写出 $K_N$ 的级数，证明 $\operatorname{cap}_1(C_N)\sim3/(2N)$。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 取 $\alpha=2$。利用 $\lambda_n\ge4^n$ 给出 $1\le K_\infty\le3$，并估计从 $K_N$ 到 $K_\infty$ 的尾差。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 对任意 $\alpha>0$，求长度一的柱的容量，并求使容量达到下确界的函数在两个长度一柱上的值。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 设 $\alpha>1$，从 (34.4) 直接推出 $R_m>R_{m+1}$，并证明 $R$ 满足强三角不等式。为何这不只是一般 Hilbert 空间平方距离的性质？

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 若 $\alpha\le1$ 且 $x\ne y$，构造一列柱函数，能量均为一，但其点差 $|f(x)-f(y)|$ 趋于无穷。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
