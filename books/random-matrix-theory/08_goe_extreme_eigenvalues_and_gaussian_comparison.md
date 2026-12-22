# 第八章　半圆的边缘：最大特征值真的停在二吗

半圆律能说清 $1\%$ 的特征值大致在哪里，却不能直接看见最外面的那一个：改动单个特征值，只会挪走经验测度的 $1/n$。在高斯正交系综里，最大特征值可改写成一族高斯变量的最大值。比较这族变量在不同方向上的波动，再配合高斯集中，就能得到谱边的常数 $2$，不用把矩法一直推到越来越高的次数。

## 8.1　比较方向之间的差，而不是各方向的方差

**定义 8.1（本章的 GOE 归一化）。** 令 $H_n$ 为 $n$ 阶实对称矩阵，上三角取独立的标准高斯 $Z_{ij}$，令 $H_{ii}=\sqrt{2/n}\,Z_{ii}$，$H_{ij}=H_{ji}=Z_{ij}/\sqrt n$（$i<j$）。这组矩阵满足定义 2.1：将矩阵乘以 $\sqrt n$ 后，非对角元素的方差恰为一，对角的方差为二，且各阶绝对矩统一有界。第七章的统一第四矩条件也成立。

**引理 8.2（有限高斯比较）。** 设 $X=(X_1,\ldots,X_m)$、$Y=(Y_1,\ldots,Y_m)$ 为中心高斯向量。若对任意 $i,j$ 有
$$
\mathbb E(X_i-X_j)^2\le\mathbb E(Y_i-Y_j)^2,
$$
则 $\mathbb E\max_i X_i\le\mathbb E\max_i Y_i$。结论不要求每个坐标的方差分别匹配。

**证明。** 可在同一空间用独立的 $X,Y$ 实现各自分布。考虑光滑最大值 $\Phi_\beta(z)=\beta^{-1}\log\sum_i e^{\beta z_i}$，$\beta>0$，记 $p_i=e^{\beta z_i}/\sum_j e^{\beta z_j}$。其梯度为 $p_i$，Hessian 元素为 $\beta(p_i\mathbf1_{\{i=j\}}-p_i p_j)$。令 $Z(t)=\sqrt{1-t}\,X+\sqrt t\,Y$，写 $\Delta=C_Y-C_X$ 为协方差差。对 $0<t<1$，用链式法则及高斯分部积分，
$$
\frac{d}{dt}\mathbb E\Phi_\beta(Z(t))
=\frac12\sum_{i,j}\Delta_{ij}\,\mathbb E[\partial_{ij}\Phi_\beta(Z(t))]
=\frac\beta4\mathbb E\sum_{i,j}p_i p_j(\Delta_{ii}+\Delta_{jj}-2\Delta_{ij})\ge0.
$$
第一步可将高斯向量写成标准独立坐标的线性像，再对每个标准密度积分一次；这也适用于奇异协方差。导数在端点之外可在期望内计算，因为梯度有界，$X,Y$ 的一阶矩有限。端点处由 $\Phi_\beta$ 的线性增长和支配收敛接上。最后 $\max_i z_i\le\Phi_\beta(z)\le\max_i z_i+(\log m)/\beta$，令 $\beta\to\infty$。

例如，各坐标看起来都像标准正态，并不表示它们的最大值等同于独立抽样。若两个读数完全重合，它们的差恒为零；另两个同分布但独立的读数，其差的方差却是二。引理关心的是这一区别。

## 8.2　Rayleigh 商的两点协方差

令 $u,v$ 为单位向量，$X_v=v^{\mathsf T}H_nv$。展开上三角的独立坐标，
$$
\mathbb E X_u X_v=\frac2n\sum_i u_i^2v_i^2+\frac4n\sum_{i<j}u_i u_j v_i v_j
=\frac2n\langle u,v\rangle^2.
\tag{8.1}
$$
平方内积正确反映 $X_{-v}=X_v$。取另一族 $Y_v=2\langle g,v\rangle/\sqrt n$，$g$ 为标准 $n$ 维高斯向量。当 $c=\langle u,v\rangle$ 时，
$$
\mathbb E(X_u-X_v)^2=\frac4n(1-c^2),\qquad
\mathbb E(Y_u-Y_v)^2=\frac8n(1-c).
$$
后者减前者等于 $4(1-c)^2/n$，所以对任一有限采样方向集合，可比较两族最大值的期望。

**命题 8.3（最大特征值的有限维期望上界）。** 对每个 $n\ge1$，
$$
\mathbb E\lambda_{\max}(H_n)\le\frac{2}{\sqrt n}\mathbb E\|g\|_2\le2.
\tag{8.2}
$$

**证明。** 用一列递增有限集逼近整个球面，稠密性和连续性使两族有限最大值分别趋于其球面最大值。有限最大值的绝对值分别被 $\|H_n\|_F$ 和 $2\|g\|_2/\sqrt n$ 控制，均可积，故保留期望不等式。由 Rayleigh 变分，在球面最大化 $X_v$ 得到 $\lambda_{\max}(H_n)$；由 Cauchy–Schwarz，最大化 $Y_v$ 得到 $2\|g\|_2/\sqrt n$。最后 $\mathbb E\|g\|_2\le(\mathbb E\|g\|_2^2)^{1/2}=\sqrt n$。

## 8.3　用高斯集中排除孤立的大特征值

**定理 8.4（GOE 的两个谱边）。** 对任意 $t>0$，
$$
\mathbb P(\lambda_{\max}(H_n)>2+t)\le e^{-nt^2/4},\qquad
\mathbb P(\|H_n\|_{\rm op}>2+t)\le 2e^{-nt^2/4}.
\tag{8.3}
$$
若将这列矩阵放在同一个概率空间中（不要求不同 $n$ 独立），则几乎必然
$\lambda_{\max}(H_n)\to2$、$\lambda_{\min}(H_n)\to-2$。

**证明。** 对实对称矩阵 $A,B$，Rayleigh 公式给 $|\lambda_{\max}(A)-\lambda_{\max}(B)|\le\|A-B\|_{\rm op}\le\|A-B\|_F$。用定义 8.1 的独立高斯坐标，Frobenius 平方差恰为这些坐标平方差和的 $2/n$ 倍：每个非对角坐标在两处出现，对角坐标本身带 $\sqrt2$。因此 $\lambda_{\max}$ 作为标准高斯向量的函数有 Lipschitz 常数 $\sqrt{2/n}$。调用《高维概率》第七章定理 7.3 的高斯 Lipschitz 集中，$\mathbb P(\lambda_{\max}>\mathbb E\lambda_{\max}+t)\le e^{-nt^2/4}$；由 (8.2) 得首式。$-H_n$ 与 $H_n$ 同分布，故用并集上界得第二式。

对每个固定有理数 $t>0$，第二式关于 $n$ 可和；Borel–Cantelli 给 $\limsup\|H_n\|_{\rm op}\le2$。反方向用半圆律（定理 2.11）：对任何 $0<t<2$，在 $(2-t,2)$ 内选一个非负、有界、连续且不恒零的函数，支集取在区间内部，则其半圆积分为正。经验积分从某个 $n$ 起也为正，因而一定有特征值高于 $2-t$。在 $(-2,-2+t)$ 用同样的检验得到最小特征值低于 $-2+t$。与算子范数的上极限合在一起即得。

**例题 8.5（维数二的核对）。** 当 $n=2$ 时，对角 $a,d$ 独立服从 $\mathcal N(0,1)$，非对角 $b$ 独立服从 $\mathcal N(0,1/2)$。最大特征值是 $(a+d)/2+\sqrt{((a-d)/2)^2+b^2}$。根号里两项来自独立的方差 $1/2$ 的高斯，半径的均值为 $\sqrt\pi/2$，所以 $\mathbb E\lambda_{\max}=\sqrt\pi/2<2$。极限上界并不是小样本中的恒等式，也没有说明谱边在更细的尺度上服从什么分布。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 设 $n\ge2$。分别取 $v=u$、$v=-u$、$u\perp v$，算 $X,Y$ 两族的增量方差。哪种情况下 $X_u,X_v$ 独立，哪种情况下它们只是同一个读数？

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 比较两个完全相同的标准高斯读数与两个独立的标准高斯读数的最大值期望，精确算出它们的差。说明仅知道坐标方差不足以做比较。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 在维数二的例题中，从极坐标积分推导根号项的分布函数和期望，验证 $\mathbb E\lambda_{\max}(H_2)=\sqrt\pi/2$。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 给定 $0<\delta<1$，从 (8.3) 构造一个以至少 $1-\delta$ 的概率同时包含所有特征值的对称区间。取 $\delta=n^{-2}$、$n\ge2$ 时，区间的额外半宽是多少？

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 利用 (8.3) 证明 $\sup_n\mathbb E\|H_n\|_{\rm op}^2<\infty$，再推出 $\mathbb E\lambda_{\max}(H_n)\to2$。半圆律为什么单独不能给出这项期望极限？

</div>
