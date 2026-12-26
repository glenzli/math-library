# 第三十五章　指数加权压缩 Gaussian 开链时，端点统计和协方差怎样一起改变

上一章从固定端点出发求得条件回转半径分布。本章从另一角度看同一个模型：将样本按 $e^{-\lambda R_g^2}$ 重加权，较紧凑路径的相对权重变大。因为平方回转半径在 Neumann 模式中为独立 Gaussian 平方和，指数加权后的中心化随机路径仍为 Gaussian，新的协方差是加常数项的 Neumann 逆算子去掉常数模式。我们将从模式和端点条件两种方法分别得到端点的协方差，并建立二者的联合 Fourier–Laplace 变换。

## 35.1　指数加权的概率测度仍是模式 Gaussian

记 $Q=qL$，$X(t)=PB(t)$ 是标准 Brownian 开链的中心化路径，$G=R_g^2=Q\int_0^1|X(t)|^2dt$，$E=\sqrt Q(B(1)-B(0))=\sqrt Q(X(1)-X(0))$。这里 $B(0)=0$。对 $\lambda\ge0$ 定义归一化的新概率测度

$$
 d\mathbb P_\lambda
    =\frac{e^{-\lambda G}}{Z_\lambda}\,d\mathbb P,
 \qquad Z_\lambda=\mathbb E e^{-\lambda G}>0.
 \tag{35.1}
$$

采取第三十章的 $e_n(t)=\sqrt2\cos(n\pi t)$、$\ell_n=(n\pi)^{-2}$，在每个空间坐标中令 $\xi_{in}=\langle X_i,e_n\rangle$。原概率下 $\xi_{in}$ 为独立中心 Gaussian、方差 $\ell_n$，且 $G=Q\sum_{i,n}\xi_{in}^2$。记 $z=\sqrt{2\lambda Q}$。

**定理 35.1（加权后的独立模式）。** 在 $\mathbb P_\lambda$ 下全部系数仍相互独立、为中心 Gaussian，其方差改为

$$
 \mathbb E_\lambda[\xi_{in}^2]
     =\frac{1}{n^2\pi^2+z^2}.
 \tag{35.2}
$$

**证明。** 任取一组有限模式指标 $I$，写 $G=G_I+G_{I^c}$。因全部有限组原系数独立，由极限平方和的可测性，$G_{I^c}$ 独立于 $\xi_I$。对仅依赖有限系数的有界可测函数 $\varphi$，

$$
 \mathbb E_\lambda[\varphi(\xi_I)]
 =\frac{\mathbb E[\varphi(\xi_I)e^{-\lambda G_I}]}
             {\mathbb E[e^{-\lambda G_I}]},
$$

因为 $I^c$ 的期望因子在分子分母约掉。原有限组密度的每个坐标正比于 $\exp(-\xi^2/(2\ell_n))$。加权后正比于

$$
 \exp\left(-\frac12(n^2\pi^2+2\lambda Q)\xi^2\right),
$$

归一化正是方差 (35.2) 的中心 Gaussian。每个有限组密度仍为乘积，故所有模式独立。证毕。

因此新概率下每个模式的方差均降低，降低比例为 $n^2\pi^2/(n^2\pi^2+z^2)$。低频模式的相对抑制更大，高频模式的相对变化则趋小。

## 35.2　从模式方差恢复点值协方差

原中心化路径具有连续协方差核 $k_0(t,s)$。第三十章已证明其协方差算子特征基为 $e_n$，零均值之外的常数模式特征值为零。因此

$$
 k_0(t,s)=\sum_{n\ge1}\frac{e_n(t)e_n(s)}{n^2\pi^2}.
$$

这里的等式也在点态而不只算子意义成立：右侧由 $\|e_n\|_\infty\le\sqrt2$ 和 $\sum n^{-2}<\infty$ 一致收敛为连续核，其算子与原协方差在完备基上相等，故核在平方可积意义相等，再由连续性处处相等。

对固定 $t$，$X_i(t)$ 的均方截断展开 $X_{i,N}(t)=\sum_{n=1}^N\xi_{in}e_n(t)$ 满足

$$
 \mathbb E|X_i(t)-X_{i,N}(t)|^2
   =k_0(t,t)-\sum_{n=1}^N\frac{e_n(t)^2}{n^2\pi^2}\to0,
$$

这里交叉项通过 $\mathbb E[X_i(t)\xi_{in}]=\ell_ne_n(t)$ 得到。因为 $d\mathbb P_\lambda/d\mathbb P\le1/Z_\lambda$，同样的均方收敛在新概率下也成立。对于任意有限组点值，模式截断向量新概率下联合 Gaussian，均方极限给联合 Gaussian；跨坐标的交叉协方差仍为零。故每个空间坐标的协方差核为

$$
 k_z(t,s)=\sum_{n\ge1}\frac{e_n(t)e_n(s)}{n^2\pi^2+z^2},
 \tag{35.3}
$$

级数绝对一致收敛。这样不仅得到 $L^2$ 模式统计，还合理地恢复了闭区间端点的点值，包括 $t=0$ 和 $t=1$。仅知道一个 $L^2$ 元素的级数收敛原本不足以直接读取端点，连续核与均方误差是必要的补充步骤。

## 35.3　闭式 Neumann Green 核及常数模式

对 $z>0$，定义

$$
 H_z(t,s)=\frac{\cosh(z\min(t,s))\cosh(z(1-\max(t,s)))}
                 {z\sinh z}.
 \tag{35.4}
$$

**定理 35.2（中心化协方差的闭式）。** 当 $z>0$ 时，

$$
 k_z(t,s)=H_z(t,s)-\frac1{z^2}.
 \tag{35.5}
$$

**证明。** 对固定 $s\in(0,1)$，$H_z(t,s)$ 在 $t<s$、$t>s$ 上分别满足 $(-\partial_t^2+z^2)H_z=0$，在 $s$ 处连续，且 $t=0,1$ 的导数均为零。其在 $s$ 处的右导数减左导数为

$$
 -\frac{\cosh(zs)\sinh(z(1-s))
         +\sinh(zs)\cosh(z(1-s))}{\sinh z}=-1.
$$

因此对连续 $f$，$v(t)=\int_0^1H_z(t,s)f(s)ds$ 满足 $-v''+z^2 v=f$、$v'(0)=v'(1)=0$。这个结论亦可把积分在 $s=t$ 拆开后直接求导两次，导数跳跃贡献恰为 $f$。解唯一：齐次方程乘 $v$ 积分并分部积分，得 $\int (v')^2+z^2v^2=0$，故零解。

取 $f=e_n$（$n\ge1$），唯一解为 $v=e_n/(n^2\pi^2+z^2)$；取常数 $f=1$，唯一解为 $v=1/z^2$。这是 $H_z$ 的全部正交基特征值，包含常数模式。另一方面 (35.3) 对同一非零模式具有相同特征值，却对常数模式为零。由完备基，两积分算子的差恰是常数投影乘 $1/z^2$，而常数投影核为一。连续核在算子等式下处处相等，得 (35.5)。证毕。

在 $z\downarrow0$ 时 $H_z$ 的常数模式发散，但减掉它后整个 $k_z$ 在 $[0,1]^2$ 上一致趋于 $k_0$，直接由 (35.3) 的一致可求和支配得到。故不应该把发散的完整常数模式误认为中心化路径存在无穷平移方差。

## 35.4　加权端点的 Gaussian 方差

原端距 $E=\sqrt Q(X(1)-X(0))$。由定理35.1和点值恢复，它在新概率下仍为中心 Gaussian 且空间坐标独立，其每个坐标的方差为

$$
 \begin{aligned}
 v_z
 &=Q\big(k_z(0,0)+k_z(1,1)-2k_z(0,1)\big)\\
 &=\frac{2Q(\cosh z-1)}{z\sinh z}
   =Q\,\frac{\tanh(z/2)}{z/2}.
 \end{aligned}
 \tag{35.6}
$$

第二式由 (35.4)–(35.5)，常数项完全约掉；最后使用双角恒等式。$z=0$ 的连续极限为 $Q$，与原端距分布一致。

这个结果也可完全独立地从上一章条件模型导出。原端距的密度正比于 $e^{-|u|^2/(2Q)}$。新概率下端距分布相对原密度再乘 $\mathbb E[e^{-\lambda G}\mid E=u]$。将 (34.7) 代入，所有与 $u$ 无关的因子可归一化，得到新密度正比于

$$
 \exp\left(-\frac{v\coth v}{2Q}|u|^2\right),
 \qquad v=z/2 .
$$

即中心 Gaussian，每坐标方差 $Q/(v\coth v)=Q\tanh v/v$，正是 (35.6)。由此还可通过对端距密度积分恢复归一化常数：

$$
 Z_\lambda=
 \left(\frac{\sinh v}{v}\right)^{-d}
 (v\coth v)^{-d/2}
 =\left(\frac{\sinh(2v)}{2v}\right)^{-d/2},
 \tag{35.7}
$$

最后等式来自 $2\sinh v\cosh v=\sinh(2v)$。它与原开链 (30.7) 相同。

## 35.5　联合 Fourier–Laplace 变换及矩关系

对 $k\in\mathbb R^d$，加权后的端距为中心 Gaussian、协方差 $v_z I_d$，所以由 (35.1) 的定义，

$$
 \begin{aligned}
 \mathbb E e^{-\lambda G+ik\cdot E}
 &=Z_\lambda\,\mathbb E_\lambda e^{ik\cdot E}\\
 &=\left(\frac{\sinh z}{z}\right)^{-d/2}
   \exp\left(-\frac{Q|k|^2}{2}
                    \frac{\tanh(z/2)}{z/2}\right).
 \end{aligned}
 \tag{35.8}
$$

这同时刻画了标量平方半径和向量端距的联合变换。若只知道两个量各自的边缘分布，则无法得到 (35.8) 中这种由同一个 $\lambda$ 改变端距 Fourier 指数的现象。

另一个实值变换对 $\mu\ge0$ 由 Gaussian 积分给出：

$$
 \mathbb E e^{-\lambda G-\mu|E|^2}
   =Z_\lambda(1+2\mu v_z)^{-d/2}.
 \tag{35.9}
$$

它使联合平方矩的核对简洁。展开 $\tanh v/v=1-v^2/3+O(v^4)$，$v^2=\lambda Q/2$，得 $\mathbb E_\lambda |E|^2=dv_z=dQ-d\lambda Q^2/6+O(\lambda^2)$。另一方面，对 (35.1) 分子分母在 $\lambda=0$ 取右导数，

$$
 \left.\frac{d}{d\lambda}\mathbb E_\lambda|E|^2\right|_{0+}
 =-\operatorname{Cov}(|E|^2,G).
$$

求导合法性来自 $G,|E|^2$ 均具有有限二阶矩（乘积一阶矩由 Cauchy–Schwarz 有限）；对正 $\lambda$ 使用差商 $|1-e^{-\lambda G}|/\lambda\le G$。因此协方差为 $dQ^2/6$，与 (34.11) 完全一致。

值得区别的是，(35.1) 是新的整体概率测度，按整个平方半径倾斜样本权重，并非简单把原路径的每个位置乘同一个确定性缩放因子。定理35.1 中不统一的方差比例已排除这种解释。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1　模式压缩比例。** 取 $z=\pi$，求第一、第二和第五 Neumann 模式在新概率下相对于原方差的比例。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2　Green 核的平均值。** 对 $z>0$，证明 $\int_0^1 H_z(t,s)ds=1/z^2$，并说明这与 $k_z$ 的中心化相容。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3　端点方差的独立级数。** 使用 (35.3) 直接读取 $X(1)-X(0)$，证明每坐标的端距方差为 $8Q\sum_{n\text{ 奇}}(n^2\pi^2+z^2)^{-1}$。利用第三十章的双曲级数公式将其化为 (35.6)。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4　加权归一化与端距平方。** 取 $d=2,Q=1,\lambda=2$，求 $Z_\lambda$、新测度下 $\mathbb E_\lambda|E|^2$ 和 $\operatorname{Var}_\lambda(|E|^2)$。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5　无法用同一个整体缩放因子。** 假设在某个固定 $\lambda>0$ 下，中心化路径的新概率分布等于原路径乘一个确定性常数 $c>0$ 的分布。对前两个模式的方差比较并导出矛盾。

</div>

[查看本章题解](SOLUTIONS.md#第三十五章)
