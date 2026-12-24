# 第十九章　体积不变的球形膜，张力会压住哪些热涨落

球形膜被鼓起一点时，若事后只要求平均径向位移为零，体积仍会在二阶悄悄变大。把这部分体积补偿算回去，张力分给每个球谐模的代价就不再是简单的面积展开。这里按精确固定的体积做一次缩放，再把所得二次能量看作有限个独立的热振子。这样能同一时间算清低阶外形的大小、以及很细的皱纹为何会积累额外面积。

## 19.1　体积约束会把面积的二次项改变

在参考半径 $R$ 的球上，固定光滑 $u$ 且 $\overline u=(4\pi)^{-1}\int u\,d\omega=0$，取
$$
F_\varepsilon(n)=R\,s_\varepsilon(1+\varepsilon u(n))n,\qquad
s_\varepsilon=\left[\frac1{4\pi}\int_{S^2}(1+\varepsilon u)^3\,d\omega\right]^{-1/3}. \tag{19.1}
$$
体积精确是 $4\pi R^3/3$，因为星形体积等于 $\tfrac13$ 乘径向长度立方的积分。设 $\sigma$ 是面积的张力系数，研究 $E_\sigma=E+\sigma A$；这是固定体积、给定张力的模型，不给面积另设硬约束。若用张力作面积的乘子，也须与真正固定面积的模型区分所允许的涨落。

**定理 19.1（体积约束的二次谱）。** 把一阶平移方向排除，令 $u$ 只含 $\ell\ge2$ 的实球谐模。记 $\lambda_\ell=\ell(\ell+1)$、$A_0=4\pi R^2$。有
$$
\begin{aligned}
A_\varepsilon-A_0
&=\frac{R^2\varepsilon^2}{2}\sum_{\ell\ge2,m}(\lambda_\ell-2)|u_{\ell m}|^2+O(\varepsilon^3),\\
E_\sigma(\Sigma_\varepsilon)-E_\sigma(S_R)
&=\frac{\varepsilon^2}{2}\sum_{\ell\ge2,m}
(\lambda_\ell-2)(\kappa\lambda_\ell+\sigma R^2)|u_{\ell m}|^2+O(\varepsilon^3).
\end{aligned} \tag{19.2}
$$

**证明。** 因 $\overline u=0$，有 $s_\varepsilon=1-\varepsilon^2\overline{u^2}+O(\varepsilon^3)$。记无量纲径向函数 $q=s_\varepsilon(1+\varepsilon u)$，其面积元为
$$
R^2 q^2\sqrt{1+|\nabla q|^2/q^2}\,d\omega .
$$
这是对两个切方向的度量 $R^2(q^2g+dq\otimes dq)$ 取行列式所得。展开后积分得二次差为
$$
R^2\varepsilon^2\int_{S^2}
\left(u^2-2\overline{u^2}+\tfrac12|\nabla u|^2\right)d\omega
=R^2\varepsilon^2\int_{S^2}\left(\tfrac12|\nabla u|^2-u^2\right)d\omega .
$$
用球谐分解得到第一式。弯曲能量在整个表面统一放大或缩小时精确不变，因为每个主曲率乘逆长度、面积乘长度平方；所以 $s_\varepsilon$ 不改[上一章](18_spherical_membrane_bending_and_shape_modes.md)的弯曲谱，加上 $\sigma$ 倍的面积增量即得第二式。这里删除 $\ell=1$ 只去掉一阶平移，体积的二阶常数补偿则来自 (19.1)，不能用同一个“去低频”操作替代。

若 $\sigma\ge0$，所有真正的形变模都有正二次代价。把 $\sigma$ 形式地延拓为负时，最先失去正二次系数的是 $\ell=2$，阈值 $\sigma R^2=-6\kappa$。二次项在阈值为零不能代替更高阶稳定性判断，阈值以下也不能把负二次型当作热平衡的 Gaussian 能量。

## 19.2　椭球模与细皱纹，留下的是不同的统计量

取一个有限截止 $L\ge2$，用 $w_{\ell m}$ 表示实际的无量纲小变形幅度，$\ell=2,\ldots,L$。将 (19.2) 的二次项作为近似能量，在温度 $T>0$ 给各系数 Lebesgue 密度正比于
$$
\exp\left[-\frac1{2k_{\mathrm B}T}\sum_{\ell,m}Q_\ell |w_{\ell m}|^2\right],
\qquad
Q_\ell=(\lambda_\ell-2)(\kappa\lambda_\ell+\sigma R^2).
$$
这描述的是有限模的**二次近似模型**；不把它外推成任意大的几何起伏，也不计算黏性耗散决定的时间相关。相关的小起伏物理背景可参阅 [Milner 与 Safran 的球形滴与膜研究](https://journals.aps.org/pra/abstract/10.1103/PhysRevA.36.4371)。

**命题 19.2（粗糙度有限，面积修正对数增长）。** 若各 $Q_\ell>0$ 且 $\kappa,\sigma,R,T$ 固定，独立实模的方差是 $k_{\mathrm B}T/Q_\ell$。当 $L\to\infty$ 时，径向无量纲方差的球面平均趋向有限值，而二次面积修正的期望为
$$
\mathbb E\,\Delta A^{(2)}
=\frac{k_{\mathrm B}T R^2}{2}\sum_{\ell=2}^L
 \frac{2\ell+1}{\kappa\lambda_\ell+\sigma R^2}
=\frac{k_{\mathrm B}T R^2}{\kappa}\log L+O(1). \tag{19.3}
$$

**证明。** 指数按实坐标分解成独立的一维 Gaussian，方差直接读出。球面 $L^2$ 正交给均方高度的球面平均
$$
\frac{k_{\mathrm B}T}{4\pi}\sum_{\ell=2}^L\frac{2\ell+1}{Q_\ell}.
$$
其高阶项按 $\ell^{-3}$ 衰减，所以总和收敛。面积的二次式则给每个方差乘 $R^2(\lambda_\ell-2)/2$，抵消 $Q_\ell$ 中的这一因子，剩下 (19.3) 第一式。由
$$
\frac{2\ell+1}{\kappa\lambda_\ell+\sigma R^2}
=\frac1\kappa\left(\frac1\ell+\frac1{\ell+1}\right)+O(\ell^{-3})
$$
得对数项与有限余量。同一个高度图在分辨率提高后，均方高度可以很稳定，而从局部斜率推得的面积却还在增长。此结论只论二次谱的期望；真实薄膜需在材料或观测允许的尺度处截断，不能据此宣称实际面积无穷大。

## 习题

<div data-mb-exercise="ch19-ex01">

**习题 19.1。** 取 $\int_{S^2}Y_{2,0}^2\,d\omega=1$、$u=aY_{2,0}$。直接求精确体积缩放 $s_\varepsilon$ 的二阶项、面积差的二阶项，以及由此给出的张力代价。

</div>

<div data-mb-exercise="ch19-ex02">

**习题 19.2。** 令 $\sigma$ 可取负值。给出所有 $\ell\ge2$ 模具有严格正二次系数的充要条件，指出等号时变平的模及其重数。为什么仅凭二次式无法决定在等号处是否有非线性失稳？

</div>

<div data-mb-exercise="ch19-ex03">

**习题 19.3。** 当 $\sigma=0$ 时，求 $\ell=2$ 与 $\ell=3$ 的单模方差之比；再求把同一阶的全部实模平方平均贡献相加后的比。解释为何两种比不一样。

</div>

<div data-mb-exercise="ch19-ex04">

**习题 19.4。** 当 $\sigma=0$，把 (19.3) 的有限和写成两个调和数与一个常数之差，并据此核对对数系数。

</div>

<div data-mb-exercise="ch19-ex05">

**习题 19.5。** 证明在有限截止 $L$ 的各向同性模型里，任意给定方向 $n\in S^2$ 的无量纲高度方差都等于正文所算的球面平均方差。可以利用旋转在每一阶实球谐空间上保持正交内积；不需要先引用球谐加法公式。

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
