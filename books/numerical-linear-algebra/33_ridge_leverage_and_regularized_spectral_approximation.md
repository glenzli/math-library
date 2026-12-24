# 第三十三章　正则化后还有多少重要方向：岭杠杆分数

上一章的杠杆分数不考虑方向上的奇异值大小。在不加正则的最小二乘问题里，一个非常小却非零的奇异值也对应一个需要完整保持的方向。这是准确的，但当我们明确引入岭正则化以后，如果若干奇异值远小于正则化尺度，它们在新目标函数的二次型中就不再占主要地位。能否改用与正则化尺度相关的抽样权重，少抽一些实际贡献很弱的行？本章把正则化目标的 Hessian 当作测量误差的尺度，讨论该尺度对应的谱集中、有效维数，以及在保留完整右端项时正则化解的稳定性。这里保持的是正则化后的矩阵，而不是强行保持原矩阵所有近乎零的奇异方向。

## 33.1 把正则化矩阵作为归一化尺度

令 $A\in\mathbb R^{m\times n}$，第 $i$ 行为 $a_i^T$。给定 $\lambda>0$，令

$$
 H=A^TA+\lambda I_n,\qquad
 v_i=H^{-1/2}a_i,\qquad
 B=\sum_i v_iv_i^T=H^{-1/2}A^TAH^{-1/2}.
$$
矩阵 $H$ 严格正定，$0\preceq B\preceq I_n$。定义岭杠杆分数 $\tau_i(\lambda)=\|v_i\|_2^2$ 与有效维数 $d_\lambda=\operatorname{tr}B$。

**命题 33.1（岭分数的谱解释）。** 若 $A$ 的正奇异值为 $\sigma_1,\ldots,\sigma_d$，则
$$
 d_\lambda=\sum_{j=1}^d\frac{\sigma_j^2}{\sigma_j^2+\lambda}.
$$
每个 $\tau_i(\lambda)$ 随 $\lambda$ 增大单调不增，不超过第 32 章的不加正则杠杆分数。当 $\lambda\downarrow0$ 时，岭分数趋于原杠杆分数，而当 $\lambda\to\infty$ 时均趋于零。

**证明。** 取薄奇异值分解 $A=U\Sigma V^T$，并将 $V$ 的列补成正交基。在这组基底中，$H$ 沿对应的奇异方向的特征值是 $\sigma_j^2+\lambda$，在其余方向是 $\lambda$，而 $A^TA$ 在对应的奇异方向特征值是 $\sigma_j^2$。因此 $B$ 的非零特征值是 $\sigma_j^2/(\sigma_j^2+\lambda)$。同一分解还给
$$
 \tau_i(\lambda)=\sum_{j=1}^d
           U_{ij}^2\frac{\sigma_j^2}{\sigma_j^2+\lambda}.
$$
每个权重在零和一之间，随 $\lambda$ 单调下降，端点极限分别为一和零。逐项应用这些性质即可。

因此有效维数未必是整数。比如 $\sigma=(10,1,0.1)$ 且 $\lambda=1$ 时，前后两个过滤因子相加为一，中间一个为 $1/2$，故 $d_\lambda=3/2$，虽然原矩阵的秩为三。

## 33.2 一次抽样的误差仍然可以精确计算

若 $A=0$，不必抽样。本节以下假定 $A\ne0$，于是 $d_\lambda>0$。选概率 $p_i$，对每个 $\tau_i>0$ 有 $p_i>0$。使用上章相同的抽行矩阵 $S$，定义

$$
 \widehat H=A^TS^TSA+\lambda I_n,\qquad
 \widehat B=H^{-1/2}A^TS^TSAH^{-1/2}
       =\frac1s\sum_{j=1}^s Y_j,\qquad
 Y_j=\frac{v_{i_j}v_{i_j}^T}{p_{i_j}} .
$$
显然 $\mathbb E\widehat B=B$。关键是
$$
 H^{-1/2}(\widehat H-H)H^{-1/2}=\widehat B-B.
$$

**命题 33.2（相对于正则化尺度的均方误差）。** 有
$$
 \mathbb E\|\widehat B-B\|_F^2
 =\frac1s\left(\sum_{i:p_i>0}\frac{\tau_i(\lambda)^2}{p_i}
                  -\operatorname{tr}B^2\right).
$$
最小值由 $p_i=\tau_i(\lambda)/d_\lambda$ 达到，此时为 $(d_\lambda^2-\operatorname{tr}B^2)/s$。

**证明。** 将 $Y_j-B$ 展开为独立的均值为零的矩阵，各不同抽样项的 Frobenius 内积期望消失。单次波动的期望为 $\mathbb E\operatorname{tr}Y_j^2-\operatorname{tr}B^2$，而秩一性质给 $\operatorname{tr}Y_j^2=\tau_{i_j}^2/p_{i_j}^2$。因此得到精确式。最优分布仍由 Cauchy–Schwarz 不等式得到，因为 $\sum\tau_i=d_\lambda$。这一次被优化的误差是在 $H$ 尺度下的误差，而不是原坐标里的未经归一化的 Gram 误差。

## 33.3 岭归一化下的谱集中

令 $R=\max_{i:p_i>0}\tau_i/p_i$，则 $R\ge d_\lambda$，精确岭杠杆抽样下取等。若 $p_i\ge\beta\tau_i/d_\lambda$，则 $R\le d_\lambda/\beta$。

**定理 33.3（正则化谱逼近）。** 对 $0<\varepsilon<1$，有
$$
 \mathbb P\bigl(\|\widehat B-B\|_2\ge\varepsilon\bigr)
 \le 2n\exp\left(-\frac{s\varepsilon^2}{2R(1+\varepsilon/3)}\right).
$$
因此只要 $s\ge(8R/(3\varepsilon^2))\log(2n/\delta)$，便以至少 $1-\delta$ 的概率得到
$$
 (1-\varepsilon)H\preceq\widehat H\preceq(1+\varepsilon)H.
$$

**证明。** 令 $Z_j=Y_j-B$。由于 $0\preceq Y_j\preceq RI_n$ 且 $0\preceq B\preceq RI_n$（后者来自 $B=\mathbb EY_j$），所以 $\|Z_j\|_2\le R$。利用均值为零和 $Y_j^2\preceq RY_j$，有
$$
 \mathbb E Z_j^2=\mathbb E Y_j^2-B^2
 \preceq RB\preceq RI_n.
$$
对 $|x|\le R$、$0<\theta<3/R$，从指数级数及 $k!\ge2\cdot3^{k-2}$（$k\ge2$）得
$$
 e^{\theta x}\le1+\theta x+
                  \frac{\theta^2 x^2}{2(1-\theta R/3)}.
$$
用谱分解作用于 $Z_j$ 或 $-Z_j$、再取期望，得到
$$
 \mathbb E e^{\pm\theta Z_j}
 \preceq \exp\left(\frac{R\theta^2}{2(1-\theta R/3)}\right) I_n .
$$
和定理 32.3 的证明一样，使用 Golden–Thompson 迹不等式，按独立随机矩阵逐项取期望即可控制和的迹指数。Markov 不等式给
$$
 \mathbb P\left(\lambda_{\max}\left(\pm\sum_j Z_j\right)\ge s\varepsilon\right)
 \le n\exp\left(-s\theta\varepsilon+
         \frac{sR\theta^2}{2(1-\theta R/3)}\right).
$$
代入 $\theta=\varepsilon/(R(1+\varepsilon/3))$，该参数满足所需的范围，指数化简为 $-s\varepsilon^2/(2R(1+\varepsilon/3))$。对正负两尾取并集则给谱概率界。因为 $1+\varepsilon/3\le4/3$，第二个样本条件足以使失败概率不超过 $\delta$。最后把 $-\varepsilon I_n\preceq\widehat B-B\preceq\varepsilon I_n$ 作 $H^{1/2}$ 合同变换，得到所需的二次型夹逼。

该结论甚至允许 $\widehat H$ 的数据项秩低于原矩阵的秩。原因是正则项本来已经控制弱数据方向。样本公式中的 $n$ 可以通过投影到矩阵的行空间而替换成 $d$：每个 $Z_j$ 在该空间的正交补上恰为零，因此只需要在该空间使用上面的迹指数论证。本节并未声称可以进一步把前置因子也直接替换为非整数的 $d_\lambda$，更精细的有效秩矩阵集中需采用不同的迹估计。

## 33.4 这样的谱界怎样控制正则化解

设实际要解的问题为
$$
 J(x)=\|Ax-b\|_2^2+\lambda\|x\|_2^2.
$$
唯一极小点 $x_\lambda=H^{-1}c$，其中 $c=A^Tb$。暂时保留完整的右端项，并解 $\widehat H\widehat x=c$。这样做可以把只由二次型逼近引起的误差，与另外的右端项抽样误差隔离。记 $\|y\|_H=\sqrt{y^THy}$。

**定理 33.4（精确右端项下的解与目标函数误差）。** 若正则化谱逼近条件以 $0<\varepsilon<1$ 成立，则
$$
 \|\widehat x-x_\lambda\|_H
 \le\frac{\varepsilon}{1-\varepsilon}\|x_\lambda\|_H,
 \qquad
 J(\widehat x)-J(x_\lambda)=\|\widehat x-x_\lambda\|_H^2.
$$
若同时改用近似右端项 $\widehat c$，且 $\widehat H\widehat x=\widehat c$，则
$$
 \|\widehat x-x_\lambda\|_H
 \le\frac{\varepsilon\|x_\lambda\|_H+
              \|\widehat c-c\|_{H^{-1}}}{1-\varepsilon}.
$$

**证明。** 写 $\widehat H=H^{1/2}(I+E)H^{1/2}$，其中 $E=\widehat B-B$ 对称且 $\|E\|_2\le\varepsilon$。令 $z=H^{1/2}x_\lambda$、$\widehat z=H^{1/2}\widehat x$。由方程相减，
$$
 (I+E)(\widehat z-z)=-Ez+H^{-1/2}(\widehat c-c).
$$
所有 $I+E$ 的特征值均至少为 $1-\varepsilon$，其逆的算子范数至多为 $1/(1-\varepsilon)$，故直接得到两个误差界（精确右端项就是第二项为零）。再将原函数写成 $J(x)=x^THx-2c^Tx+\|b\|_2^2$，利用 $Hx_\lambda=c$ 配方，即得目标函数误差恒等式。

尤其要留意，令 $\widehat c=A^TS^TSb$ 是另一种算法，若想用同样精度证明整体目标函数逼近，还需要控制右端项所产生的扰动。这可以借助额外的增广空间抽样或误差估计，不应把 Hessian 的谱界自动当成整个目标函数的保证。

进一步阅读：Joel A. Tropp 的[矩阵集中不等式](https://tropp.caltech.edu/books/Tro14-Introduction-Matrix-FnTML-rev.pdf)第 6 章讨论矩阵 Bernstein 界；McCurdy, [Ridge Regression and Provable Deterministic Ridge Leverage Score Sampling](https://arxiv.org/abs/1803.06010) 讨论岭杠杆分数与正则化、采样问题的更广泛联系。本章的有放回加权抽行算法及其证明不依赖后者的确定性采样定理。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　三种奇异值尺度。** 令 $A=\operatorname{diag}(3,1,0)$、$\lambda=1$。计算每行的岭杠杆分数、有效维数和精确抽样概率，并比较其与无正则杠杆概率的差别。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　正则化尺度下的精确方差。** 仍取上题矩阵，计算 $\operatorname{tr}B^2$；求精确岭杠杆抽样下的均方 Frobenius 误差。证明在秩为一时精确岭杠杆抽样的方差为零。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　不需要保住每个小奇异方向。** 取 $A=\operatorname{diag}(10,0.1)$ 和 $\lambda=1$，令抽样所得 Gram 数据项正好等于 $\operatorname{diag}(100,0)$。计算正则化相对谱误差；比较无正则的相对长度误差。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　解误差界能达到吗？** 在标量问题 $H=h>0$、$\widehat H=(1-\varepsilon)h$、$c\ne0$ 的情况下，求两个解并验证定理 33.4 的精确右端项误差界取等。若 $H$ 来自 $A^TA+\lambda$，怎样选择较小的抽样 Gram 项使这个例子与正则化相容？

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　近似权重与抽样预算。** 已知一个秩为 $d=100$ 的矩阵在给定正则化尺度下有 $d_\lambda=10$，且有带 $\beta=1/2$ 的分数下界概率。采用定理 33.3 的行空间版本，在 $\varepsilon=1/4$、$\delta=0.01$ 时给出充分样本量；比较相同参数下用无正则杠杆抽样的定理 32.3 充分样本量。说明两者的目标是否相同。

</div>

[本章习题解答](SOLUTIONS.md#第三十三章)
