# 第十章　高斯读数平方后，哪几个方向控制尾部

取同一组高斯测量，沿不同方向量出读数，再把平方加权相加。若权重很均匀，许多小方向的波动能互相平衡；若某一个方向特别重，一次远离平均的读数就可能由它独自造成。两种情况甚至可以有同一个方差，但远尾并不在同一个尺度上。平方读数不满足第七章用过的全局 Lipschitz 假设。本章先把二次型旋转到主轴上，用一维正态积分找出精确指数矩，再从中读出平方和与单个最大权重各管什么。

## 10.1 沿主轴上称量

令 $G\sim N(0,I_d)$、$A=A^{\mathsf T}$ 为实对称矩阵，考虑
$$
Q=G^{\mathsf T}AG-\operatorname{tr}A,\qquad
F=\|A\|_{\mathrm F},\qquad M=\|A\|_{\mathrm{op}}.
$$
其中 $F^2$ 为矩阵元素的平方和，$M$ 是算子范数。若 $\lambda_j$ 是特征值，则 $F^2=\sum_j\lambda_j^2$、$M=\max_j|\lambda_j|$。权重不一定非负。

**命题 10.1（精确指数矩）。** $Q$ 的期望为零，方差为 $2F^2$。对所有满足 $1-2\theta\lambda_j>0$ 的实 $\theta$，
$$
\log\mathbb E e^{\theta Q}
=\frac12\sum_{j=1}^d\big[-\log(1-2\theta\lambda_j)-2\theta\lambda_j\big].
\tag{10.1}
$$
若至少一个正态积分不满足该严格条件，指数矩发散。

**证明。** 对角化 $A=U\mathrm{diag}(\lambda_j)U^{\mathsf T}$，旋转后的 $U^{\mathsf T}G$ 仍为标准高斯向量，其坐标是独立的 $Z_j\sim N(0,1)$。于是 $Q$ 与 $\sum_j\lambda_j(Z_j^2-1)$ 同分布，方差为 $\sum_j\lambda_j^2\,\operatorname{Var}(Z_j^2)=2F^2$。在第 $j$ 个一维正态积分中，平方项的指数系数变为 $-\frac12(1-2\theta\lambda_j)$；为负时，积分归一化给因子 $(1-2\theta\lambda_j)^{-1/2}$，并要乘居中的 $e^{-\theta\lambda_j}$。系数为零或为正时，该积分为无穷。把各独立因子相乘即得式（10.1）。 $\square$

## 10.2 小到中等偏差看平方和，很远的偏差看最大权重

**定理 10.2（高斯二次型的双尺度尾界）。** 对 $x>0$，
$$
\Pr\!\left(|Q|>2F\sqrt{x}+2Mx\right)\le 2e^{-x}.
\tag{10.2}
$$
若 $A$ 半正定，则下尾还满足
$$
\Pr\!\left(Q<-2F\sqrt{x}\right)\le e^{-x}.
\tag{10.3}
$$

**证明。** $A=0$ 时事件为空，下设 $F>0$。对 $|z|<1$，
$$
-\log(1-z)-z=\sum_{k\ge2}z^k/k
\le \frac{z^2}{2(1-|z|)}.
$$
以 $z=2\theta\lambda_j$ 代入式（10.1），得到
$$
\log\mathbb E e^{\theta Q}
\le\frac{\theta^2 F^2}{1-2|\theta|M},
\qquad 2|\theta|M<1.
\tag{10.4}
$$
在上尾的 Chernoff 界中取 $\theta=\sqrt{x}/(F+2M\sqrt{x})$，便有 $\theta(2F\sqrt x+2Mx)-\theta^2F^2/(1-2\theta M)=x$。对 $-Q$ 用相同界，再加总，得式（10.2）。

若全部 $\lambda_j\ge0$，负向指数不受上述有限半径的限制。对 $u\ge0$，$u-\log(1+u)=\int_0^u t/(1+t)\,dt\le u^2/2$。以 $u=2\theta\lambda_j$ 代入负参数的式（10.1），得到 $\log\mathbb E e^{-\theta Q}\le\theta^2F^2$，对所有 $\theta\ge0$ 成立。取 $\theta=\sqrt x/F$ 得式（10.3）。正半定时 $\mathrm{tr} A+Q$ 非负；若 $A$ 不定，不能直接使用这个单侧加强。 $\square$

例如 $A$ 是秩 $r$ 的正交投影，$G^{\mathsf T}AG$ 是 $r$ 个独立高斯平方之和。式（10.2）的误差为 $2\sqrt{rx}+2x$，当要求的是相对误差时，除以均值 $r$ 即得 $2\sqrt{x/r}+2x/r$。这里真正的维数是被观察到的子空间秩，而不是旁边还有多少未参与的坐标。秩投影与任意实对称二次型用的是同一份谱坐标账本；经典的加权卡方尾估计参见 [Laurent 与 Massart，第 4.1 节](https://doi.org/10.1214/aos/1015957395)。

## 10.3 看错协方差会看错二次权重

若 $Y\sim N(0,\Sigma)$，其中 $\Sigma$ 半正定且可以奇异，则 $Y$ 与 $\Sigma^{1/2}G$ 同分布。此时应对 $B=\Sigma^{1/2}A\Sigma^{1/2}$ 使用上述结论，中心为 $\operatorname{tr}(\Sigma A)$。例如，若两路读数近乎共线，虽然 $A$ 给它们相同的权重，$B$ 也可能有一个远大于其它的特征值。由单路的边际方差不能确定联合平方和的尾部。

## 习题

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 令 $A=\operatorname{diag}(2,-1,0)$。求 $Q$ 的方差、指数矩的完整有限区间及函数表达式，再把式（10.2）写成该例的数值界。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** $P$ 是秩 $r\ge1$ 的正交投影。写出 $G^{\mathsf T}PG$ 的分布。给定 $x>0$，写出它的上、下尾各以 $e^{-x}$ 控制的相对误差阈值。若输入改为独立等概率符号，取投影为前 $r$ 坐标的投影，还会分布相同吗？

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 设 $G,H$ 是独立的各维标准高斯向量，$C$ 为尺寸相配的实矩阵。把 $G^{\mathsf T}CH$ 写成合并向量的二次型，求方差并给出尾界。请核对块矩阵中的 $1/2$，避免重复计数。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 在 $\mathbb R^r$ 中对比 $A_1=\operatorname{diag}(1,0,\ldots,0)$ 与 $A_2=I_r/\sqrt r$。两者居中后的方差是否相等？给出相同置信水平的阈值，并求 $A_2$ 的平方根项与线性项何时相等。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 令 $Y\sim N(0,\operatorname{diag}(4,1))$、$A_{12}=A_{21}=1/2$，其余为零。求 $Y^{\mathsf T}AY$ 的中心、方差与式（10.2）的阈值；用独立坐标的积复核方差。

</div>
