# 第三十章　保留配对结构的高斯乘子校准

同一个观测参加许多配对，不能给每一对都独立发一个新权重。这样做虽然容易打散相关，却也会消去退化 U 统计量极限里最重要的平方结构。本章给每条原始观测分配一个独立高斯乘子，再令一对观测的权重等于二者的乘积。给定样本时，输出就是一个可模拟的二次型；它有精确的条件方差，并且不必事先知道总体核的谱权重。

## 30.1　每个观测领一个权重，每对用两个权重相乘

沿用[第二十九章](29_canonical_u_statistics_hilbert_schmidt_limit.md)的假设，即 $h$ 是 $L^2(P\otimes P)$ 中的对称二阶典范核，$X_i$ 独立服从 $P$。另取与样本独立的标准高斯乘子 $\xi_1,\ldots,\xi_n$，定义
$$
T_n^*(h)=\frac{2}{n-1}\sum_{i<j}\xi_i\xi_j h(X_i,X_j).
\tag{30.1}
$$
记 $\mathbb E_\xi,\operatorname{Var}_\xi$ 表示固定样本后的均值与方差。每对乘子的乘积均值为零，不同两对（哪怕共享一个观测）的乘积内积为零，所以
$$
\mathbb E_\xi T_n^*(h)=0,\qquad
\operatorname{Var}_\xi(T_n^*(h))=\frac{4}{(n-1)^2}\sum_{i<j}h(X_i,X_j)^2.
\tag{30.2}
$$
这只说正交，并非独立；同一乘子仍连着多个配对。令 $H$ 的对角线为零，非对角元 $H_{ij}=h(X_i,X_j)$。则 $T_n^*(h)=\xi^\top H\xi/(n-1)$。在固定样本后，标准高斯的正交不变性给
$$
\mathcal L_\xi(T_n^*(h))=\mathcal L\left(\sum_{j=1}^n b_j(Z_j^2-1)\right),
\qquad b_j=\lambda_j(H/(n-1)).
\tag{30.3}
$$
这里用到 $\sum_j b_j=0$；式中 $b_j$ 是数据矩阵的特征值，不是总体谱。这给出先对角化或直接重复抽 $\xi$ 的两种计算方法。

## 30.2　条件分布怎样跟随原来的谱极限

**定理 30.1（高斯乘子的一致校准）。** 当 $n\to\infty$ 时，$T_n^*(h)$ 的条件分布依概率弱收敛到 (29.4) 的 $L$ 分布。准确地说，条件分布和该极限分布的有界 Lipschitz 距离依概率趋于零。该距离对绝对值和 Lipschitz 常数都至多一的函数取期望差的上确界。

**证明。** 先对有限秩 $h_J$，记
$$
V_{\ell,n}=\frac1{\sqrt n}\sum_i\xi_i g_\ell(X_i),\qquad
A_{\ell,n}=\frac1n\sum_i\xi_i^2g_\ell(X_i)^2.
$$
由去掉自配对的乘法恒等式，$T_n^*(h_J)=\frac n{n-1}\sum_{\ell\le J}\lambda_\ell(V_{\ell,n}^2-A_{\ell,n})$。给定样本，$V_n$ 为中心高斯，协方差矩阵 $C_n$ 的元素为 $n^{-1}\sum_i g_\ell(X_i)g_k(X_i)$，由大数律趋于单位阵。其平方项可与同一标准向量 $Z$ 的平方耦合成 $V_n=C_n^{1/2}Z$。固定 $J$ 时，$C_n^{1/2}$ 趋于单位阵；由矩阵差的范数乘 $\mathbb E\|Z\|^2$，可知这一耦合下加权平方和的条件平均绝对误差趋零。

对角扣项不能不经检查就换成常数。$\mathbb E_\xi A_{\ell,n}=n^{-1}\sum_i g_\ell(X_i)^2\to1$，而
$$
\operatorname{Var}_\xi(A_{\ell,n})=\frac2{n^2}\sum_i g_\ell(X_i)^4
\le 2\left(\frac{\max_i g_\ell(X_i)^2}{n}\right)
      \left(\frac1n\sum_i g_\ell(X_i)^2\right).
$$
只需 $g_\ell^2$ 可积：对 $Y=g_\ell(X)^2$，有 $t\mathbb P(Y>t)\le\mathbb E[Y\mathbf1\{Y>t\}]\to0$，联合界使 $\max_i g_\ell(X_i)^2/n\to0$ 依概率。右侧因而趋零依概率。由 Cauchy–Schwarz，$A_{\ell,n}$ 替换为一的条件平均绝对误差也趋零，不必假设 $\mathbb E g_\ell(X)^4<\infty$。把两个比较相加（以及趋一的 $n/(n-1)$），得到固定 $J$ 的条件有界 Lipschitz 收敛。

对余核 $r_J=h-h_J$，由 (30.2) 得 $\mathbb E\mathbb E_\xi |T_n^*(r_J)|^2=\frac{2n}{n-1}\|r_J\|_2^2\le4\|r_J\|_2^2$。用同一组乘子耦合 $h$ 和 $h_J$ 的统计量；条件期望差的上确界至多 $(\mathbb E_\xi |T_n^*(r_J)|^2)^{1/2}$，它超过 $s>0$ 的概率至多 $4\|r_J\|_2^2/s^2$。同时 $L_J$ 与 $L$ 也可用同一组正态耦合，误差由谱尾平方和统一控制。先在固定 $J$ 下令 $n\to\infty$，再令 $J\to\infty$，即可合并三项误差。

该定理要求所代入的核本来就是典范核。如果它只是从数据估出来后近似中心化，应另行验证代入引入的误差；不能靠给输出减去观测 U 统计量来自动满足 (29.1)。

## 30.3　一个不能靠普通居中重抽掩盖的例子

令 $X_i$ 是独立等概率的 $\pm1$，$h(x,y)=xy$，故原极限是 $Z^2-1$。从经验分布重新独立抽 $n$ 个 $X_i^*$，令 $M_n=\sqrt n\,\overline X$、$W_n^*=\sqrt n(\overline X^*-\overline X)$。直接计算两份 U 统计量的差：
$$
n[U_n^*(h)-U_n(h)]=\frac n{n-1}\big[(W_n^*)^2+2M_nW_n^*\big].
\tag{30.4}
$$
固定样本后，重抽的单个中心化读数有方差 $1-\overline X^2$ 且绝对值不超过二。因此它的特征函数在频率 $t/\sqrt n$ 展开为 $1-t^2(1-\overline X^2)/(2n)+O_t(n^{-3/2})$；乘 $n$ 次并用 $\overline X\to0$，$W_n^*$ 的条件分布弱收敛于标准正态，几乎处处成立。难处不在这个中心化均值，而在 (30.4) 仍携带不能忽略的随机交叉项。

具体而言，$M_n\in[2,3]$ 的概率趋于一个正数。在该事件上，当 $W_n^*\in[-1,-1/2]$ 时 (30.4) 至多为 $-7/4$，而这段 $W_n^*$ 的条件概率趋于一个正数。以有界 Lipschitz 函数 $x\mapsto\min(1,(-1-x)_+)$ 比较，目标分布 $Z^2-1$ 的期望为零，重抽分布的期望却在概率不消失的一组样本上有正下界。这排除了普通居中重抽的一致性。它并不排除对核另作经验中心化后的自助法，也不否认在一阶非退化问题中普通重抽的用途。

## 习题

<div data-mb-exercise="ch30-ex01">

$n=2$，固定样本的唯一配对值是 $h(X_1,X_2)=a$。直接计算乘子方差，再用两个特征值重算条件分布。

</div>

<div data-mb-exercise="ch30-ex02">

若把所有独立乘子改成同一个标准高斯 $\xi$，写出新统计量和它的条件均值，指出它为什么不能满足 (30.2)。

</div>

<div data-mb-exercise="ch30-ex03">

在二点反例中计算对重抽的条件期望 $\mathbb E_*[n(U_n^*-U_n)]$。为什么仅仅发现条件均值不为零，还不足以排除弱收敛？

</div>

<div data-mb-exercise="ch30-ex04">

取均值为零、标准化到方差一的对称变量 $g(X)$，其绝对值幂尾指数为三。说明为何定理对 $h(x,y)=g(x)g(y)$ 仍适用，即使四阶矩发散，并给极限律。

</div>

<div data-mb-exercise="ch30-ex05">

在 $h(x,y)=xy$ 的二点模型中固定 $n=3$、样本为 $(1,1,-1)$。求条件二次型的谱、方差，并说明其条件分布是否有原子。

</div>

## 延伸阅读

[Dehling 与 Mikosch，《Random Quadratic Forms and the Bootstrap for U-Statistics》](https://doi.org/10.1006/jmva.1994.1069) 研究独立加权随机二次型的自助分布。本章用高斯权重、固定二阶典范核和平方尾截断给出一个可单独复核的版本。
