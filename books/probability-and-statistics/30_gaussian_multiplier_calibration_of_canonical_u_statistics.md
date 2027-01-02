# 第三十章　二阶退化 U 统计量的高斯乘子校准

二阶退化 U 统计量中，不同配对的核值可能共享原始观测。若对每个配对分别施加独立权重，一般无法保持二阶谱极限所反映的结构。本章为每个原始观测引入一个独立标准高斯乘子，以对应乘子的乘积作为配对权重。由此所得的条件随机二次型具有精确方差公式，并在未知总体谱权重时仍可用于渐近分布校准。

## 30.1　二阶核的高斯乘子统计量

沿用[第二十九章](29_canonical_u_statistics_hilbert_schmidt_limit.md)的假设，即 $h$ 是 $L^2(P\otimes P)$ 中的对称二阶典范核，$X_i$ 独立服从 $P$。另取与样本独立的标准高斯乘子 $\xi_1,\ldots,\xi_n$，定义
$$
T_n^*(h)=\frac{2}{n-1}\sum_{i<j}\xi_i\xi_j h(X_i,X_j).
\tag{30.1}
$$
记 $\mathbb E_\xi,\operatorname{Var}_\xi$ 表示给定原样本后的条件期望与条件方差。各配对乘子的乘积的条件期望均为零，不同配对的乘积即使共享一个观测也在条件平方可积空间内正交，因而
$$
\mathbb E_\xi T_n^*(h)=0,\qquad
\operatorname{Var}_\xi(T_n^*(h))=\frac{4}{(n-1)^2}\sum_{i<j}h(X_i,X_j)^2.
\tag{30.2}
$$
不同配对的乘积相互正交，但不一定独立，因为配对可能共享乘子。令 $H$ 的对角线为零，非对角元 $H_{ij}=h(X_i,X_j)$。则 $T_n^*(h)=\xi^\top H\xi/(n-1)$。在固定样本后，标准高斯的正交不变性给
$$
\mathcal L_\xi(T_n^*(h))=\mathcal L\left(\sum_{j=1}^n b_j(Z_j^2-1)\right),
\qquad b_j=\lambda_j(H/(n-1)).
\tag{30.3}
$$
这里用到 $\sum_j b_j=0$；式中 $b_j$ 是由观测样本决定的矩阵特征值，不是总体核算子的特征值。可通过矩阵谱分解计算条件分布，亦可重复独立生成 $\xi$ 进行条件模拟。

## 30.2　条件分布的渐近校准

**定理 30.1（高斯乘子的一致校准）。** 当 $n\to\infty$ 时，$T_n^*(h)$ 的条件分布依概率弱收敛到 (29.4) 的 $L$ 分布。准确地说，条件分布和该极限分布的有界 Lipschitz 距离依概率趋于零。该距离对绝对值和 Lipschitz 常数都至多一的函数取期望差的上确界。

**证明。** 先对有限秩 $h_J$，记
$$
V_{\ell,n}=\frac1{\sqrt n}\sum_i\xi_i g_\ell(X_i),\qquad
A_{\ell,n}=\frac1n\sum_i\xi_i^2g_\ell(X_i)^2.
$$
由去除自配对项的乘积展开式，$T_n^*(h_J)=\frac n{n-1}\sum_{\ell\le J}\lambda_\ell(V_{\ell,n}^2-A_{\ell,n})$。给定原样本，$V_n$ 为零均值高斯向量，协方差矩阵 $C_n$ 的元素为 $n^{-1}\sum_i g_\ell(X_i)g_k(X_i)$，各元素的乘积变量由 Cauchy–Schwarz 不等式知可积，故由第四十六章的强大数定律，协方差矩阵几乎处处趋于单位矩阵。可利用同一标准高斯向量 $Z$ 构造耦合 $V_n=C_n^{1/2}Z$。固定 $J$ 时，$C_n^{1/2}$ 趋于单位矩阵（由有限维谱定理及 $|\sqrt a-1|\le |a-1|$ 对 $a\ge0$ 成立）。令 $\Lambda_J=\operatorname{diag}(\lambda_1,\ldots,\lambda_J)$，则耦合下加权平方和之差的绝对值至多为 $\|C_n^{1/2}\Lambda_J C_n^{1/2}-\Lambda_J\|_{\mathrm{op}}\|Z\|^2$。矩阵范数因子趋零，而 $\mathbb E\|Z\|^2$ 有限，故该条件平均绝对误差趋于零。

以下证明去除自配对所产生的对角修正项可由常数近似。$\mathbb E_\xi A_{\ell,n}=n^{-1}\sum_i g_\ell(X_i)^2\to1$，而
$$
\operatorname{Var}_\xi(A_{\ell,n})=\frac2{n^2}\sum_i g_\ell(X_i)^4
\le 2\left(\frac{\max_i g_\ell(X_i)^2}{n}\right)
      \left(\frac1n\sum_i g_\ell(X_i)^2\right).
$$
只需 $g_\ell^2$ 可积：对 $Y=g_\ell(X)^2$，有 $t\mathbb P(Y>t)\le\mathbb E[Y\mathbf1\{Y>t\}]\to0$，联合界使 $\max_i g_\ell(X_i)^2/n\to0$ 依概率。右侧因而趋零依概率。由 Cauchy–Schwarz，$A_{\ell,n}$ 替换为一的条件平均绝对误差也趋零，不必假设 $\mathbb E g_\ell(X)^4<\infty$。把两个比较相加（以及趋一的 $n/(n-1)$），得到固定 $J$ 的条件有界 Lipschitz 收敛。

对余核 $r_J=h-h_J$，由 (30.2) 得 $\mathbb E\mathbb E_\xi |T_n^*(r_J)|^2=\frac{2n}{n-1}\|r_J\|_2^2\le4\|r_J\|_2^2$。利用同一组乘子耦合 $h$ 和 $h_J$ 的统计量；条件期望差的上确界至多 $(\mathbb E_\xi |T_n^*(r_J)|^2)^{1/2}$，它超过 $s>0$ 的概率至多 $4\|r_J\|_2^2/s^2$。同时 $L_J$ 与 $L$ 也可用同一组正态耦合，误差由谱尾平方和统一控制。先在固定 $J$ 下令 $n\to\infty$，再令 $J\to\infty$，即可合并三项误差。

该定理以总体核满足典范性为假设。若使用由数据估计的近似中心化核，则须另行控制代入误差；仅从乘子输出中减去观测 U 统计量并不能保证核满足 (29.1)。

## 30.3　普通自助法失效的反例

令 $X_i$ 是独立等概率的 $\pm1$，$h(x,y)=xy$，故原极限是 $Z^2-1$。从经验分布独立有放回抽取 $n$ 个 $X_i^*$，令 $M_n=\sqrt n\,\overline X$、$W_n^*=\sqrt n(\overline X^*-\overline X)$。直接计算两份 U 统计量的差：
$$
n[U_n^*(h)-U_n(h)]=\frac n{n-1}\big[(W_n^*)^2+2M_nW_n^*\big].
\tag{30.4}
$$
固定样本后，重抽的单个中心化读数有方差 $1-\overline X^2$ 且绝对值不超过二。因此它的特征函数在频率 $t/\sqrt n$ 展开为 $1-t^2(1-\overline X^2)/(2n)+O_t(n^{-3/2})$；取 $n$ 次幂，并利用第四十六章的强大数定律所得的 $\overline X\to0$ 几乎处处成立，$W_n^*$ 的条件分布弱收敛于标准正态，几乎处处成立。然而，式 (30.4) 中仍存在不可忽略的随机交叉项，不能仅由重抽均值的条件中心极限定理推出目标二阶极限。

具体地，事件 $M_n\in[2,3]$ 的概率收敛于严格正的常数。在该事件上，若 $W_n^*\in[-1,-1/2]$，则式 (30.4) 的值不超过 $-7/4$，且该区间内的 $W_n^*$ 的条件概率趋于严格正的常数。取有界 Lipschitz 测试函数 $x\mapsto\min(1,(-1-x)_+)$，其在目标分布 $Z^2-1$ 下的期望为零，而重抽分布下的条件期望在一组概率不趋于零的原样本事件上具有严格正下界。由此排除普通居中重抽方法的一致性。该反例不排除对核重新作经验中心化的其他自助法，也不涉及一阶非退化模型中普通自助法的有效性。

## 习题

<div data-mb-exercise="ch30-ex01">

$n=2$，固定样本的唯一配对值是 $h(X_1,X_2)=a$。直接计算乘子方差，再用两个特征值重算条件分布。

</div>

<div data-mb-exercise="ch30-ex02">

若把所有独立乘子改成同一个标准高斯 $\xi$，写出新统计量和它的条件均值，指出它为什么不能满足 (30.2)。

</div>

<div data-mb-exercise="ch30-ex03">

在二点反例中计算对重抽的条件期望 $\mathbb E_*[n(U_n^*-U_n)]$。说明仅由条件均值不为零为何不能否定弱收敛。

</div>

<div data-mb-exercise="ch30-ex04">

取均值为零、标准化到方差一的对称变量 $g(X)$，其绝对值幂尾指数为三。说明为何定理对 $h(x,y)=g(x)g(y)$ 仍适用，即使四阶矩发散，并给极限律。

</div>

<div data-mb-exercise="ch30-ex05">

在 $h(x,y)=xy$ 的二点模型中固定 $n=3$、样本为 $(1,1,-1)$。求条件二次型的谱、方差，并说明其条件分布是否有原子。

</div>

## 延伸阅读

[Dehling 与 Mikosch，《Random Quadratic Forms and the Bootstrap for U-Statistics》](https://doi.org/10.1006/jmva.1994.1069) 研究独立加权随机二次型的自助分布。本章用高斯权重、固定二阶典范核和平方尾截断给出一个可单独复核的版本。
