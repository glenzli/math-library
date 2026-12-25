# 第四十四章　不让一个极远的点拽走主轴

把点云的每个点投到单位球面，让原本很远的点不再拥有额外权重，就能抵抗某些异常值。但异常点不只有「很远」这一种麻烦：一些点离中心很近，若中心只估偏了一点，它们的方向反而可能翻得最厉害。本章把抽样、替换样本和估计中心的误差分别算出，再判断主轴究竟能偏离多少。

## 44.1 有界方向的有限样本波动

沿用[第四十三章](43_spatial_sign_covariance_and_elliptical_shape_inversion.md)的空间符号 $s(x)$。先假定真实中心 $\mu$ 已知、干净样本 $X_1,\ldots,X_n$ 独立同分布且 $\Pr(X_i=\mu)=0$。记
$$
A_i=s(X_i-\mu)s(X_i-\mu)^{\mathsf T},\qquad
C=\mathbb E A_i,\qquad \widehat C=\frac1n\sum_i A_i .
$$
因为 $A_i^2=A_i$、$\operatorname{tr}A_i=1$，即使原分布没有二阶矩，这些矩阵也都具有有限方差。用 Frobenius 范数（所有元素的平方和开根），独立性给出
$$
\mathbb E\|\widehat C-C\|_F^2=\frac{1-\|C\|_F^2}{n}.
$$
若替换一个点，$\widehat C$ 的 Frobenius 变化至多 $\sqrt2/n$：两个投影的差的 Frobenius 平方为 $2-2(u^{\mathsf T}v)^2\le2$，若其中之一为零，界仍成立。将有界差分应用到 $\|\widehat C-C\|_F$，得到概率至少为 $1-\delta$ 时
$$
\|\widehat C-C\|_{\mathrm{op}}
\le \sqrt{\frac{1-\|C\|_F^2}{n}}+\sqrt{\frac{\log(1/\delta)}n}.
$$
这里用到算子范数不超过 Frobenius 范数，以及均值不超过均方根。此绝对界不含维数，但要用于主轴仍需把误差与真实谱隙相比。

若光谱较平，则还可用[自伴矩阵 Bernstein 不等式](https://arxiv.org/abs/1004.4389)。对 $A_i-C$，有 $\|A_i-C\|_{\mathrm{op}}\le1$（两者均在 $0$ 与 $I$ 的矩阵序之间），且 $\mathbb E(A_i-C)^2=C-C^2$。概率至少为 $1-\delta$ 时的另一上界为
$$
b_n(\delta)=
\sqrt{\frac{2\|C-C^2\|_{\mathrm{op}}\log(2d/\delta)}{n}}
+\frac{2\log(2d/\delta)}{3n}.
$$
这是把方差参数 $n\|C-C^2\|_{\mathrm{op}}$ 代入两侧谱尾界并解阈值得到的。比如 $C$ 近似各向同性时，平方根项中的方差可具有 $1/d$ 的量级。若想在一个事件上直接取两个界的最小值，把每条单独的失败概率设为 $\delta/2$ 再并合；不能无条件说较小的两条各自上界仍有原来的共同置信度。

## 44.2 最坏替换只按替换比例花掉误差预算

允许把至多 $m$ 个样本替换为任意点，选择哪些点以及替换值都可以依赖整批干净样本。设 $\widetilde C(\mu)$ 为污染后围绕真实中心的方向平均。每个点的贡献仍是 $A$，满足 $0\preceq A\preceq I$，即使点恰被替换到中心也只是取零矩阵。故任意一对旧贡献和新贡献满足 $-I\preceq A_{\mathrm{new}}-A_{\mathrm{old}}\preceq I$，所以
$$
\|\widetilde C(\mu)-\widehat C\|_{\mathrm{op}}\le m/n.
$$
这条界完全确定，不要求污染点来自某个概率分布。它还能取等号：将某一方向的 $m$ 个单位点全换成一个与之正交的方向，平均矩阵在这两个方向分别下降与上升 $m/n$。

**命题 44.1（由矩阵误差控制主轴）。** 若 $C$ 的最大特征值 $d_1$ 与第二特征值 $d_2$ 相差 $\gamma=d_1-d_2>0$，记 $u$ 为最大特征向量、$\widehat u$ 为对称估计 $\widetilde C$ 的某条单位最大特征向量。若 $\|\widetilde C-C\|_{\mathrm{op}}\le\varepsilon<\gamma$，则不计朝向正负的夹角满足
$$
\sin\angle(\widehat u,u)\le\frac{\varepsilon}{\gamma-\varepsilon}.
$$

**证明。** 设 $E=\widetilde C-C$，$\widehat d_1$ 是估计矩阵的最大特征值。用 $u$ 的 Rayleigh 商，有 $\widehat d_1\ge d_1-\varepsilon>d_2$。令 $P$ 为到 $u^\perp$ 的正交投影。把 $\widetilde C\widehat u=\widehat d_1\widehat u$ 投到 $u^\perp$，得到 $(\widehat d_1 I-C)P\widehat u=P E\widehat u$。在这个子空间，左端所用算子的逆范数至多 $1/(\widehat d_1-d_2)$，而右端长度至多 $\varepsilon$。于是 $\|P\widehat u\|$ 有所需上界。$\square$

用第 44.1 节的一条抽样界加 $m/n$，就得到已知中心下的方向误差。在椭圆模型里，前章说明 $u$ 同时是形状矩阵的最大特征方向；若形状有重根，则应报告整个主特征空间，不能把一个旋转自由的方向称作真轴。

## 44.3 中心也在估计：留意靠近中心的点

设 $\widehat\mu$ 是任意中心估计，不要求独立于同一批样本。对干净点 $X_i$，写 $r_i=\|X_i-\mu\|>0$，$\Delta=\|\widehat\mu-\mu\|$。若两个输入非零，对向量归一化有
$$
\left\|\frac{z}{\|z\|}-\frac{z'}{\|z'\|}\right\|\le
\frac{2\|z-z'\|}{\|z\|}.
$$
它由先把 $z'$ 用 $\|z\|$ 归一、再改用 $\|z'\|$，并对范数的差用反三角不等式得到。两个单位方向的投影差的算子范数等于它们夹角的正弦（只需在所张成的平面内计算），又不超过方向向量之间的欧氏距离。若 $z'=0$，投影差的范数为一，而此时 $\|z-z'\|=\|z\|$。于是对每个干净点，
$$
\|A_i(\widehat\mu)-A_i(\mu)\|_{\mathrm{op}}
\le\min\{1,2\Delta/r_i\}.
$$
先在共同的估计中心上比较干净和污染样本，再挪干净样本的中心，可得
$$
\|\widetilde C(\widehat\mu)-C\|_{\mathrm{op}}
\le \|\widehat C-C\|_{\mathrm{op}}+\frac mn
     +\frac1n\sum_i\min\{1,2\Delta/r_i\}.
$$
因此无需把估计中心假作独立。对任意 $\tau>0$，末项还不超过「$r_i\le\tau$ 的干净点比例」加 $2\Delta/\tau$。这指出了一个具体问题：当样本在中心附近有重堆积时，只给中心误差的小数值还不足以判断主轴质量。换用[几何中位数](04_geometric_median_optimality.md)可能帮助估计中心，但要控制这个靠近中心的小球质量，仍需要检查分布或样本条件。

## 44.4 习题

<div data-mb-exercise="ch44-ex01">

**练习 44.1。** $n=1000$，至多 $15$ 项被替换且中心已知。若已证干净样本的算子误差至多 $0.04$，角度命题的真实谱隙是 $0.4$，求污染后矩阵误差和主轴夹角正弦的上界。

</div>

<div data-mb-exercise="ch44-ex02">

**练习 44.2。** 若估计中心距真实中心 $0.005$，干净点中有 $8\%$ 距真实中心不超过 $0.1$，用第 44.3 节的分割策略估计中心移动的代价。若再有 $2\%$ 样本被替换，两个非抽样误差项的总上界是多少？

</div>

<div data-mb-exercise="ch44-ex03">

**练习 44.3。** 对各向同性的方向分布 $C=I/d$，分别写出两个抽样界中的方差量 $1-\|C\|_F^2$ 与 $\|C-C^2\|_{\mathrm{op}}$。为何不能据此声称维数大时可估准一个确定的主轴？

</div>

<div data-mb-exercise="ch44-ex04">

**练习 44.4。** 已知中心为零，干净点全在 $\pm e_1$，$n\ge3$。把一个点换成 $L e_2$。比较围绕已知中心的普通二阶矩估计与空间符号协方差何时会把 $e_2$ 判成主轴。

</div>

<div data-mb-exercise="ch44-ex05">

**练习 44.5。** 取真实中心 $\mu=0$、点 $X_\epsilon=\epsilon^2e_1$ 和估计中心 $\widehat\mu_\epsilon=\epsilon e_2$，$\epsilon>0$。证明两中心距离趋于零而该点的投影贡献误差趋于一。这个例子违反了上一节的哪个必要直觉？

</div>

[查看本章题解](SOLUTIONS.md#第四十四章)
