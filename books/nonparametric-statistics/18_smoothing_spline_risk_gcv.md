# 第十八章　怎么选平滑程度，而不是只看哪条曲线贴得紧

在同一批温度读数上比较拟合误差，最贴数据的往往是插值曲线，因为它能够逐点迎合噪声。要在插值与直线之间选一条可靠曲线，需要知道每个读数在拟合里有多大话语权，以及把它暂时拿掉后误差会如何改变。本章先将风险拆成趋势失真与噪声保留两部分，再给出不必重拟合每个留出样本的精确公式。由此也能分清有效自由度、留一验证和广义交叉验证究竟衡量什么。

## 18.1 同一个平滑矩阵有两种不同的迹

沿用[第十七章](17_natural_cubic_smoothing_splines.md)的平滑矩阵 $S=S_\lambda=(I+\lambda K)^{-1}$。对固定设计，令 $y=\mu+\varepsilon$，$\mathbb E\varepsilon=0$、$\operatorname{Cov}(\varepsilon)=\sigma^2I$，$\sigma^2>0$。这里 $\mu$ 是各结点未知的平均值，不必是自然样条。固定 $\lambda$ 时，估计的总平方风险为
$$
\mathcal R(\lambda)=\mathbb E\|Sy-\mu\|^2
=\|(S-I)\mu\|^2+\sigma^2\operatorname{tr}(S^2).
$$
交叉项因噪声均值为零而消失；方差项是 $S(\sigma^2I)S^\top$ 的迹，其中 $S$ 对称。这不要求噪声服从正态。

另一个常用量是有效自由度 $\operatorname{df}(\lambda)=\operatorname{tr}S$，它等于 $\sigma^{-2}\sum_i\operatorname{Cov}((Sy)_i,y_i)$，量的是拟合对同一位置观测的总体响应。方差项则把每个衰减系数**平方**再加起来。两者对普通最小二乘投影一样，但对平滑矩阵一般不同。当 $\lambda$ 从零增至无穷，$\operatorname{tr}S$ 从 $n$ 下降到 $2$；这些自由度不是必须整数的参数数目。

## 18.2 固定平滑参数，只重用一次全样本拟合

在第 $i$ 点留出读数时，仍在原区间上最小化同一个目标，唯独不计 $(y_i-f(x_i))^2$；保留 $\lambda$、其余平方项的权重以及曲率惩罚的定义。记对应结点值为 $\hat z^{(-i)}$。设 $e_i$ 为第 $i$ 个单位向量，留一正则方程变为
$$
(I-e_ie_i^\top+\lambda K)\hat z^{(-i)}=y-e_i y_i.
$$
这个矩阵正定，因为要使它的二次型为零，拟合必须为仿射、且在其余至少两个不同结点为零，故只能为零。

**定理 18.1（留一残差）。** 对 $n\ge3,\lambda>0$，有
$$
y_i-\hat z_i^{(-i)}=\frac{y_i-(Sy)_i}{1-S_{ii}}.
$$

**证明。** 写 $A=I+\lambda K$，将留一方程与 $A\hat z=y$ 相减并乘 $S=A^{-1}$，得到
$\hat z^{(-i)}-\hat z=S e_i(\hat z_i^{(-i)}-y_i)$。取第 $i$ 个坐标求解即得。因 $e_i$ 不在由所有仿射结点值组成的 $\ker K$ 内，谱分解中必有一个严格被衰减的正交分量，所以 $e_i^\top S e_i<1$，分母合法。$\square$

所以留一均方误差为 $n^{-1}\sum_i (y_i-\hat z_i)^2/(1-S_{ii})^2$。和[第六章的带宽留一计算](06_leave_one_out_bandwidth_selection.md)一样，关键是没有让被评的点参与预测。若每次删去点后还按新的样本数重缩放惩罚，就换了目标函数，上式不再精确对应那个流程。

将各点的 $S_{ii}$ 用平均量 $\operatorname{tr}S/n$ 替换，得到广义交叉验证
$$
\operatorname{GCV}(\lambda)=
\frac{\|(I-S)y\|^2/n}{(1-\operatorname{tr}S/n)^2}.
$$
它是另一条可计算的选择准则。当对角元全都相同，两条准则逐项相同；端点的影响力往往与中间不同，这时两种准则更可能分开。准则的原始出发点见 [Craven 与 Wahba 的论文](https://doi.org/10.1007/BF01404567)。

## 18.3 假如噪声方差已知，可以直接修正训练误差

固定 $\lambda$，平方残差的期望为
$$
\mathbb E\|(I-S)y\|^2=\|(I-S)\mu\|^2+\sigma^2\{n-2\operatorname{tr}S+\operatorname{tr}(S^2)\}.
$$
比较风险式，得到一个无偏的总风险估计
$$
\widehat{\mathcal R}(\lambda)=\|(I-S)y\|^2+2\sigma^2\operatorname{tr}S-n\sigma^2.
$$
这里的无偏性是在 $\lambda$ 预先固定时成立，不能自动转给“在同一份数据上挑最小风险报告值”的过程。如果真实曲线在仿射零空间里，残差期望中没有偏差项，除以 $n-2\operatorname{tr}S+\operatorname{tr}(S^2)$ 可无偏估噪声方差；如果真实趋势被平滑压掉一截，这种残差法就会把趋势失真也算作噪声。

## 习题

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 沿用第十七章练习 17.1，取 $\lambda=1/9$。求 $S$ 的对角元、两个迹 $\operatorname{tr}S,\operatorname{tr}(S^2)$，以及该数据的三个留一残差。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 对练习 18.1，比较留一均方误差与 GCV。若还允许 $\lambda$ 取任何正数，为什么这组三结点数据的留一均方误差不变？

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 某平滑矩阵的特征值为 $1,1,4/5,3/10$。当真实趋势是仿射时，求残差平方和的期望系数，以及无偏总风险估计中加在残差平方和上的 $\sigma^2$ 倍数。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 若只有一个非仿射方向，$K$ 的相应特征值为 $\kappa>0$，真实趋势在其单位向量上的系数为 $c$，求使理论风险最小的 $\lambda$。说明 $c=0$ 时的边界。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 两个预先固定的参数设置具有相同的真实风险 $R$。分别用上述无偏公式估计，得到 $U,V$；若 $P(U\ne V)>0$，证明报告二者中较小的数会在期望上低于 $R$。这等于证明所选拟合的真实风险就是 $R$ 吗？

</div>

[查看本章题解](SOLUTIONS.md#第十八章)
