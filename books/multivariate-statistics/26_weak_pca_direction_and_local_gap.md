# 第二十六章　两条主轴的强度越靠越近，还能把第一条指出来吗

椭圆很长时，从一团点里估出长轴并不难。若总体的椭圆随着样本量增加而逐渐变圆，长轴可能仍有明确定义，但数据本身摇晃的尺度也和椭圆的两条轴差不多。本章把这种情形做成一个可精确计算的二维高斯模型，回答两件不同的事：样本主轴会朝哪里，以及是否还有某个别的算法能一直找准那条越来越微弱的真轴。

## 26.1 把谱间隔放到与采样波动同一尺度

固定 $\lambda>0$、$\kappa\ge0$，在每个样本量 $N$ 下独立观察 $N$ 个中心二维高斯向量，总体协方差
$$
\Sigma_N=\operatorname{diag}\!\left(\lambda+\frac{\kappa}{2\sqrt N},
                                  \lambda-\frac{\kappa}{2\sqrt N}\right).
$$
只取正定的充分大的 $N$。用已知零均值的样本协方差 $S_N=N^{-1}\sum_i X_iX_i^\top$，首轴用最大特征值的单位特征向量生成的直线来表示，不区分向量正负号。记样本有序的两根为 $\widehat\lambda_1\ge\widehat\lambda_2$。将样本首轴相对第一坐标的角度记为 $\widehat\theta_N$，模 $\pi$。

**命题 26.1（轴与间隔的联合局部极限）。** 令 $Z_1,Z_2$ 为独立标准正态，写
$$
D=\kappa+2\lambda Z_1,\quad H=2\lambda Z_2,\quad R=(D^2+H^2)^{1/2}.
$$
则
$$
\left(\sqrt N(\widehat\lambda_1-\widehat\lambda_2),
       \cos 2\widehat\theta_N,\sin 2\widehat\theta_N\right)
\Rightarrow (R,D/R,H/R).
$$
特别地，当有限的 $\kappa>0$ 时，真首轴虽是第一坐标，样本首轴并不一致趋向它。

**证明。** 写 $X_i=\Sigma_N^{1/2}Z_i'$，$Z_i'$ 为独立标准二维高斯。由中央极限定理和高斯四阶矩，$\sqrt N(S_N-\Sigma_N)$ 的两个对角元和非对角元，分别趋于独立方差 $2\lambda^2,2\lambda^2,\lambda^2$ 的中心高斯。故 $\sqrt N(S_{11}-S_{22}),2\sqrt N S_{12}$ 的联合极限正是 $D,H$。对实对称二乘二阵，特征间隔为 $[(S_{11}-S_{22})^2+4S_{12}^2]^{1/2}$；其首投影等于
$$
\frac12 I_2+\frac{1}{2\sqrt{(S_{11}-S_{22})^2+4S_{12}^2}}
       \begin{pmatrix}S_{11}-S_{22}&2S_{12}\\2S_{12}&S_{22}-S_{11}\end{pmatrix}.
$$
比较这个矩阵和 $(\cos\widehat\theta_N,\sin\widehat\theta_N)$ 的外积，得相应的双角关系。极限向量 $(D,H)$ 有密度，在原点没有质量，故连续映射给所述联合结论。有限 $\kappa$ 的高斯方向仍分散，不能收敛到确定的单位方向。 $\square$

当 $\kappa=0$，这个极限方向均匀，间隔除以 $2\lambda$ 后是标准二维高斯的长度；与[第十三章](13_fixed_dimension_pca_uncertainty.md)的完全重根例相符。若 $\kappa>0$ 但有限，符号正确并不保证角度误差小：比如样本首轴甚至更接近第二坐标的概率趋于 $1-\Phi(\kappa/(2\lambda))$。

## 26.2 主轴不一致，不只是样本协方差的缺陷

**定理 26.2（两点弱识别下界）。** 令 $\kappa>0$ 固定，分别考虑上面的总体协方差与交换两个对角元的总体协方差。两者的真首轴正交。任意判定是哪一种协方差的规则，在两个模型等权下的平均错误概率下极限至少为
$$
\frac{1-\sqrt{1-e^{-\kappa^2/(4\lambda^2)}}}{2}>0.
$$
因此不存在一个能在这两列模型上同时一致估计真首轴的规则。

**证明。** 记两个方差为 $a_N,b_N$，一次二维观测在两种模型间的亲和度（密度平方根的积的积分）是 $\sqrt{a_Nb_N}/\lambda$：把各自的一维高斯方差交换，两个一维积分相同，乘积为 $2\sqrt{a_Nb_N}/(a_N+b_N)$。独立乘积使 $N$ 次的亲和度为
$$
\rho_N=\left(1-\frac{\kappa^2}{4\lambda^2N}\right)^{N/2}
    \longrightarrow e^{-\kappa^2/(8\lambda^2)}.
$$
对两密度 $f,g$，用 $|f-g|=|\sqrt f-\sqrt g|(\sqrt f+\sqrt g)$ 再用 Cauchy–Schwarz，给总变差不超过 $\sqrt{1-\rho_N^2}$。等权错误概率至少是 $(1-\mathrm{TV})/2$，合即所述。若首轴估计在两模型均一致，只需选与估计直线较近的那根坐标轴，就会在两个模型上的错误均趋零，与下界矛盾。 $\square$

这说明固定间隔时的线性角度近似，不能只把分母换成越来越小的样本间隔就继续使用。方向弱识别下对检验的另外分析，可读 [Paindaveine、Remy 与 Verdebout 的原论文](https://arxiv.org/abs/1710.05291)。本章给的是两模型同时一致的障碍，不是说所有对谱的推断都做不了；下一章会转而检验谱簇的内部强度。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 在 $\kappa=0$ 时，求命题 26.1 中极限间隔的分布函数、期望，并说明它与极限轴角是否独立。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 在 $\kappa>0$ 的局部模型中，样本首轴比起第二坐标更接近第一坐标的概率趋于多少？换成 $\kappa=2\lambda$ 写出标准正态代入的表达式。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 定义 $\widehat\lambda=(\widehat\lambda_1+\widehat\lambda_2)/2$。求 $N(\widehat\lambda_1-\widehat\lambda_2)^2/(4\widehat\lambda^2)$ 的极限分布，并给出其非中心参数。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 当 $\kappa=2,\lambda=1$，写出定理 26.2 的等权错误下界。若一种估计法在两模型都能让首投影的 Frobenius 误差小于 $1/2$ 的概率趋一，如何从中构造与下界冲突的选择规则？

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 若把总体间隔换成 $\delta_N\downarrow0$ 且 $\sqrt N\delta_N\to\infty$，证明首轴重新趋于第一坐标。以靠近零的有符号角度代表首轴，求 $\sqrt N\delta_N\widehat\theta_N$ 的极限。

</div>
