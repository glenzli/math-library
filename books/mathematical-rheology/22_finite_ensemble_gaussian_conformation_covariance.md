# 第二十二章　构象方程给出的是平均值，有限根链的统计误差又有多大

第二十章把线性 Hookean 弹簧的布朗连接向量与闭合构象方程联系起来。如果初始概率是中心高斯，且速度梯度沿一条确定轨迹给定，后续每个时刻的连接向量也保持中心高斯。理论构象矩阵由确定性方程精确给出，但若用有限数目的独立随机连接向量来估计，得到的构象矩阵在每次采样中会波动。如果其中一些样本碰巧排列得很接近，该估计甚至可能出现零特征值。本章从高斯四阶矩直接计算这种统计误差，并区分有限样本波动与构象模型本身的闭合误差。

## 22.1 已知零均值时的构象矩估计

固定一个时刻，设 $R\in\mathbb R^d$ 服从中心高斯分布，协方差为正定实对称矩阵 $A=\mathbb E RR^{\mathsf T}$。在第二十章的线性模型中，中心高斯初态及确定速度梯度保证这个条件成立；这里只讨论固定时刻并且 $A>0$ 的情况。取 $m\ge1$ 根彼此独立、具有同一分布的连接向量 $R^{(1)},\ldots,R^{(m)}$，定义
$$
 \widehat A_m=\frac1m\sum_{\ell=1}^mR^{(\ell)}R^{(\ell)\mathsf T}.
 \tag{22.1}
$$
它正是构象定义中原二阶矩的有限样本估计，故 $\mathbb E\widehat A_m=A$。每个外积正半定，所以每次计算得到的矩阵也正半定。取 $1/m$ 而非 $1/(m-1)$，因为此处目标是已知零均值下的原二阶矩，不是先拟合未知均值、再中心化的样本协方差。

要计算估计偏差的波动，先建立中心高斯的四阶矩公式。

**引理 22.1（高斯四阶矩）。** 对任意四个坐标下标 $i,j,k,l$，
$$
 \mathbb E[R_iR_jR_kR_l]
 =A_{ij}A_{kl}+A_{ik}A_{jl}+A_{il}A_{jk}.
 \tag{22.2}
$$

**证明。** 中心高斯向量的矩生成函数为 $\mathbb Ee^{t^{\mathsf T}R}=\exp(t^{\mathsf T}At/2)$。这可由 $R=A^{1/2}G$ 表示为标准独立中心高斯分量并逐项完成平方得到。在零点邻域的指数矩有限，允许对 $t$ 的四个坐标依次求导并在零点取值。指数展开中只有 $(t^{\mathsf T}At)^2/8$ 对四阶导数有贡献；把四个因子位置分成两对的三种不同配对分别产生 $A_{ij}A_{kl}$、$A_{ik}A_{jl}$、$A_{il}A_{jk}$，每种配对的排列重数恰消去因子 $1/8$。故 (22.2) 成立。包括若干下标相同的情形同样由该导数恒等式给出，如单个方差为一的标准高斯的四阶矩等于三。

## 22.2 各构象分量的协方差及整体均方误差

**定理 22.2（有限高斯构象估计的精确协方差）。** 估计 (22.1) 满足
$$
 \operatorname{Cov}((\widehat A_m)_{ij},(\widehat A_m)_{kl})
 =\frac{A_{ik}A_{jl}+A_{il}A_{jk}}m.
 \tag{22.3}
$$
以 $\|B\|_F^2=\sum_{i,j}B_{ij}^2$ 表示 Frobenius 范数平方，整体误差为
$$
 \mathbb E\|\widehat A_m-A\|_F^2
 =\frac{(\operatorname{tr}A)^2+\operatorname{tr}(A^2)}m .
 \tag{22.4}
$$

**证明。** 单个样本的两个外积元的协方差等于 (22.2) 减去均值乘积 $A_{ij}A_{kl}$，只保留后两项。求样本平均时，不同样本独立，所以协方差双求和中只有对应同一根链的 $m$ 项保留，除以 $m^2$ 后得到 (22.3)。再取 $k=i,l=j$，得到每个构象元的方差
$$
 \operatorname{Var}((\widehat A_m)_{ij})
 =\frac{A_{ii}A_{jj}+A_{ij}^2}{m}.
$$
因为矩元无偏，逐元素均方误差就是相应方差。对所有 $i,j$ 求和，其中第一项求和为 $(\sum_iA_{ii})^2$，第二项求和为 $\sum_{i,j}A_{ij}A_{ji}=\operatorname{tr}(A^2)$，利用实对称性即得 (22.4)。

例如在第二十章的无流平衡，$A=I_d$。对角元方差为 $2/m$，非对角元方差为 $1/m$。整个估计的均方误差为 $(d^2+d)/m$，这体现了同时估计矩阵的多个分量会比只估计某个标量方向付出更多采样代价。

## 22.3 对应一个应力读数的二次型误差

给定实对称矩阵 $B$，令 $g_B(R)=R^{\mathsf T}BR$。它所对应的构象读数为 $\operatorname{tr}(B\widehat A_m)$；例如 $B=I$ 给出平均平方伸长，单方向单位投影给出该方向二阶矩，而无迹对称 $B$ 可用于比较两方向的二阶量。

**命题 22.3（二次型读数的协方差）。** 对实对称 $B,C$，
$$
 \begin{aligned}
 \mathbb E\operatorname{tr}(B\widehat A_m)&=\operatorname{tr}(BA),\\
 \operatorname{Cov}(\operatorname{tr}(B\widehat A_m),
                  \operatorname{tr}(C\widehat A_m))
 &=\frac2m\operatorname{tr}(BACA).
 \end{aligned}
 \tag{22.5}
$$

**证明。** 第一式由估计矩阵无偏及迹线性得到。第二式展开迹为矩元线性组合，然后将 (22.3) 逐项代入，两个配对分别给 $\operatorname{tr}(BACA)$ 和 $\operatorname{tr}(BACA)$，因 $A,B,C$ 均对称，可交换求和下标确认。相加再除以 $m$ 即得式 (22.5)。另一种核对方式是令 $R=A^{1/2}G$，把 $g_B,g_C$ 写成标准高斯的两个二次型；其交协方差由 (22.2) 直接给 $2\operatorname{tr}[(A^{1/2}BA^{1/2})(A^{1/2}CA^{1/2})]$，利用迹循环即为所需结果。

若 $B=vv^{\mathsf T}$、$v\ne0$，则读数目标为 $v^{\mathsf T}Av$，方差为 $2(v^{\mathsf T}Av)^2/m$，故它的相对标准差恰为 $\sqrt{2/m}$。这只控制固定方向，不是同时对任何由样本选出的最不利方向的估计。

## 22.4 样本数、矩阵秩与一个统一误差界

**定理 22.4（有限样本秩与白化误差）。** 设 $A$ 正定。则 $\widehat A_m$ 几乎必然具有秩 $\min(d,m)$。同时，对任意 $\epsilon>0$，
$$
 \mathbb P\left\{
 \|A^{-1/2}\widehat A_m A^{-1/2}-I_d\|_{\rm op}>\epsilon
 \right\}
 \le\min\left(1,\frac{d(d+1)}{m\epsilon^2}\right).
 \tag{22.6}
$$
在所给事件的补集上，矩阵同时满足
$$
 (1-\epsilon)A\preceq\widehat A_m\preceq(1+\epsilon)A .
$$

**证明。** 将各列连接向量排成 $d\times m$ 矩阵 $X$，则 $\widehat A_m=XX^{\mathsf T}/m$，其核由 $X^{\mathsf T}$ 的核给出（对二次型 $v^{\mathsf T}\widehat A_m v=\|X^{\mathsf T}v\|^2/m$），故秩等于 $\operatorname{rank}X$。每列为非退化高斯，具有 Lebesgue 密度。若已抽得 $k<d$ 个线性无关的列，条件于这些列后，它们的张成空间是真子空间、体积为零，下一列独立且有密度，所以不会落在该子空间中，概率一。归纳至 $\min(d,m)$ 给秩结论。

再令 $G^{(\ell)}=A^{-1/2}R^{(\ell)}$；这些向量为独立标准中心高斯。白化后的估计恰为 $\frac1m\sum G^{(\ell)}G^{(\ell)\mathsf T}$，其目标为 $I_d$。由 (22.4)，其与单位阵之差的 Frobenius 均方范数为 $d(d+1)/m$。算子范数不超过 Frobenius 范数，对后者的平方应用 Markov 不等式，即得 (22.6)。若差矩阵算子范数至多 $\epsilon$，则所有单位试探向量的二次型均介于 $-\epsilon,\epsilon$ 之间，故白化矩阵在 $(1-\epsilon)I_d$ 和 $(1+\epsilon)I_d$ 之间；做合同变换 $A^{1/2}$ 即得原矩阵的 Loewner 序界。

这里的概率上界比较保守，但它说明了一个简单的原则：只检验各矩元无偏，还不能宣称所有方向的构象都准确。若 $m<d$，有限样本矩阵必有零特征值，即使理论构象矩阵严格正定；这是样本秩不足，而非材料方程真的失去了正性。下一章将比较另一种采样方式：沿同一根链取很多时刻的读数。它们并不独立，必须精确核算相关时间造成的误差。

## 22.5 习题

<div data-mb-exercise="ch22-ex01">

**22.1** 取 $d=3,A=I_3,m=100$，求估计构象的对角、非对角元方差，整个 Frobenius 均方误差，以及迹估计的方差。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2** 设 $A=\left(\begin{smallmatrix}2&1\\1&3\end{smallmatrix}\right)$、$m=20$，求 $\operatorname{Cov}(\widehat A_{11},\widehat A_{22})$ 和 $\operatorname{Var}(\widehat A_{12})$。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3** 对 $A=I_2$，分别令 $B=\operatorname{diag}(1,-1)$ 及 $C=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$。求两个读数的期望、方差和交协方差。交协方差零是否足以说明一般两个读数独立？

</div>

<div data-mb-exercise="ch22-ex04">

**22.4** 若 $d=4,m=2,A>0$，求有限构象估计的几乎必然秩。说明为什么这不与 (22.1) 的无偏性矛盾。

</div>

<div data-mb-exercise="ch22-ex05">

**22.5** 对 $d=3$、$\epsilon=1/4$，利用 (22.6) 求一个保证失败概率不超过 $0.05$ 的充分样本数。说明这个数值为何不应当作实际问题中的最优样本数。

</div>

[查看习题解答](SOLUTIONS.md#第二十二章)
