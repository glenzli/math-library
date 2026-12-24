# 第三十二章　有重复空间场时，怎样估计方向矩阵并作模型检验

只在某张地图上比较一批站点的差值，可能把真正的方向差异与同一随机场内的偶然波动混为一谈。若能在相同站位重复获得独立的场实现，就可以把每份地图看成一次多元观测，利用增量平方的平均值估计不同滞后的半变异函数。本章在固定站位、重复次数增多的实验中，给出各方向估计量之间的协方差，进一步说明怎样拟合几何各向异性矩阵，又怎样利用多余的方向读数检验这一统一距离模型是否合理。

## 32.1 同一份地图中的各方向增量并不独立

设 $Z_1,\ldots,Z_N$ 是独立同分布的中心化平稳高斯场，每个场具有协方差 $C$。在同一个固定原点及 $L$ 个非零滞后 $h_1,\ldots,h_L$ 处观察各个实现。记

$$
 D_{ri}=Z_r(h_i)-Z_r(0),\qquad
 \widehat\gamma_i=\frac{1}{2N}\sum_{r=1}^N D_{ri}^2,
 \qquad \gamma_i=C(0)-C(h_i).
$$

设 $K$ 是一次实现内增量向量的协方差矩阵。展开四项协方差得到

$$
 K_{ij}=C(h_i-h_j)-C(h_i)-C(h_j)+C(0).
 \tag{32.1}
$$

特别地，$K_{ii}=2\gamma_i$。不同方向即使远离彼此，也会共享同一个原点读数，因此不能默认 $K_{ij}=0$。

**定理 32.1（半变异函数的精确协方差）。** 在上述模型下，$\widehat\gamma_i$ 无偏，并且

$$
 \operatorname{Cov}(\widehat\gamma_i,\widehat\gamma_j)
 =\frac{K_{ij}^2}{2N}.
 \tag{32.2}
$$

当固定滞后数 $L$ 而 $N\to\infty$ 时，$\sqrt N(\widehat{\boldsymbol\gamma}-\boldsymbol\gamma)$ 依分布收敛到均值零、协方差 $V=(K_{ij}^2/2)_{ij}$ 的多元正态向量。

**证明。** 单次增量平方期望为 $K_{ii}$，故无偏。对中心化联合高斯变量 $X,Y$，若 $\operatorname{Var}X=s^2>0$，写 $Y=aX+U$，其中 $a=\operatorname{Cov}(X,Y)/s^2$，$U$ 为独立于 $X$ 的中心高斯变量。由 $\mathbb E X^4=3s^4$，展开 $\operatorname{Cov}(X^2,Y^2)=2a^2s^4=2\operatorname{Cov}(X,Y)^2$；若 $s=0$，等式两边均为零。应用于每份地图的两个增量，并利用跨地图的独立性，得到（32.2）。对独立同分布的向量 $(D_{ri}^2/2)_{i=1}^L$ 应用有限维中心极限定理，即得最后结论，因为高斯变量有有限四阶矩。

若 $K$ 正定，则 $V$ 也正定。事实上，对非零实向量 $u$ 令 $B=\operatorname{diag}(u)$，则

$$
 2u^\top V u=\operatorname{tr}(BKBK)
 =\|K^{1/2} B K^{1/2}\|_F^2>0 .
$$

严格不等式来自 $K^{1/2}$ 可逆和 $B\ne0$。这给出了后续使用逆协方差权重的一个明确充分条件。

## 32.2 对平方指数模型作方向线性化

现假定已知点方差 $\sigma^2>0$，协方差属于 $C(h)=\sigma^2 e^{-h^\top A h}$，未知 $A$ 对称正定。真参数满足

$$
 a_i=-\log(1-\gamma_i/\sigma^2)=h_i^\top A h_i .
$$

若所有估计值 $\widehat\gamma_i$ 小于 $\sigma^2$，就可取 $\widehat a_i=-\log(1-\widehat\gamma_i/\sigma^2)$。由于每个真值严格小于 $\sigma^2$，大数定律保证这项条件以趋于一的概率满足；在不满足的情形可暂不定义拟合，或将拟合值置为任意固定值以讨论极限。不能把对非正数取实对数当成有效的有限样本步骤。

把 $A$ 的 $p=d(d+1)/2$ 个不同元素按固定顺序排列为列向量 $\theta$。定义 $L\times p$ 的矩阵 $H$，它的第 $i$ 行在对角元素位置为 $h_{ik}^2$，在非对角元素位置为 $2h_{ik}h_{il}$（$k<l$）。故 $\mathbf a=H\theta$。

**命题 32.2（方向距离平方的估计极限）。** 令 $T=\operatorname{diag}((\sigma^2-\gamma_i)^{-1})$，则

$$
 \sqrt N(\widehat{\mathbf a}-H\theta)
 \xrightarrow{\mathcal D}N(0,\Omega),
 \qquad \Omega=TVT .
 \tag{32.3}
$$

若 $H$ 列满秩，则 $\widehat\theta=(H^\top H)^{-1}H^\top\widehat{\mathbf a}$ 一致，渐近协方差（即中心化后乘 $\sqrt N$ 的极限协方差）为 $(H^\top H)^{-1}H^\top\Omega H(H^\top H)^{-1}$。由它重建的 $\widehat A$ 以趋于一的概率正定。

**证明。** 函数 $-\log(1-\gamma/\sigma^2)$ 在每个真值邻域内可微，导数为 $1/(\sigma^2-\gamma)$。由定理 32.1 和 Delta 法得（32.3）。大数定律与连续映射给 $\widehat{\mathbf a}\to H\theta$（依概率），左乘固定满秩最小二乘矩阵给一致性和渐近正态结论。由于参数到对称矩阵的变换线性连续，$\|\widehat A-A\|_{\rm op}\to0$（依概率）；在误差小于 $\lambda_{\min}(A)>0$ 时，对任意单位 $u$ 有 $u^\top\widehat A u\ge\lambda_{\min}(A)-\|\widehat A-A\|_{\rm op}>0$。

需要区分这个结论与有限样本自动保证正定。若仅有少量重复场，估计矩阵仍可能不合法；可在正定参数空间内另行拟合，而不能将一次不合法估计用作协方差。

## 32.3 用增量协方差给方向观测加权

**定理 32.3（局部线性问题中的最小渐近协方差）。** 假定 $H$ 列满秩、$\Omega$ 正定。令

$$
 G_*=(H^\top\Omega^{-1}H)^{-1}H^\top\Omega^{-1} .
$$

在所有满足 $GH=I_p$ 的固定线性左逆 $G$ 中，估计 $G_*\widehat{\mathbf a}$ 的渐近协方差最小，且为 $(H^\top\Omega^{-1}H)^{-1}$；最小按半正定矩阵顺序理解。

**证明。** 写 $G=G_*+E$，有 $EH=0$。又

$$
 G_*\Omega E^\top
 =(H^\top\Omega^{-1}H)^{-1}H^\top E^\top=0 .
$$

所以 $G\Omega G^\top=G_*\Omega G_*^\top+E\Omega E^\top$，最后加项半正定。而 $G_*\Omega G_*^\top=(H^\top\Omega^{-1}H)^{-1}$，故结论成立。

真实 $\Omega$ 通常未知。可用重复增量向量的样本协方差估计 $K$，用（32.2）的 $V$ 公式和上述 $\widehat\gamma_i$ 插值得到 $\widehat\Omega$；有限四阶矩及大数定律保证一致。若真 $\Omega$ 正定，逆矩阵以趋于一的概率存在并一致。令 $\widehat G$ 用 $\widehat\Omega$ 代替 $\Omega$ 构造，则 $\widehat G H=I_p$，故

$$
 \sqrt N(\widehat G\widehat{\mathbf a}-\theta)
 =\widehat G\sqrt N(\widehat{\mathbf a}-H\theta).
$$

由 Slutsky 定理，它和使用真权重有相同的极限分布，不需要估计权重的速度与参数估计速度相同。

## 32.4 多余方向提供可检验的二次型限制

当 $L>p$，估计出的 $L$ 条方向距离一般不完全符合用同一矩阵描述的条件，因此残差自身可以成为拟合检验量。

**定理 32.4（过度识别限制的卡方检验）。** 在平方指数几何模型为真的条件下，假定 $H$ 列满秩、$\Omega$ 正定且 $\widehat\Omega$ 一致。定义 $\widehat\theta_*=\widehat G\widehat{\mathbf a}$ 与

$$
 J_N=N(\widehat{\mathbf a}-H\widehat\theta_*)^\top
 \widehat\Omega^{-1}(\widehat{\mathbf a}-H\widehat\theta_*) .
 \tag{32.4}
$$

则 $J_N\xrightarrow{\mathcal D}\chi^2_{L-p}$。

**证明。** 先用真权重。矩阵 $M=\Omega^{-1/2}H$ 列满秩，$P=M(M^\top M)^{-1}M^\top$ 为秩 $p$ 的正交投影。令 $w_N=\sqrt N\Omega^{-1/2}(\widehat{\mathbf a}-H\theta)$，则真权重版本的 $J_N$ 恰为 $\|(I-P)w_N\|^2$。由（32.3），$w_N$ 收敛到标准 $L$ 元正态。取以 $P$ 的像空间及正交补为基的正交矩阵，正态向量在正交补的 $L-p$ 个坐标仍是独立标准正态，故平方和服从所述卡方分布。使用一致的 $\widehat\Omega$ 时，平方根、逆及投影矩阵依概率连续收敛；同时误差向量 $w_N$ 在概率意义下有界，因此统计量差为 $o_p(1)$。Slutsky 定理给出同一极限。

这个检验只对指定的几何模型与重复实验成立。若方向设计矩阵秩不足或增量协方差奇异，以上自由度公式及逆矩阵不能直接使用，应先选择独立约束与有效观测子空间。

**例题 32.5（四个方向中的一个额外约束）。** 二维取 $e_1,e_2,e_1+e_2,e_1-e_2$ 四个滞后，令对应距离平方为 $a_1,a_2,a_+,a_-$。由二次型的平行四边形恒等式，

$$
 a_++a_--2a_1-2a_2=0.
$$

令 $v=(-2,-2,1,1)^\top$，则 $H$ 的秩为三而 $v^\top H=0$。可直接用 $N(v^\top\widehat{\mathbf a})^2/(v^\top\widehat\Omega v)$ 作为渐近 $\chi^2_1$ 统计量；它还恰等于（32.4），因为加权最小二乘残差 $\delta$ 满足 $H^\top\widehat\Omega^{-1}\delta=0$，故 $\delta$ 是 $\widehat\Omega v$ 的倍数，由 $v^\top\delta=v^\top\widehat{\mathbf a}$ 得 $\delta=\widehat\Omega v(v^\top\widehat{\mathbf a})/(v^\top\widehat\Omega v)$。

## 32.5 小结：估计每条方向还需要它们之间的误差结构

共用原点的增量使各条变异函数估计量相关，高斯四阶矩给出了这种相关的精确形式。平方指数模型可把变异函数变换成距离平方，进而用二次型线性关系作一致估计、精确渐近加权以及额外方向检验。这里独立重复单位是整份场，而不是每一条方向；若只有一份大地图，必须另行建立空间依赖下的有效极限理论，不能直接套用以重复次数为样本量的检验。

## 习题

[查看本章题解](SOLUTIONS.md#第三十二章)

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 标准化高斯场在原点和两个滞后处的协方差满足 $C(h_1)=1/2,C(h_2)=1/4,C(h_1-h_2)=1/8$；求 $K$、$\widehat\gamma_1,\widehat\gamma_2$ 的方差及协方差。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 若 $\sigma^2=1,\gamma_i=3/4$，求 $\sqrt N(\widehat a_i-a_i)$ 极限分布的方差。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 在二维只观察 $e_1,e_2$ 两条方向，证明无论重复多少次，仅使用这两条半变异函数的边缘期望都不能识别未知非对角元素；给出两个正定矩阵实例。注意不要求这两种模型的全部联合观测分布相同。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 在例题 32.5 中，设 $N=100,\widehat{\mathbf a}=(1,2,4,2.3)^\top$，且 $v^\top\widehat\Omega v=4$。计算对应的过度识别检验统计量。在以渐近 $\chi^2_1$ 的 5% 临界值约 $3.84$ 作判断时，是否拒绝？

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 把某个滞后 $h_i$ 原样再加入一条方向。证明此时 $\Omega$ 必奇异，并说明为什么这种重复登记不是新的距离约束。

</div>
