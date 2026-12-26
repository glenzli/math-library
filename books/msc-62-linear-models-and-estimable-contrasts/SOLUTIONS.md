# 习题解答

## 第一章　固定设计与可估对比

<div data-mb-solution="lm-01-01-answer" data-mb-for="lm-01-01">

**解 1.1。** 因 $\mathbf 1,z$ 线性独立，$Xb=0$ 等价于 $b_1=0$、$b_2+2b_3=0$，故 $K=\operatorname{span}\{(0,-2,1)^\top\}$。把拟合写成 $u+vz_i$。残差和为零给出 $u=\bar y-v\bar z$，而残差与 $z-\bar z\mathbf 1$ 正交给出

$$
\bar z=\tfrac12,\qquad \bar y=5,\qquad
v=\frac{\sum_i (z_i-\bar z)(y_i-\bar y)}{\sum_i (z_i-\bar z)^2}
=\frac{11}{5},\qquad u=\frac{39}{10}.
$$

所以全部最小二乘系数是 $\widehat\beta=(39/10,11/5-2t,t)^\top$，$t\in\mathbb R$。斜率 $v$ 的权重可写成 $(z-\bar z\mathbf 1)/5=(-3,-1,1,3)^\top/10$，因为中心化的 $z$ 与全一向量正交。它属于 $M$，满足 $X^\top a=(0,1,2)^\top$，故由定理 1.3 达到最小方差 $\sigma^2\|a\|^2=\sigma^2/5$。$\beta_2$ 的系数向量 $(0,1,0)^\top$ 与 $(0,-2,1)^\top$ 内积为 $-2$，故单独的 $\beta_2$ 不可估。

</div>

<div data-mb-solution="lm-01-02-answer" data-mb-for="lm-01-02">

**解 1.2。** 对零矩阵，$M=\{0\}$、$K=\mathbb R^p$，所以每个观测向量 $y$ 的拟合为 $0$、残差为 $y$，且只有 $c=0$ 可估。对题给的 $2\times3$ 矩阵，前两列张成 $\mathbb R^2$，故拟合为 $y$、残差为 $0$。直接解 $Xh=0$ 得 $K=\operatorname{span}\{(-1,-1,1)^\top\}$。

第一个对比向量与 $(-1,-1,1)^\top$ 的内积为 $-1-2+3=0$。由

$$
X^\top a=(a_1,a_2,a_1+a_2)^\top
$$

可知唯一的线性无偏权重为 $a=(1,2)^\top$。第二个对比向量与该零空间生成元的内积是 $-1$，不可估。这里虽有不可估的系数方向，观测空间已被拟合占满。

</div>

<div data-mb-solution="lm-01-03-answer" data-mb-for="lm-01-03">

**解 1.3。** $AY$ 无偏等价于 $AX=C$，因为 $\mathbb E(AY)=AX\beta$ 对任意 $\beta$ 成立。$A_*$ 也满足 $A_*X=C$。记 $D=A-A_*$，则 $DX=0$，所以 $D$ 的每行转置属于 $M^\perp$。$A_*$ 的每行转置属于 $M$，故 $DA_*^\top=A_*D^\top=0$。由同方差假设，

$$
\operatorname{Cov}(AY)-\operatorname{Cov}(A_*Y)
=\sigma^2(AA^\top-A_*A_*^\top)
=\sigma^2 DD^\top .
$$

对每个 $v\in\mathbb R^k$，右侧的二次型为 $\sigma^2\|D^\top v\|^2\ge0$，同时恰是估计组合 $v^\top C\beta$ 的两个线性估计量的方差差。若协方差矩阵相等，取 $v$ 为每个标准基向量，便知 $D$ 的每行都为零，故 $A=A_*$。反向立即成立。

</div>

<div data-mb-solution="lm-01-04-answer" data-mb-for="lm-01-04">

**解 1.4。** 按 $1,a,b,ab$ 排列设计列，$ab$ 列全为零，前三列由 $(0,0),(1,0),(0,1)$ 三种组别给出独立方向。具体地，若 $Xh=0$，在 $(0,0)$ 处得 $h_0=0$，再在两种单因素组合处得 $h_1=h_2=0$。所以 $K=\operatorname{span}\{(0,0,0,1)^\top\}$。

第一个目标对应 $c=(0,1/2,1/2,0)^\top$，可估。$X^\top a=c$ 要求两个单因素读数各取权重 $1/2$，而基线的两次权重之和是 $-1$。在 $M$ 中的权重在相同组别内部相等，最优者为 $(-1/2,-1/2,1/2,1/2)^\top$，方差为 $\sigma^2$。第二个目标对应 $(0,1,0,1/2)^\top$，与零空间生成元内积为 $1/2$。任意增减交互系数都不改变这批观测的分布，却会改变第二个目标。

</div>

<div data-mb-solution="lm-01-05-answer" data-mb-for="lm-01-05">

**解 1.5。** 设共同均值为 $\mu$。任意权重 $a=(a_1,a_2,a_3)^\top$ 的估计量期望为 $\mu\sum_i a_i$，故无偏等价于 $\sum_i a_i=1$。由误差独立，方差为 $\sigma^2(a_1^2+4a_2^2+9a_3^2)$。Cauchy–Schwarz 给出

$$
1=(a_1+a_2+a_3)^2
\le (a_1^2+4a_2^2+9a_3^2)(1+1/4+1/9).
$$

等号要求 $(a_1,2a_2,3a_3)^\top$ 与 $(1,1/2,1/3)^\top$ 成比例。再用权重和为 $1$，得 $a=(36,9,4)^\top/49$，最小方差为 $(36/49)\sigma^2$。普通最小二乘把三次权重各取 $1/3$，其方差为 $(14/9)\sigma^2$，严格更大。

</div>

## 第二章　高斯投影与精确推断

<div data-mb-solution="lm-02-01-answer" data-mb-for="lm-02-01">

**解 2.1。** 两列相同，列空间由 $\mathbf 1$ 张成，因此 $\widehat\theta=\bar y=3$，最佳权重为 $\mathbf 1/4$。残差为 $(-2,-1,0,3)^\top$，$\mathrm{RSS}=14$，残差自由度 $\nu=4-1=3$。所以

$$
S^2=\frac{14}{3},\qquad
S\|a_*\|=\frac{\sqrt{14/3}}{2},\qquad
t_{\rm obs}=\frac{3-1}{\sqrt{14/3}/2}=4\sqrt{\frac{3}{14}}.
$$

在 $\theta=1$ 的原假设下，这是一个自由度为 $3$ 的 $t$ 统计量的观测值。

</div>

<div data-mb-solution="lm-02-02-answer" data-mb-for="lm-02-02">

**解 2.2。** 完整拟合是组均值 $2,4,6$，每组残差平方和为 $2$，所以 $\mathrm{RSS}=6$。受限拟合为总平均 $4$。增加的平方和为 $2[(2-4)^2+(4-4)^2+(6-4)^2]=16$，故 $\mathrm{RSS}_0=22$。两个维数为 $r=3$、$r_0=1$，于是 $q=2$、$\nu=3$，$F=(16/2)/(6/3)=4$。

由定理 2.3，上尾概率为 $\mathbb P((V/2)/(U/3)\ge4)$，其中 $V\sim\chi^2_2$、$U\sim\chi^2_3$ 独立。对 $v\ge0$，将两个独立标准正态的密度在半径不小于 $\sqrt v$ 的区域作极坐标积分，得到

$$
\mathbb P(V\ge v)=\int_{\sqrt v}^{\infty} r\exp(-r^2/2)\,dr
=\exp(-v/2).
$$

给定 $U$，阈值为 $V\ge(8/3)U$，所以所求概率是 $\mathbb E\exp(-(4/3)U)$。单个标准正态 $G$ 满足 $\mathbb E\exp(-tG^2)=(1+2t)^{-1/2}$（$t\ge0$），由正态密度积分中换元 $u=\sqrt{1+2t}\,g$ 即得。将 $U$ 写成三个独立平方并取乘积，所求 $p$ 值为 $(1+8/3)^{-3/2}=(3/11)^{3/2}$。

</div>

<div data-mb-solution="lm-02-03-answer" data-mb-for="lm-02-03">

**解 2.3。** 第二行是第一行的两倍，右端也满足相同比例。因此 $q=\operatorname{rank}B=1$，原假设的均值空间是 $\{(m,m,m+2,m+2)^\top:m\in\mathbb R\}$。不受限拟合为 $(5,5,9,9)^\top$，$\mathrm{RSS}=4$。按组均值分解残差平方和，受限损失比 $4$ 多

$$
2(m-5)^2+2(m+2-9)^2=4(m-6)^2+4.
$$

所以受限拟合为 $(6,6,8,8)^\top$，$\mathrm{RSS}_0=8$。残差自由度 $\nu=4-2=2$，故 $F=(8-4)/(4/2)=2$。

差值估计为 $9-5=4$，组均值差的权重平方和为 $1/2+1/2=1$，标准误为 $\sqrt{4/2}=\sqrt 2$。检验差值为 $2$ 的 $t$ 值为 $(4-2)/\sqrt 2=\sqrt 2$，其平方与 $F$ 相等。若 $b=(2,5)^\top$，第一行等式会迫使第二行左端取 $4$，因此原假设为空。

</div>

<div data-mb-solution="lm-02-04-answer" data-mb-for="lm-02-04">

**解 2.4。** 八种符号组合等概率。两种同号组合的残差平方和为零，其余六种有 $\bar Y=\pm1/3$。在这些组合下，

$$
\mathrm{RSS}=\sum_{i=1}^3 Y_i^2-3\bar Y^2=3-1/3=8/3.
$$

所以 $\mathrm{RSS}$ 在 $0$、$8/3$ 上的概率分别为 $1/4$、$3/4$。$S^2=\mathrm{RSS}/2$ 的期望为 $(3/4)(4/3)=1$，正好等于误差方差。分母非零时 $S/\sqrt3=2/3$，于是比值为 $+1/2$ 或 $-1/2$。六种组合中两类各三种，所以条件概率各为 $1/2$。这还是一个两点分布。

</div>

<div data-mb-solution="lm-02-05-answer" data-mb-for="lm-02-05">

**解 2.5。** 写 $\delta=Q(\mu-\mu_0)$。定理 2.3 的平方和恒等式与原假设真假无关，故

$$
\mathrm{RSS}_0-\mathrm{RSS}
=\|\delta+\sigma QZ\|^2
=\|\delta\|^2+2\sigma\delta^\top QZ+\sigma^2\|QZ\|^2.
$$

$QZ$ 均值为零，且平方范数由 $q$ 个标准正态平方相加，故该式的期望为 $\|\delta\|^2+q\sigma^2$。命题 2.1 给出 $QZ$ 与 $RZ$ 的独立性，所以平方和差及 $\mathrm{RSS}=\sigma^2\|RZ\|^2$ 依然独立。由于 $\mu-\mu_0\in M=M_0\oplus N$，若 $\mu\notin\mu_0+M_0$ 则 $\delta\ne0$。于是平方和差除以 $\sigma^2$ 的期望严格大于 $q$，与中心 $\chi^2_q$ 的期望不同。

</div>
