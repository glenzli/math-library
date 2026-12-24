# 第二十章　高斯尺拉过一个扁椭球，要看全部方向还是看能量

方差相同的高斯数据像一个球，每个方向都有同样重要的伸缩。如果多数方向的方差非常小，先将数据除以各自的方差尺度、把它们统一成球，再要求全部方向都测准，可能白付不少样本。我们要在原来的尺度里衡量误差。这里有一个关键改动：用高斯过程比较估计两层极值时，为每个输入方向加的共同噪声不再等大，而是按这个方向原先的长度来调。这样既照顾最长的方向，也保留了所有小方向加起来的能量。

## 20.1 每个方向有自己的基准长度

给定半正定矩阵 $\Sigma$，令 $A=\Sigma^{1/2}$、$M=\|A\|_{\rm op}$，$G$ 是 $n\times d$ 独立标准正态矩阵。设 $g\sim N(0,I_n)$、$h\sim N(0,I_d)$，均与 $G$ 独立。记 $\theta_n=E\|g\|$、$W=E\|Ah\|$。对输入单位向量 $u$，$\|GAu\|$ 的分布是 $\|Au\|\|g\|$，故基准是 $\theta_n\|Au\|$，不是把所有方向都同一个常数居中。

定义两个偏差
$$
 D_+=\sup_{\|u\|=1}\big(\|GAu\|-\theta_n\|Au\|\big),\qquad
 D_-=\sup_{\|u\|=1}\big(\theta_n\|Au\|-\|GAu\|\big).
 \tag{20.1}
$$
单个偏差可以为负，但它们的最大值就是统一的绝对误差。$W$ 描述全部方向合起来的尺度，Jensen 给 $W\le\sqrt{\operatorname{tr}\Sigma}$。若 $\Sigma=0$，各偏差皆为零；以下可设 $M>0$。

## 20.2 比较高斯矩阵与两个独立的向量

**定理 20.1（椭球的双向统一伸缩）。** 有 $E D_+,E D_-\le W+M/2$。对每个 $t>0$，以至少 $1-2e^{-t^2/2}$ 的概率，
$$
 \sup_{\|u\|=1}\left|\|GAu\|-\sqrt n\,\|Au\|\right|
 \le \sqrt{\operatorname{tr}\Sigma}+M(t+3/2).
 \tag{20.2}
$$

**证明。** 记 $a=Au$、$b=Av$，用输出球面的单位向量 $w,z$ 标记列。引入独立的标准正态标量 $\gamma$，比较两阵
$$
 X_{u,w}=w^{\mathsf T}Ga+\gamma\|a\|,\qquad
 Y_{u,w}=\|a\|g^{\mathsf T}w+h^{\mathsf T}a .
$$
协方差差是
$$
 K_X(uw,vz)-K_Y(uw,vz)
 =(\|a\|\|b\|-\langle a,b\rangle)(1-\langle w,z\rangle)\ge0.
 \tag{20.3}
$$
同一行 $u=v$ 时差为零，特别是两阵对应坐标的方差相同。因此全阵列最大值用[高斯增量比较](08_gaussian_interpolation_and_comparison.md)时 $X$ 不大于 $Y$（期望意义下）；先按列取最大再按行取最小时，[第十一章的极小极大比较](11_gaussian_rectangular_singular_values.md)给反向不等式。两种比较都可以在每行减去同一个确定数 $\theta_n\|Au\|$：对应的插值证明只须对平滑极值的自变量加入同一个确定偏移，协方差差及偏导符号不变。先在两球面的有限网比较，再把网加密；双线性函数与行尺度都连续，所有极值的绝对值由可积的矩阵或向量范数控制。

在 $X$ 那边取列最大得到 $\|Ga\|+\gamma\|a\|$。固定 $G$ 时，若取行上确界，条件于 $G$ 的期望不小于先令 $\gamma$ 为零再取上确界；若取下确界则反过来。这是上确界的凸性和下确界的凹性，不能把各行不同幅度的噪声从极值里直接提出去。合并两种比较，写 $s=\|g\|-\theta_n$，便有
$$
 E D_+\le E\sup_{\|u\|=1}(s\|Au\|+h^{\mathsf T}Au)
           \le W+M E s_+,\qquad
 E D_-\le W+M E(-s)_+ .
$$
由[高斯 Poincaré 不等式](07_gaussian_lipschitz_concentration.md)，$\operatorname{Var}\|g\|\le1$（可用平滑的范数根式逼近）。$Es=0$，所以两种正部的期望都等于 $E|s|/2\le1/2$。

最后每个 $D_\pm$ 作为 $G$ 的条目函数都是 $M$-Lipschitz，因为对任意 $u$，$\big|\|GAu\|-\|G'Au\|\big|\le M\|G-G'\|_{\mathrm F}$；上确界保持同一差界。对两边各用高斯单侧集中并加总失败概率。又因 $\sqrt{n-1}\le\theta_n\le\sqrt n$，换成 $\sqrt n$ 居中至多再添 $M$（上界由 Jensen，下界由 Poincaré 的方差界）。代入 $W$ 的迹界即得（20.2）。

## 20.3 绝对伸缩误差怎样换成二阶矩误差

对单位 $u$，设 $b=\|Au\|\le M$、$z=\|GAu\|/\sqrt n$。若 $|z-b|\le\delta$，则
$$
 |z^2-b^2|=|z-b|(z+b)\le 2M\delta+\delta^2.
 \tag{20.4}
$$
这控制了所有单位 $u$ 的二次型：$\widehat\Sigma=A G^{\mathsf T}GA/n$ 对应已知均值为零的样本二阶矩，$\Sigma$ 对应总体二阶矩。$\widehat\Sigma-\Sigma$ 可能既有正方向又有负方向，取绝对值后才与算子范数一致。令 $r=\operatorname{tr}\Sigma/\|\Sigma\|_{\rm op}$，定理中的 $\delta$ 可以取 $M(\sqrt r+t+3/2)/\sqrt n$。即使 $d$ 极大，只要长轴之外的总能量有限，绝对误差也可较小。[第二十一章](21_sharp_gaussian_covariance_effective_rank.md)继续问，两项误差中能否省掉哪一项。

如果改为处处控制相对误差 $|z/\|Au\|-1|$，就不能从这里直接得到小界。一旦 $\operatorname{rank}A>n$，截到 $\operatorname{ran}A$ 的 $G$ 有非零核；沿对应方向，正的真实基准会被测成零。这里绝对误差的分母从未换成每个方向自己的长度。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 在比较阵中取 $a=(2,0)$、$b=(-1,0)$，$\langle w,z\rangle=-1/2$。直接算两种协方差及两个过程的增量方差差。再解释为何同一行不受列方向影响。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 设 $d\ge2$，$\Sigma=M^2ee^{\mathsf T}$，$e$ 为单位向量。将 $D_+,D_-$ 以及它们的最大值写成一个高斯长度的函数，并说明为何这个例子中不应出现 $\sqrt d$ 的误差因子。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 若 $\Sigma$ 的非零特征值是 $9,4,1$，其余任意多维均为零，写出失败概率至多 $0.02$ 时定理 20.1 与（20.4）给出的协方差误差界。表达式可以保留平方根与对数。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 取 $A=\operatorname{diag}(1,\eta,\ldots,\eta)$，其中 $0<\eta<1$、$d>n$。给出对任意 $G$ 都成立的、相对于 $\|Au\|$ 的最坏伸缩误差下界。能否同时让 $r$ 任意接近一？

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 若两个确定输入方向给出的去噪两行最大值都相同，行尺度分别为 $0$ 与 $M>0$，且只在这两行比较，算独立共同噪声 $\gamma$ 对期望上、下极值的实际影响。用这个例子解释证明中为何使用 Jensen 而非把噪声直接消掉。

</div>
