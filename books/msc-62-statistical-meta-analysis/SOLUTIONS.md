# 习题解答

## 第一章　共同效应与加权平方和

<div data-mb-solution="ma-01-01-answer" data-mb-for="ma-01-01">

**解 1.1。** 反方差权重为 $(1,1/2,1/8)$，总权重 $W=13/8$，加权和为 $2+1/2+5/8=25/8$。所以 $\widehat\mu=25/13$、$\operatorname{Var}(\widehat\mu)=8/13$。简单平均将三个方差之和除以 $3^2$，方差为 $(1+2+8)/9=11/9$。

原加权平方和为 $4+1/2+25/8=61/8$。因此

$$
Q=\frac{61}{8}-\frac{(25/8)^2}{13/8}
=\frac{21}{13}.
$$

共同效应设定下 $Q$ 有 $3-1=2$ 个自由度。用第一章在平面极坐标下得到的上尾公式，观测值的上尾概率为 $\exp(-21/26)$。

</div>

<div data-mb-solution="ma-01-02-answer" data-mb-for="ma-01-02">

**解 1.2。** 两数平均的方差为 $(1+1+2\rho)/4=(1+\rho)/2$。差值 $Y_1-Y_2$ 服从均值零、方差 $2(1-\rho)$ 的正态，所以 $Q=(Y_1-Y_2)^2/2$ 服从 $(1-\rho)\chi^2_1$。

独立模型给平均值的方差 $1/2$、给平方和的参考分布 $\chi^2_1$。共享噪声使平均值更不稳定，却会使两项研究相减时的波动变小，这两处公式分别按不同方向改变。

</div>

<div data-mb-solution="ma-01-03-answer" data-mb-for="ma-01-03">

**解 1.3。** 对任一组 $g\in\{A,B\}$，记 $W_g=\sum_{i\in g}w_i$、$\widehat\mu_g=\sum_{i\in g}w_iY_i/W_g$，并写 $Q_g=\sum_{i\in g}w_i(Y_i-\widehat\mu_g)^2$。将两组的加权和相加，得

$$
\widehat\mu=\frac{W_A\widehat\mu_A+W_B\widehat\mu_B}{W_A+W_B}.
$$

展开每个 $Y_i-\widehat\mu=(Y_i-\widehat\mu_g)+(\widehat\mu_g-\widehat\mu)$ 的平方。因为 $\sum_{i\in g} w_i(Y_i-\widehat\mu_g)=0$，交叉项消去，故

$$
\begin{aligned}
Q&=Q_A+Q_B+W_A(\widehat\mu_A-\widehat\mu)^2+W_B(\widehat\mu_B-\widehat\mu)^2\\
&=Q_A+Q_B+\frac{W_AW_B}{W_A+W_B}(\widehat\mu_A-\widehat\mu_B)^2.
\end{aligned}
$$

共同效应下，两组估计独立高斯且均值都是 $\mu$。差值方差为 $1/W_A+1/W_B$，恰等于最后一项系数的倒数。因此组间项服从 $\chi^2_1$。因为每组估计独立于本组平方和，且两组数据独立，组间项还与两个组内项联合独立。单研究组的组内平方和恒为零，分解仍成立。

</div>

<div data-mb-solution="ma-01-04-answer" data-mb-for="ma-01-04">

**解 1.4。** 由反方差公式，

$$
\widehat\mu=\frac{v_2Y_1+v_1Y_2}{v_1+v_2}.
$$

记 $D=Y_1-Y_2$。两个残差分别为 $v_1D/(v_1+v_2)$ 和 $-v_2D/(v_1+v_2)$。将其平方各除以相应方差再相加，得 $Q=D^2/(v_1+v_2)$。由独立性，

$$
\operatorname{Cov}(\widehat\mu,D)
=\frac{v_2v_1-v_1v_2}{v_1+v_2}=0.
$$

题给观测的 $D=4$，因此 $Q=16/5$。共同效应下 $D/\sqrt5$ 服从标准正态，故上尾概率为 $2[1-\Phi(4/\sqrt5)]$，其中 $\Phi$ 是标准正态分布函数。

</div>

<div data-mb-solution="ma-01-05-answer" data-mb-for="ma-01-05">

**解 1.5。** $Q$ 是 $k-1$ 个独立标准正态的平方和，故 $\mathbb E Q=k-1$，附加项的期望为零。若 $G$ 为标准正态、$\phi$ 为其密度，$\phi'(x)=-x\phi(x)$。分部积分得

$$
\mathbb E G^4=-\int_{\mathbb R}x^3\phi'(x)\,\mathrm dx
=3\int_{\mathbb R}x^2\phi(x)\,\mathrm dx=3,
$$

其中边界项因 $x^3\phi(x)\to0$ 而消失。所以 $\operatorname{Var}(G^2)=3-1=2$，由独立平方项相加得 $\operatorname{Var}(Q)=2(k-1)$。定理 1.3 保证 $\widehat\mu$ 与 $Q$ 独立，故

$$
\operatorname{Var}(T)=\frac1W+2c^2(k-1).
$$

由于题设 $k\ge2$，非零 $c$ 都使方差严格增大。

</div>

## 第二章　研究间异质性与预测

<div data-mb-solution="ma-02-01-answer" data-mb-for="ma-02-01">

**解 2.1。** 原权重为 $(1,1/2,1/8)$，故 $W=13/8$、$\sum_iw_i^2=81/64$。因此

$$
C=\frac{13}{8}-\frac{81/64}{13/8}=\frac{11}{13}.
$$

习题 1.1 已得 $Q=21/13$，故 $\widetilde t=(21/13-2)/(11/13)=-5/11$，截零后 $\widehat t=0$。

若另设模型中的 $t=1$ 已知，则调整权重为 $(1/2,1/3,1/9)$，和为 $17/18$。加权观测和是 $1+1/3+5/9=17/9$，所以 $\widehat\mu_t=2$，方差为 $18/17$。

</div>

<div data-mb-solution="ma-02-02-answer" data-mb-for="ma-02-02">

**解 2.2。** $W=2$、$\sum_i w_i^2=2$，故 $C=1$。在 $t=0$ 时，$Q\sim\chi^2_1$，有与 $G^2$ 相同的分布。因此 $\widehat t=(Q-1)_+$ 与 $(G^2-1)_+$ 同分布。密度 $\phi$ 对称且 $\phi'(x)=-x\phi(x)$，故

$$
\mathbb E\widehat t
=2\int_1^\infty(x^2-1)\phi(x)\,\mathrm dx
=2[-x\phi(x)]_1^\infty
=2\phi(1).
$$

末步用 $x\phi(x)\to0$。因为真实参数是零，这个正数也是截零估计在该模型下的偏差。

</div>

<div data-mb-solution="ma-02-03-answer" data-mb-for="ma-02-03">

**解 2.3。** $t=1$ 时权重为 $1/2,1/4$，总权重 $3/4$。所以 $\widehat\mu_t=(1/2+1)/(3/4)=2$，方差为 $4/3$。记 $z=z_{1-\alpha/2}$。按所预测的量分别加入所需方差，三个区间依次为

$$
\begin{aligned}
\mu\text{ 的置信区间}&\quad 2\pm z\sqrt{4/3},\\
\Theta_\star\text{ 的预测区间}&\quad 2\pm z\sqrt{7/3},\\
Y_\star\text{ 的预测区间}&\quad 2\pm z\sqrt{13/3}.
\end{aligned}
$$

第二行比第一行多计研究间方差 $1$，第三行再加入新研究内方差 $2$。

</div>

<div data-mb-solution="ma-02-04-answer" data-mb-for="ma-02-04">

**解 2.4。** 真实 $t=1$ 时，$Y_1,Y_2$ 独立服从 $N(\mu,2)$。正交变换给出两数平均与两数之差独立。此时原 $Q=(Y_1-Y_2)^2/2$ 与 $2G^2$ 同分布，其中 $G$ 为标准正态。$C=1$，故

$$
\mathbb P(\widehat t=0)=\mathbb P(Q\le1)
=\mathbb P(|G|\le1/\sqrt2)=2\Phi(1/\sqrt2)-1 .
$$

该事件只由差值决定，与中心 $\bar Y$ 独立，也与新潜在效应独立。因此给定该事件，预测误差 $\Theta_\star-\bar Y$ 仍服从 $N(0,2)$，其方差是新效应方差 $1$ 与中心方差 $2/2=1$ 的和。

写 $z=z_{1-\alpha/2}$。在 $\widehat t=0$ 时，代入式半宽为 $z/\sqrt2$。再除以真实预测误差的标准差 $\sqrt2$，条件覆盖率为 $2\Phi(z/2)-1$，严格低于 $1-\alpha$。这个比较只针对截成零的条件事件。

</div>

<div data-mb-solution="ma-02-05-answer" data-mb-for="ma-02-05">

**解 2.5。** 写 $U_j=\Theta_{\star j}-\mu$（$j=1,2$）和 $V=\widehat\mu_t-\mu$。三个量相互独立且中心化，$U_j$ 的方差为 $t$，$V$ 的方差为 $1/W_t$。两个预测误差为 $U_1-V$ 与 $U_2-V$，故

$$
\operatorname{Cov}(U_1-V,U_2-V)=\operatorname{Var}(V)=1/W_t.
$$

两边的误差方差均为 $t+1/W_t$，因此相关系数为 $1/(1+t W_t)$。在习题 2.3 中 $t=1$、$W_t=3/4$，相关系数为 $4/7$。两个新潜在效应本来独立，预测误差由于使用同一个估计中心而相关。

</div>
