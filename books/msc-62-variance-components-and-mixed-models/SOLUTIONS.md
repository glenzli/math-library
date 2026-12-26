# 习题解答

## 第一章　组内读数与批次均值

<div data-mb-solution="varcomp-01-01-answer" data-mb-for="varcomp-01-01">

**解 1.1。** 同一批次的两项共享截距，协方差是 $\tau^2=1$。各项边际方差为 $4+1=5$，故 $\rho=1/5$。平均值在批间与批内的方差贡献分别是 $1/5$ 与 $4/15$，相加得 $7/15$。设同样边际方差的独立有效读数个数为 $n_{\mathrm{eff}}$，由 $5/n_{\mathrm{eff}}=7/15$ 解出 $n_{\mathrm{eff}}=75/7$。也可把 15 除以方差膨胀因子 $1+2/5=7/5$。

</div>

<div data-mb-solution="varcomp-01-02-answer" data-mb-for="varcomp-01-02">

**解 1.2。** 三批均值为 $1,3,4$，总体均值 $8/3$。每批两件与其均值各相差一个单位，故 $W=6$、$M_w=6/3=2$。组间项为

$$
B=2\left[\left(-\frac53\right)^2+\left(\frac13\right)^2+
\left(\frac43\right)^2\right]=\frac{28}3,\qquad M_b=\frac{14}3.
$$

两项矩估计分别为 $2$ 与 $(14/3-2)/2=4/3$，所以组内相关系数的代入估计为 $(4/3)/(2+4/3)=2/5$。

</div>

<div data-mb-solution="varcomp-01-03-answer" data-mb-for="varcomp-01-03">

**解 1.3。** 可依次取

$$
\frac{(1,-1,0,0)}{\sqrt2},\qquad
\frac{(0,0,1,-1)}{\sqrt2},\qquad
\frac{(1,1,-1,-1)}2,\qquad
\frac{(1,1,1,1)}2 .
$$

四向量都长为一，内积两两为零。前两个坐标来自批内误差的标准化差，均值为零、方差为 $\sigma^2$。第三坐标是 $\bar Y_1-\bar Y_2$，均值为零。由两批独立，它的方差为 $2(\tau^2+\sigma^2/2)=\sigma^2+2\tau^2$。第四坐标是 $\bar Y_1+\bar Y_2$，均值为 $2\mu$，方差也为 $\sigma^2+2\tau^2$。最后两个坐标的协方差为两批均值方差之差，等于零；批内差与其批均值误差的协方差也为零。这些坐标联合正态，因此相互独立。前两个坐标的平方和等于 $W$，第三个坐标的平方等于 $2\sum_i(\bar Y_i-\bar Y)^2=B$。

</div>

<div data-mb-solution="varcomp-01-04-answer" data-mb-for="varcomp-01-04">

**解 1.4。** 两个方案的批内贡献都为 $9/24=3/8$。6 批的批间贡献是 $3/6=1/2$，总方差 $7/8$；12 批的批间贡献是 $3/12=1/4$，总方差 $5/8$。前者与后者的比是 $7/5$。若 $\tau^2=0$，批间贡献均为零，两个方案的总方差相同，都是 $3/8$。

</div>

<div data-mb-solution="varcomp-01-05-answer" data-mb-for="varcomp-01-05">

**解 1.5。** 设 $P=I_g-\mathbf1_g\mathbf1_g^{\mathsf T}/g$，并记 $\bar\mu=g^{-1}\sum_i\mu_i$。放在组均值坐标中的向量 $Z=\sqrt m(\bar Y_1,\ldots,\bar Y_g)^{\mathsf T}$ 有均值 $\sqrt m(\mu_1,\ldots,\mu_g)^{\mathsf T}$，协方差为 $\sigma^2 I_g$。投影到 $P$ 的像后，有 $d_b$ 个方差为 $\sigma^2$ 的对比坐标，其均值向量的平方范数为 $m\sum_i(\mu_i-\bar\mu)^2$。因此

$$
\mathbb E(M_b)=\sigma^2+\frac{m}{g-1}\sum_i(\mu_i-\bar\mu)^2.
$$

批内误差坐标和组均值误差坐标仍独立，加确定均值只改变坐标的中心，所以 $W,B$ 仍独立。设 $\Delta=m\sum_i(\mu_i-\bar\mu)^2/\sigma^2$。则 $B/\sigma^2$ 是 $d_b$ 个独立单位方差正态变量的平方和，均值向量的平方范数是 $\Delta$。对单个标准正态 $Z$ 和常数 $a$，$\operatorname{Var}((Z+a)^2)=2+4a^2$，因为 $\operatorname{Var}(Z^2)=2$、$\operatorname{Var}(Z)=1$，而 $\operatorname{Cov}(Z^2,Z)=0$。故该平方和的均值为 $d_b+\Delta$、方差为 $2d_b+4\Delta$。若 $\mu_i$ 不全相同，$\Delta>0$，方差严格超过均值的两倍，排除了任何自由度的中心卡方分布。

</div>

## 第二章　相关系数与方差分量的推断

<div data-mb-solution="varcomp-02-01-answer" data-mb-for="varcomp-02-01">

**解 2.1。** 例题 2.2 给出的分布满足 $1-u=(1+2f_u/3)^{-3/2}$。解出 $f_u=\tfrac32((1-u)^{-2/3}-1)$，因此

$$
l=f_{1/8}=\tfrac32\bigl((8/7)^{2/3}-1\bigr),\qquad
u=f_{7/8}=9/2.
$$

这些读数给 $R=4$，且 $m=2$。由 $l<4<u$，反解下端 $({4/u}-1)/2$ 为负而上端为正。具体地，

$$
C(4)=\left[0,\frac{4-l}{2l}\right],
\qquad
\left[0,\frac{4-l}{4+l}\right]
$$

分别为 $q$ 与 $\rho$ 的置信集。它们都包含 $0$，因为观测值 $4$ 在零方差模型下仍位于中央 75% 的参照区域 $[l,u]$。

</div>

<div data-mb-solution="varcomp-02-02-answer" data-mb-for="varcomp-02-02">

**解 2.2。** 有 $d_w=4$、$d_b=3$。当 $B=15$，$M_w=3$、$M_b=5$，REML 的两个尺度估为 $(3,5)$，给方差分量 $(\sigma^2,\tau^2)$ 的估计 $(3,1)$。普通最大似然比较 $B/g=15/4$ 与 $3$；$15/4>3$，所以也在内点，得到 $(3,(15/4-3)/2)=(3,3/8)$。普通似然保留的共同均值坐标增加了尺度的分母。

当 $B=6$，无论 $B/3$ 还是 $B/4$ 都小于 $M_w=3$，所以两种拟合均令批间方差为零。REML 的池化方差为 $(12+6)/7=18/7$，普通最大似然为 $(12+6)/8=9/4$，各自估计为 $(18/7,0)$ 与 $(9/4,0)$。

</div>

<div data-mb-solution="varcomp-02-03-answer" data-mb-for="varcomp-02-03">

**解 2.3。** 令 $A=(R/u-1)/m$、$D=(R/l-1)/m$，其中 $A\le D$。若 $D\ge0$，求交给 $[\max(0,A),D]$，也就是两端分别取最大值的结果。若 $D<0$，原交集为空，新操作则把两个端点都变成 $0$。条件 $D<0$ 等价于 $R<l$。

在真参数 $q=0$ 时，式（2.2）覆盖零当且仅当 $l\le R\le u$。改报额外加入 $R<l$，于是覆盖当且仅当 $R\le u$。在 $q=0$ 下 $R$ 恰服从参照的 $F$ 分布，所以实际覆盖概率是 $1-\alpha/2$。当真实 $q>0$ 时新加入的集合仍不包含它，对那些参数的覆盖不变。

</div>

<div data-mb-solution="varcomp-02-04-answer" data-mb-for="varcomp-02-04">

**解 2.4。** 定理 1.1 给独立的 $Z=\sqrt{gm}(\bar Y-\mu)/\sqrt\lambda\sim N(0,1)$ 和 $B/\lambda\sim\chi^2_{d_b}$。因此

$$
\frac{\bar Y-\mu}{\sqrt{M_b/(gm)}}=
\frac{Z}{\sqrt{(B/\lambda)/d_b}}\sim t_{d_b}.
$$

若记 $t_{u,\nu}$ 为自由度 $\nu$ 的 Student 分位数，置信区间为 $\bar Y\ \pm\ t_{1-\alpha/2,g-1}\sqrt{M_b/(gm)}$。若以 $M_w$ 替代，$W/\sigma^2\sim\chi^2_{d_w}$ 也独立于 $Z$，但此时统计量是

$$
\sqrt{\lambda/\sigma^2}\,\frac{Z}{\sqrt{(W/\sigma^2)/d_w}} .
$$

它是放大 $\sqrt{1+mq}$ 倍的 $t_{d_w}$。特别在 $\tau^2=0$ 时放大因子为一；有批间变异时只用组内均方会漏掉这个未知尺度。

</div>

<div data-mb-solution="varcomp-02-05-answer" data-mb-for="varcomp-02-05">

**解 2.5。** 在题设三个坐标中，均值向量为 $\mu(1,1,\sqrt2)$，两个对比都与它正交。三个坐标独立，方差依次为 $\sigma^2+\tau^2,\sigma^2+\tau^2,\sigma^2+2\tau^2$。故第一个对比的方差为 $s_1=\sigma^2+\tau^2$。第二个对比用到三个坐标的平方系数 $1/4,1/4,1/2$，方差为 $s_2=\sigma^2+3\tau^2/2$。两对比的协方差中，前两个坐标的贡献互相抵消，第三个的贡献为零，因此协方差为零。二者联合正态，故独立。

于是平方和的期望为 $s_1+s_2$，方差为 $2(s_1^2+s_2^2)$。若它分布为 $c\chi^2_2$，期望要求 $c=(s_1+s_2)/2$，其方差便是 $4c^2=(s_1+s_2)^2$。真实方差多出 $(s_1-s_2)^2$，在 $\tau^2>0$ 时严格为正。因此没有这样的共同尺度。

</div>
