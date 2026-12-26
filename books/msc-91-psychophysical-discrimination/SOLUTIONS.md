# 习题解答

## 第一章　分辨度、判准与先验

<div data-mb-solution="solution-gaussian-discrimination-standardize-rates" data-mb-for="gaussian-discrimination-standardize-rates">

**练习 1.1 解答。** 均值相差 $2-(-1)=3$，共同标准差为 $3/2$，所以 $d'=2$。两均值的中点恰是 $1/2$，等于阈值，故 $c=0$。由定理 1.1，$F=\Phi(-1)\approx0.1587$，$H=\Phi(1)\approx0.8413$。

</div>

<div data-mb-solution="solution-gaussian-discrimination-recover-criterion" data-mb-for="gaussian-discrimination-recover-criterion">

**练习 1.2 解答。** 正态分位数为 $z_H=3/2$、$z_F=-1/2$，故 $d'=2$、$c=-1/2$。当 $\mu_0=0,\sigma=2$ 时，$\mu_1=\mu_0+\sigma d'=4$。相应的中点为 $2$，阈值为 $2+\sigma c=1$。

若没有校准，可以任取 $\mu_0\in\mathbb R$ 和 $\sigma>0$，再令 $\mu_1=\mu_0+2\sigma$、$\tau=\mu_0+\sigma/2$。由相同的 $d',c$ 仍得到同样的反应率。故绝对单位和原点不能从这两种反应率恢复。

</div>

<div data-mb-solution="solution-gaussian-discrimination-asymmetric-cost" data-mb-for="gaussian-discrimination-asymmetric-cost">

**练习 1.3 解答。** $d'=2$，错误加权的比为

$$
\frac{(1-\pi_1)L_{\rm F}}{\pi_1L_{\rm M}}
=\frac{(2/3)\cdot 2}{(1/3)\cdot 1}=4.
$$

因此 $c_*=(\ln4)/2=\ln2$，阈值为 $1+\ln2$。先验各半且错误代价相同时，$c_*=0$、阈值为 $1$。现在阈值提高，$d'$ 固定，所以 $d'/2-c$ 和 $-d'/2-c$ 都减小。由 $\Phi$ 严格递增可知命中率和虚报率都变小。

</div>

<div data-mb-solution="solution-gaussian-discrimination-roc-symmetry" data-mb-for="gaussian-discrimination-roc-symmetry">

**练习 1.4 解答。** $F=1/2$ 时 $z_F=0$，z 坐标之差为 $d'$，故 $z_H=d'$，即 $H=\Phi(d')$。

一般地，$H+F=1$ 等价于 $H=1-F=\Phi(d'/2+c)$。但 $H=\Phi(d'/2-c)$。用 $\Phi$ 的严格单调性比较参数，等式成立当且仅当 $d'/2-c=d'/2+c$，也就是 $c=0$。

</div>

<div data-mb-solution="solution-gaussian-discrimination-same-accuracy" data-mb-for="gaussian-discrimination-same-accuracy">

**练习 1.5 解答。** 模型一的正确率为 $\Phi(1/2)$。由定理 1.1 和正态对称性，模型二的正确率为

$$
A(c)=\frac{\Phi(1-c)+\Phi(1+c)}{2}.
$$

$A(0)=\Phi(1)>\Phi(1/2)$，而 $c$ 趋于正无穷时 $A(c)$ 趋于 $1/2<\Phi(1/2)$。所以由连续性存在一个正的 $c$ 使 $A(c)=\Phi(1/2)$。进一步，

$$
A'(c)=\frac{\varphi(1+c)-\varphi(1-c)}2.
$$

当 $c>0$，$(1+c)^2-(1-c)^2=4c>0$，所以 $\varphi(1+c)<\varphi(1-c)$。于是 $A$ 在正半轴严格递减，所求正判准唯一。

</div>

## 第二章　二选一强迫选择

<div data-mb-solution="solution-forced-choice-sqrt-two" data-mb-for="forced-choice-sqrt-two">

**练习 2.1 解答。** 两读数条件独立且等方差，所以差的标准差为单读数标准差的 $\sqrt2$ 倍。二选一的正确率是 $\Phi(\sqrt2/\sqrt2)=\Phi(1)\approx0.8413$。一份读数的居中判准给 $H=\Phi(\sqrt2/2)$ 和 $1-F=\Phi(\sqrt2/2)$。先验各半，正确率仍为这个共同值，即 $\Phi(1/\sqrt2)\approx0.7602$。

</div>

<div data-mb-solution="solution-forced-choice-correlation-bias" data-mb-for="forced-choice-correlation-bias">

**练习 2.2 解答。** 当 $\rho=1/2$ 时，$\sqrt{2(1-\rho)}=1$，所以 $P_{\rm c}=\Phi(1)$。当 $\rho=-1/2$ 时，根号中的数为 $3$，所以 $P_{\rm c}=\Phi(1/\sqrt3)$。若强行按独立模型换算，将分别得到 $\sqrt2$ 和 $\sqrt{2/3}$。实际边际分辨度在两种情形下都等于 $1$，因为相关系数并未改动单个读数的边际分布。

</div>

<div data-mb-solution="solution-forced-choice-unequal-slot-prior" data-mb-for="forced-choice-unequal-slot-prior">

**练习 2.3 解答。** 令两个位置条件下的联合密度为 $q_1,q_2$。等误判代价时，报告第一位置的错误贡献密度为 $(1-\omega)q_2$，报告第二位置的错误贡献密度为 $\omega q_1$。选较小者，等价于 $\ln(q_1/q_2)\ge\ln((1-\omega)/\omega)$ 时报告第一位置。定理 2.1 的似然比计算给 $\ln(q_1/q_2)=d'(y_1-y_2)/\sigma$，因此第一位置获选的条件为

$$
y_1-y_2\ge\frac{\sigma}{d'}\ln\frac{1-\omega}{\omega}.
$$

当 $\omega=3/4$ 时右端为 $-(\sigma/d')\ln3$。先验更高的位置在读数稍低于另一位置时仍有机会被选中。

</div>

<div data-mb-solution="solution-forced-choice-blind-position-guess" data-mb-for="forced-choice-blind-position-guess">

**练习 2.4 解答。** 两位置各半时，猜中率是 $\frac12\cdot\frac35+\frac12\cdot\frac25=1/2$。先验改为 $3/4$ 时，猜中率是 $\frac34\cdot\frac35+\frac14\cdot\frac25=11/20$。一般地，报告第一位置的概率 $q$ 可在 $[0,1]$ 内选择，此先验下正确率为 $\frac34q+\frac14(1-q)=\frac14+\frac12q$。它在 $q=1$ 达到最大值 $3/4$，对应总报告第一位置。

</div>

<div data-mb-solution="solution-forced-choice-unequal-variances" data-mb-for="forced-choice-unequal-variances">

**练习 2.5 解答。** 将两读数分别写为 $\mu_1+\sigma_1V$ 和 $\mu_0+\sigma_0U$，其中 $U,V$ 为独立标准正态。与定理 2.1 一样，根据旋转对称性，$\sigma_1 V-\sigma_0 U$ 除以 $\sqrt{\sigma_1^2+\sigma_0^2}$ 后服从标准正态。求差为正的概率得到

$$
\mathbb P(\widehat S=S)
=\Phi\left(\frac{\mu_1-\mu_0}{\sqrt{\sigma_1^2+\sigma_0^2}}\right).
$$

两读数的分布是条件于信号位置指定的，在两个位置下的差值分布相同，所以这是总体正确率。代入题设数值，分子为 $3$、分母为 $5$，正确率为 $\Phi(3/5)\approx0.7257$。

</div>

## 第三章　变方差、失误与可辨识性

<div data-mb-solution="solution-zroc-two-operating-points" data-mb-for="zroc-two-operating-points">

**练习 3.1 解答。** 两个 $(z_F,z_H)$ 分别为 $(-1,0)$ 与 $(0,1/2)$。所以截距 $a=1/2$、斜率 $b=(1/2-0)/(0-(-1))=1/2$。利用定理 3.1，$\sigma_1=\sigma_0/b=2$，$\mu_1=\mu_0+a\sigma_1=1$。阈值由 $\tau=\mu_0-\sigma_0 z_F$ 恢复，依次为 $1$ 和 $0$。两点的分位数差分别为 $1$ 和 $1/2$。

</div>

<div data-mb-solution="solution-zroc-single-operating-point" data-mb-for="zroc-single-operating-point">

**练习 3.2 解答。** $z_F=-1$ 且 $\mu_0=0,\sigma_0=1$，所以 $\tau=1$。要满足 $z_H=1/2$，只须 $\mu_1=1+\sigma_1/2$。可取 $(\mu_1,\sigma_1)=(3/2,1)$ 和 $(2,2)$，在 $\tau=1$ 处给同一组率。

若把阈值同时改为 $0$，两模型都给 $F=\Phi(0)$，但命中率分别为 $\Phi(3/2)$ 和 $\Phi(1)$。它们因 $\Phi$ 严格递增而不同，故另一个阈值可以区分这两个特定模型。

</div>

<div data-mb-solution="solution-zroc-known-lapse-correction" data-mb-for="zroc-known-lapse-correction">

**练习 3.3 解答。** 混合率的共同加项为 $\lambda q=1/20$，原模型的权重为 $1-\lambda=4/5$。所以

$$
F=\frac{1/4-1/20}{4/5}=\frac14,\qquad
H=\frac{13/20-1/20}{4/5}=\frac34.
$$

$H+F=1$，在等方差模型中给出 $c=0$。分辨度为 $d'=2\Phi^{-1}(3/4)$。原理论率在 $(0,1)$ 内时，混合率必在 $(1/20,\,1/20+4/5)=(1/20,17/20)$ 内。

</div>

<div data-mb-solution="solution-zroc-forced-choice-lapse-nonidentification" data-mb-for="zroc-forced-choice-lapse-nonidentification">

**练习 3.4 解答。** 若 $\lambda=0$，则通常分支的正确率为 $P_{\rm c}=3/4$，对应 $d'=\sqrt2\,\Phi^{-1}(3/4)$。若 $\lambda=1/4$，

$$
P_{\rm c}=\frac{3/4-1/8}{3/4}=\frac56,
$$

所以基础分辨度为 $d'=\sqrt2\,\Phi^{-1}(5/6)$。两者不同，因为 $\Phi^{-1}$ 严格递增。但混合后的每一次正确率均为 $3/4$；在独立试次条件下，答对总数在两模型中均为参数 $n,3/4$ 的二项分布。仅用该总数不能区分它们。

</div>

<div data-mb-solution="solution-zroc-empirical-endpoints" data-mb-for="zroc-empirical-endpoints">

**练习 3.5 解答。** 有信号组两次都命中的概率是 $(4/5)^2$，无信号组两次都不虚报的概率也是 $(4/5)^2$。独立性给联合概率 $(4/5)^4=256/625$。

由这次数据得到的经验率为 $\widehat H=1$、$\widehat F=0$，而 $\Phi^{-1}$ 的定义域是开区间 $(0,1)$，在端点没有有限值。因此经验端点不能直接给出有限的分辨度与判准。若改用 $H=3/4,F=1/4$，同一数据的概率是 $(3/4)^4=81/256>0$。有限观测允许两种不同的理论反应率。

</div>
