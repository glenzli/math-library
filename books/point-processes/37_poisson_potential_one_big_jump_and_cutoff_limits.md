# 第三十七章　总读数偶尔特别大，是一个点造成的还是许多点一起造成的

上一章的幂核泊松和没有有限均值。若发现总读数远超平常，它会不会只是碰巧有很多中等贡献堆在一起？先证明大读数由一份大贡献主导，再给近处核设置一个上限。加了上限后，控制读数形状的是这个平顶范围里平均有几份点：该数趋零时仍能看到稳定律，趋无穷时用另一套尺度看到正态波动。

## 37.1 最大单份贡献解释总和的高尾

沿用[上一章](36_singular_poisson_potentials_and_stable_laws.md)的记号：贡献点的强度为 $c\alpha y^{-1-\alpha}dy$，$0<\alpha<1$；$I$ 为总和，$J$ 为最大一份。

**定理 37.1（一次超大贡献的尾部等价）。** 当 $u\to\infty$，
$$
 \mathbb P(I>u)\sim\mathbb P(J>u)\sim cu^{-\alpha}.
 \tag{37.1}
$$
而且对任意 $0<\delta<1$，
$$
 \mathbb P(J/I\le 1-\delta\mid I>u)\longrightarrow0 .
 \tag{37.2}
$$

**证明。** 下界来自 $I\ge J$ 和 $\mathbb P(J>u)=1-e^{-cu^{-\alpha}}$。作上界时固定 $0<\eta<1/2$ 及 $0<\epsilon<\eta$，记 $S_{\le \epsilon u}$ 为全部不超过 $\epsilon u$ 的贡献之和。若 $I>u$、$J\le(1-\eta)u$，且超过 $\epsilon u$ 的贡献至多一份，则 $S_{\le\epsilon u}>\eta u$。于是
$$
 \mathbb P(I>u)\le \mathbb P(J>(1-\eta)u)
       +\mathbb P(N((\epsilon u,\infty))\ge2)
       +\mathbb P(S_{\le\epsilon u}>\eta u).
$$
中项最多为 $\tfrac12(c(\epsilon u)^{-\alpha})^2$，由泊松计数的二阶阶乘矩给出。末项由 Markov 不等式与小贡献的均值积分至多为
$$
 \frac{c\alpha}{(1-\alpha)\eta}\epsilon^{1-\alpha}u^{-\alpha}.
$$
乘 $u^\alpha$ 后先让 $u\to\infty$，再依次让 $\epsilon\downarrow0$ 与 $\eta\downarrow0$。中项先趋零，末项随后可任意小，首项的极限从 $c(1-\eta)^{-\alpha}$ 降到 $c$，得（37.1）。

若 $I>u,J\le(1-\delta)I$，且超过 $\epsilon u$ 的贡献至多一份，那么小贡献之和至少是 $I-J\ge\delta I>\delta u$。故这一联合事件用同样的第二、三项控制（将 $\eta$ 换成 $\delta$）。先对 $u$ 取上极限，再让 $\epsilon$ 趋零，得到它的概率为 $o(u^{-\alpha})$。除以（37.1）便得（37.2）。

整个点图里仍可能有无穷多份贡献。（37.2）只关心总读数异常大时最大一份所占的比例，并没有把每一个样本的剩余部分设为零。若标记恒等于 1，最大的正是最近那一个点的贡献；若标记随机，则它未必最近。

## 37.2 近核截平以后，平均数与方差恢复有限

为观察截平效果，本节改用确定标记 $M\equiv1$，保持 $\beta>d$。设 $a>0$，令核在距离 $a$ 以内不再增加：
$$
 I_{\lambda,a}=\sum_{z\in\eta_\lambda}(a\vee\|z\|)^{-\beta},
 \qquad a\vee r=\max(a,r).
$$
写 $f(z)=(1\vee\|z\|)^{-\beta}$ 和 $h=\lambda a^d$。改变长度单位 $z\mapsto z/a$，强度变为 $h$，每份贡献放大系数为 $a^{-\beta}$，从而
$$
 I_{\lambda,a}\ \overset{d}{=}\ a^{-\beta}J_h^{\rm flat},
 \qquad J_h^{\rm flat}=\sum_{z\in\eta_h}f(z).
 \tag{37.3}
$$
单位球中的平均点数是 $v_d h$，因此 $h$ 衡量平顶区对一张典型点图是否真正可见。对 $p\ge1$，将球内常数和球外积分分开，积出
$$
 A_p=\int_{\mathbb R^d}f(z)^p\,dz
 =v_d\left(1+\frac{d}{p\beta-d}\right).
$$
由泊松和的均值、方差公式，
$$
 \mathbb E I_{\lambda,a}=\lambda a^{d-\beta}A_1,\qquad
 \operatorname{Var}(I_{\lambda,a})=\lambda a^{d-2\beta}A_2.
 \tag{37.4}
$$
每个正的 $a$ 都能把均值与方差变成有限量，但当 $a\downarrow0$ 时不能用这些矩量直接推断未截平分布。

## 37.3 稀平顶和密平顶的两个极限

**定理 37.2（截平尺度的分界）。** 令 $(\lambda,a)$ 沿任意正数序列变化，仍写 $h=\lambda a^d$。
1. 若 $h\to h_0\in[0,\infty)$，则 $\lambda^{-\beta/d} I_{\lambda,a}$ 依分布趋向单位强度下的 $I_{1,h_0^{1/d}}$。$h_0=0$ 时按未截平和理解，极限为（36.3）的稳定律，其中 $c=v_d$。
2. 若 $h\to\infty$，则用（37.4）中心化并除以标准差的 $I_{\lambda,a}$ 依分布趋向标准正态。

**证明。** 对第一项，改用单位平均密度的长度单位 $z\mapsto \lambda^{1/d}z$。于是
$$
 \lambda^{-\beta/d}I_{\lambda,a}
      \ \overset{d}{=}\ I_{1,\lambda^{1/d}a}=I_{1,h^{1/d}}.
$$
在右边固定同一张单位强度点图。因原点几乎必然无点，每一个核值在 $h\to h_0$ 时连续；绝对上界是未截平贡献，其和由定理 36.2 几乎必然有限。对这个可数和用支配收敛，得到同一张图下几乎必然收敛，从而得左边的分布结论。$h_0>0$ 时极限保留正截平半径，并不等于未截平和。

对第二项，在（37.3）中考虑 $(J_h^{\rm flat}-hA_1)/\sqrt h$。对任意实数 $t$，其特征函数是下式的指数：
$$
 h\int_{\mathbb R^d}
  \left\{\exp\big(it f(z)/\sqrt h\big)-1-it f(z)/\sqrt h\right\}\,dz .
$$
可先在有限位置窗对泊松点数条件化，再利用 $\int f<\infty$ 放开窗。对指数中的积分，二阶 Taylor 项恰为 $-t^2 A_2/2$，积分余项的绝对值至多 $|t|^3 A_3/(6\sqrt h)$，所以特征函数逐点趋于方差 $A_2$ 的正态特征函数。由特征函数连续性定理，除以 $\sqrt{A_2}$ 得标准正态；再由（37.3）还原，即（37.4）的那套中心化及标准差。

因此“平顶缩小”和“点变多”不能只说哪一个先发生，也不能用同一归一化描述所有情况。稀平顶时，典型图可能根本碰不到平顶，却仍有少量事件让均值很大；密平顶时，大量有界贡献才在中心化后给出平方根波动。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 对 $\alpha=1/2,c=2$，写出 $\mathbb P(I>u)$ 的首项。证明在已经知道 $I>u$ 时，条件概率 $\mathbb P(J\le u\mid I>u)$ 趋零。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 取 $d=1,\beta=2$，求（37.4）的均值、方差，写出密平顶极限的中心化和归一化。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 用（37.4）求截平总和的标准差与均值之比，作成关于 $h$ 的公式。这一比值在稀平顶中发散，是否与在分布尺度上得到稳定极限矛盾？

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 令 $d=2,\beta=4,\lambda_n=n^2,a_n=n^{-\kappa}$，其中 $\kappa>0$。分别指出 $\kappa<1$、$\kappa=1$、$\kappa>1$ 的极限类型和归一化。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 给定 $I>u$ 以后，证明对每个 $x\ge1$，$\mathbb P(J/u>x\mid I>u)\to x^{-\alpha}$。计算中使用的是（37.1）还是需要（37.2）？

</div>
