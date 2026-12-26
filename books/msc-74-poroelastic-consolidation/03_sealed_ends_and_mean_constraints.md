# 第三章　封闭排水端时的平均约束

封闭一根含流体的杆，使两端都不能排水，然后指定两端位移之差。这时可以有内部流动，然而流体总储量只能保持原值。局部压力起伏会消散，压力的全杆平均值则另受总储量约束。为分清这两条规律，本章先从位移条件消去未知的端部应力，再分别求平均和非平均的方程。

## 3.1　消去应力会引入压力平均值

用 $\bar g=L^{-1}\int_0^Lg\,dx$ 表示空间平均。给定平均应变 $b(t)=\bar e(t)=(u(L,t)-u(0,t))/L$。两端封闭，故 $q(0,t)=q(L,t)=0$。由[第一章](01_equations_storage_and_energy.md)的应力平衡，$\sigma$ 不依赖位置。对本构关系求平均再代回，得到

$$
\sigma=Eb-\alpha\bar p,\qquad
e=b+\frac{\alpha}{E}(p-\bar p). \tag{3.1}
$$

记 $\gamma=\alpha^2/E$、$S=c_0+\gamma$。于是

$$
\zeta=\alpha b+Sp-\gamma\bar p,\qquad
S p_t-\gamma\dot{\bar p}-\kappa p_{xx}=-\alpha\dot b. \tag{3.2}
$$

与给定应力的式 (1.3) 相比，这次局部压力时间导数之外还有全杆平均值的导数。该项来自固定位移差下应力对压力平均的调整。

## 3.2　平均值与起伏满足两条方程

**定理 3.1（封闭端下的平均约束）。** 在 (3.2) 中令 $\widetilde p=p-\bar p$。若两端封闭，则

$$
c_0\dot{\bar p}=-\alpha\dot b,\qquad
S\widetilde p_t=\kappa\widetilde p_{xx},
\qquad \widetilde p_x(0,t)=\widetilde p_x(L,t)=0. \tag{3.3}
$$

若 $c_0>0$，平均压力由初值和给定的 $b(t)$ 唯一确定，起伏按正的 Neumann 波数衰减。

**证明。** 对 (3.2) 取平均。因 $\kappa>0$、两端 $q=0$，所以 $p_x$ 两端为零，$p_{xx}$ 的积分为零。余下的是 $(S-\gamma)\dot{\bar p}=-\alpha\dot b$，而 $S-\gamma=c_0$。把压力分成平均和起伏，再从 (3.2) 减去平均方程，得到第二式。$\bar{\widetilde p}=0$，因而其 Neumann 余弦展开只有 $n\ge1$ 的空间波数 $n\pi/L$，按扩散系数 $\kappa/S$ 衰减。每个固定时间的系数和衰减可用第二章同样的 Parseval 论证核对。$\square$

令 $\Pi p=\bar p$，把平均值视作常值函数。式 (3.2) 的时间导数由算子 $S I-\gamma\Pi$ 作用。分解成平均与起伏后，其二次型为

$$
\int_0^L p(SI-\gamma\Pi)p\,dx
=S\int_0^L(p-\bar p)^2dx+c_0L(\bar p)^2 .
$$

这说明起伏带有储量系数 $S$，而整个杆的平均模式只带有 $c_0$。例如在 $c_0>0$、$b$ 不变时，若初始压力是常量加一个余弦模态，常量部分保持不变，余弦模态逐渐衰减。

## 3.3　直接储量为零时的相容性

若 $c_0=0$，由 (3.3) 的第一式及 $\alpha>0$ 必须有 $\dot b=0$。所以在这个完全封闭模型中，此时可以给定一个固定的平均应变，却不能给定任意随时间变化的平均应变。积分守恒下，$\int_0^L\zeta\,dx=\alpha L b$，这个量必须保持不变。

若取固定的 $b$，起伏方程仍然有正系数 $S=\gamma$。它从零均值初值决定 $\widetilde p$。然而 (3.2) 中的均匀压力时间导数抵消了，故模型没有决定 $\bar p(t)$。给压力加任意只依赖时间的常量，$(p-\bar p)$ 不变，通量和应变也不变；由 (3.1)，满足端部位移所需的应力反力会随之改变。若要在这个边界问题中指定某个压力或反力读数，需要另给相应条件。

## 习题

<div data-mb-exercise="poro-storage-operator-quadratic-form">

**3.1　区分两个储量系数。** 从式 (3.2) 推导算子 $S I-\gamma\Pi$ 的二次型。判断它在 $c_0>0$ 和 $c_0=0$ 时各是否正定，并说明零方向。

</div>

<div data-mb-exercise="poro-sealed-linear-mean-strain">

**3.2　封闭端的线性位移历史。** 取 $c_0=1/2,\alpha=1$，$b(t)=b(0)-t/4$，初始平均压力为 $p_*$。求 $\bar p(t)$，解释符号。

</div>

<div data-mb-exercise="poro-sealed-one-cosine-mode">

**3.3　常量与一个余弦模。** 固定 $b=b_0$，$c_0>0$，初值 $p_0(x)=P+A\cos(\pi x/L)$。写出 $p,e,\sigma$ 的表达式。

</div>

<div data-mb-exercise="poro-sealed-zero-storage-compatibility">

**3.4　零储量的平均相容例。** 在 $c_0=0$、两端封闭时，试令 $b(t)=b_0+t$。由总储量恒等式给出矛盾。再对常量 $b$ 写出随时间加一个常量压力时，应力反力怎样变化。

</div>

<div data-mb-exercise="poro-nonzero-flux-mean-balance">

**3.5　给定两个端部通量。** 取 $c_0>0$。若两端允许指定非零通量 $q(0,t),q(L,t)$，仍给定平均应变 $b(t)$。仅用总储量守恒求 $\dot{\bar p}(t)$，并判断只从左端注入时的符号（取 $b$ 恒定）。

</div>
