# 第五章　黏性怎样改变速度和涡量的能量账

两幅剪切流的速度都在 $-1$ 与 $1$ 之间摆动。一幅在整张周期图上只有一个波，另一幅有十个波。暂时不看颜色条的刻度，仅按速度平方算能量，两幅图的账是一样的。但十个波的那一幅有更陡的速度梯度，加入一点黏性，图样便消得更快。黏性扣去的不是与速度成正比的一笔费用，决定支出的是相邻位置之间的差别。

## 5.1 从涡量输运到输运与扩散

**定义 5.1（二维周期不可压 Navier–Stokes 流）。** 固定常数 $\nu>0$ 和开时间区间 $I$。取在 $I\times\mathbb T^2$ 上联合光滑的实值速度场 $\mathbf u$ 和标量压力 $p$，若它们逐点满足
$$
\partial_t\mathbf u+(\mathbf u\cdot\nabla)\mathbf u=-\nabla p+\nu\Delta\mathbf u,
\qquad \nabla\cdot\mathbf u=0,
\tag{5.1}
$$
则称其为无体力的二维周期不可压 Navier–Stokes 流。Laplace 算子逐分量作用在速度上；$\nu$ 是运动黏度。继续用第四章归一化的空间平均值和涡量符号。

**命题 5.2（平均速度与黏性涡量方程）。** 对定义 5.1 中的流动，$m=\langle\mathbf u\rangle$ 不随时间改变，涡量 $\omega$ 满足
$$
\partial_t\omega+\mathbf u\cdot\nabla\omega=\nu\Delta\omega .
\tag{5.2}
$$
反过来，给定常向量 $m$ 和一份联合光滑、每时刻平均值为零的 $\omega$，若它和按式（4.2）构造的 $\mathbf u$ 满足式（5.2），则配上式（4.5）归一化后的压力，得到式（5.1）的流动。

**证明。** 对动量方程取平均时，$\nabla p$ 和 $\Delta\mathbf u$ 是周期偏导，平均值为零；输运项的平均值按定理 4.4 的计算也为零。故 $\partial_t m=0$。取旋度时，由联合光滑，空间旋度与 $\Delta$ 交换，压力梯度的旋度为零，非线性项按命题 3.2 化为 $\mathbf u\cdot\nabla\omega$，于是得到式（5.2）。对反向，令
$$
\mathbf H=\partial_t\mathbf u+(\mathbf u\cdot\nabla)\mathbf u-\nu\Delta\mathbf u .
$$
它的平均值和旋度为零；由 $\nabla\cdot\mathbf u=0$，$\nabla\cdot\mathbf H=\nabla\cdot((\mathbf u\cdot\nabla)\mathbf u)$。式（4.5）有解，且 $\mathbf H+\nabla p$ 的散度为零；其平均值和旋度也仍为零。定理 4.3 保证这个场只能是零。

可见，固定黏度下整张图的平均速度并没有被减慢。没有墙、没有体力时，空间上完全相同的速度不产生梯度，因而也不产生黏性耗散。

## 5.2 能量与涡量平方记在两本账上

**定义 5.3（波动能量、涡量平方能与涡量梯度平方能）。** 对定义 5.1 中的流动，记
$$
E(t)=\tfrac12\langle|\mathbf u-m|^2\rangle,\qquad
Z(t)=\tfrac12\langle\omega^2\rangle,\qquad
D(t)=\tfrac12\langle|\nabla\omega|^2\rangle .
$$
$E$ 是单位质量动能去掉平均漂流的部分；$Z$ 常称为涡量平方能（enstrophy）。$D$ 不是压力或总耗散，只有乘上相应的黏度系数后，才成为一项损失率。

**定理 5.4（两条耗散恒等式与凸量单调性）。** 对定义 5.1 中的每个流动，
$$
E'=-2\nu Z,\qquad Z'=-2\nu D .
\tag{5.3}
$$
对每个实值凸函数 $\Phi\in C^2(\mathbb R)$，还有
$$
\frac{d}{dt}\langle\Phi(\omega)\rangle
=-\nu\langle \Phi''(\omega)|\nabla\omega|^2\rangle\le0 .
\tag{5.4}
$$
特别地，对 $1\le q\le\infty$，$\|\omega(t)\|_q$ 随时间不增；这里有限 $q$ 的范数由归一化面积计算。

**证明。** 在紧时间区间上可在积分内求导。设 $\mathbf w=\mathbf u-m$，则 $\partial_t\mathbf w=\partial_t\mathbf u$、$\nabla\cdot\mathbf w=0$。用 $\mathbf w$ 点乘动量方程后取平均，输运项为 $\langle\mathbf u\cdot\nabla(|\mathbf w|^2/2)\rangle=0$，因为可将被积式写成周期散度。压力项分部积分后为 $\langle p\,\nabla\cdot\mathbf w\rangle=0$。黏性项分部积分为 $-\nu\langle|\nabla\mathbf u|^2\rangle=-\nu\langle\omega^2\rangle$，最后一步用式（4.3）。故 $E'=-2\nu Z$。

另一方面，用 $\Phi'(\omega)$ 乘式（5.2），左端等于 $\partial_t\Phi(\omega)+\mathbf u\cdot\nabla\Phi(\omega)$。后项平均值为零；右端分部积分后得到式（5.4）。取 $\Phi(s)=s^2/2$，即 $Z'=-2\nu D$。对 $1\le q<\infty$，用
$$
\Phi_\varepsilon(s)=(s^2+\varepsilon^2)^{q/2},\qquad
\Phi_\varepsilon''(s)=q(s^2+\varepsilon^2)^{q/2-2}\bigl(\varepsilon^2+(q-1)s^2\bigr)\ge0 .
$$
在任意两个固定时刻，$\omega$ 在周期格内有界，上式的函数值随 $\varepsilon\downarrow0$ 一致趋于 $|\omega|^q$。因此对两时刻的单调性不等式取极限即可。最后，对连续函数 $g$，归一化面积使 $\|g\|_q\le\|g\|_\infty$；若 $0<c<\|g\|_\infty$，集合 $\{|g|>c\}$ 的面积为正，故 $\|g\|_q\ge c\langle 1_{\{|g|>c\}}\rangle^{1/q}$。令 $q\to\infty$ 后再令 $c\uparrow\|g\|_\infty$，得到 $\|g\|_q\to\|g\|_\infty$；$g=0$ 时结论直接成立。这把有限 $q$ 的单调性传到 $q=\infty$。

三种平均量之所以能各自占一行，不是因为输运项为零，而是因为它只是把对应的量在不同地点之间搬运。积分区域的对边相接，搬出一边又从另一边进来；保留在能量账上的，是分部积分后有确定符号的黏性项。

## 5.3 衰减有多快，频率又怎样变

**命题 5.5（最慢衰减与能量所见频率）。** 在定义 5.1 的条件下，任取 $s\le t$ 且 $s,t\in I$，有
$$
E(t)\le e^{-2\nu(t-s)}E(s),\qquad
Z(t)\le e^{-2\nu(t-s)}Z(s).
\tag{5.5}
$$
对任何 $E(t)>0$ 的时刻，定义能量加权的频率平方 $\Lambda(t)=Z(t)/E(t)$。在其定义域内，
$$
\Lambda'=-2\nu\,\frac{E D-Z^2}{E^2}\le0 .
\tag{5.6}
$$
某一时刻 $E>0$ 时，式（5.6）取零，当且仅当速度波动的所有非零傅里叶系数位于同一条 $|k|^2$ 固定的壳层上。

**证明。** 通过式（4.3）和平方范数公式，把 $\gamma_k=|\widehat{\mathbf u}(k)|^2/2$ 作为频率 $k\ne0$ 的能量权重。有
$$
E=\sum_{k\ne0}\gamma_k,\qquad Z=\sum_{k\ne0}|k|^2\gamma_k,\qquad D=\sum_{k\ne0}|k|^4\gamma_k.
$$
所有权重非负且这些和收敛；非零频率的 $|k|^2\ge1$，所以 $D\ge Z\ge E$。式（5.3）随即给出 $(e^{2\nu t}E(t))'\le0$、$(e^{2\nu t}Z(t))'\le0$，这就是式（5.5）。在 $E>0$ 时用商法则和式（5.3）得到式（5.6）；非负性以及等号条件也可直接由
$$
\frac{D}{E}-\left(\frac{Z}{E}\right)^2
=\sum_{k\ne0}\frac{\gamma_k}{E}\bigl(|k|^2-\Lambda\bigr)^2
$$
读出。速度始终等于 $m$ 时 $E=Z=D=0$，两条衰减式仍成立，但 $\Lambda$ 不定义。

$\Lambda$ 管的是整幅图的能量重心，不是任意单个频率的能量。一般的非线性流动可以在不同频率间交换能量；式（5.6）没有宣称每个高频或低频都独立地指数衰减。

**例题 5.6（同一能量账上有两个波）。** 令 $\mathbf u=(2e^{-\nu t}\sin y+e^{-4\nu t}\sin(2y),0)$、$p=0$。它无散，输运项为零，并由逐项求导满足 $\partial_t\mathbf u=\nu\Delta\mathbf u$，所以是周期黏性流。记 $w_1=4e^{-2\nu t}$、$w_2=e^{-8\nu t}$，它们是两个正弦的振幅平方。正弦函数的正交性给出
$$
E=\frac{w_1+w_2}{4},\qquad Z=\frac{w_1+4w_2}{4},\qquad
D=\frac{w_1+16w_2}{4}.
$$
因此 $\Lambda(0)=8/5$，且
$$
\Lambda'=-18\nu\frac{w_1w_2}{(w_1+w_2)^2}<0,\qquad
\lim_{t\to\infty}\Lambda(t)=1 .
$$
两个波的输运项都没有贡献，高频波的振幅却衰减得更快，使图上最后可辨认的轮廓接近低频波。若只保留 $\sin y$，式（5.5）两处都取等，指数 $2\nu$ 就不能统一提高。

## 5.4 小黏度在高频图样前并不总是小

**例题 5.7（相同初态、不同的小黏度比较）。** 对正整数 $n$，把
$$
U_n(t,x,y)=(\sin(ny),0),\qquad
u_{\nu,n}(t,x,y)=(e^{-\nu n^2t}\sin(ny),0)
$$
分别配上零压力。两个场都无散，且输运项为零；前者定常，满足 Euler 方程；后者逐项求导满足式（5.1）。它们在 $t=0$ 的速度相同，其范数均为 $1/\sqrt2$。在 $t\ge0$，
$$
\|U_n(t)-u_{\nu,n}(t)\|_2=\frac{1-e^{-\nu n^2t}}{\sqrt2}.
$$
对固定 $n$，右端随 $\nu\downarrow0$ 趋于零。但取 $\nu=1/n^2$、$t=1$ 后，差一直等于 $(1-e^{-1})/\sqrt2$。因此在只有初始能量上界的一族初态上，不能把这种收敛断言为一致；初始涡量范数在这个例子里等于 $n/\sqrt2$，没有统一上界。这个反例改变了初态，而不是固定同一份资料后改变黏度。

把边界改为真实的墙，分部积分会留下需要处理的边界项；把光滑性放宽，也不能默认为每一步积分都保留等号。这里的结论是周期光滑解的恒等式、估计和显式例子，不包含弱解的存在与正则性结论。

## 习题

<div data-mb-exercise="ch05-ex01">

**练习 5.1（会漂移的衰减波）。** 设 $m=(a,b)$ 为常向量，$u(t,x,y)=(a+3e^{-9\nu t}\cos(3(y-bt)),b)$。求其归一化压力、涡量和 $E,Z,D$，并核对式（5.3）。$\Lambda$ 是否严格递减？

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（两个频率的交接）。** 令 $\mathbf u(t,x,y)=(e^{-\nu t}\sin y+2e^{-9\nu t}\sin(3y),0)$、$p=0$。证明这是黏性流，求 $E(0),Z(0),D(0),\Lambda'(0)$；两个波何时各占一半波动能量？那时 $\Lambda$ 等于多少？

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（第四次方的账）。** 对 $A\in\mathbb R$，取速度 $\mathbf u=(-Ae^{-\nu t}\sin y,0)$、$p=0$。验证其黏性流条件，直接算出 $\langle\omega^4\rangle$ 与 $\|\omega\|_\infty$，并用式（5.4）独立核对 $\langle\omega^4\rangle$ 的时间导数。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（整条壳层一起衰减）。** 设实值光滑 $\psi_0$ 平均值为零，$-\Delta\psi_0=\lambda\psi_0$，$\lambda>0$，且 $\psi_0$ 不恒为零。用 $\mathbf u_0=\nabla^\perp\psi_0$ 构造一个平均速度为零、初始速度为 $\mathbf u_0$ 的光滑周期黏性流，求其归一化压力相对于练习 4.4 中 Euler 压力的变化，并说明 $\Lambda$ 为什么不变。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（有统一导数上界时）。** 设 $F$ 是光滑、平均值为零的 $2\pi$ 周期函数。从初态 $(F(y),0)$ 出发，在剪切流类 $\mathbf u=(g(t,y),0)$ 中分别写出零压力的 Euler 和 Navier–Stokes 解 $U,u_\nu$。证明对 $t\ge0$，
$$
\|U(t)-u_\nu(t)\|_2\le\sqrt{\nu t}\,\|F'\|_2 .
$$
证明在 $\|F'\|_2\le1$ 的初态族中，固定 $t=1$ 后，不能把右端的 $\sqrt{\nu}$ 统一换成 $o(\sqrt{\nu})$。

</div>
