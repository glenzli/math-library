# 习题解答

## 第一章　圆盘内的温度怎样由边缘上的分布给出

<div data-mb-solution="bem-01-sol01" data-mb-for="bem-01-ex01">

**解答 1.1。** 常数密度只有零频项，第一章的内部级数没有这一项，故在圆内处处为零，边缘连续值也为零。在 $z=r e^{i\theta}$、$r>1$ 时，

$$
-\log|z-e^{it}|=-\log r-\log|1-r^{-1}e^{i(t-\theta)}|.
$$

第二项由只含非零频的绝对一致收敛级数给出，整周期平均为零。所以外部势为 $-\log r$。径向导数在内侧为 $0$，在外侧为 $-1/r$，两个边界极限分别是 $0$ 和 $-1$。

</div>

<div data-mb-solution="bem-01-sol02" data-mb-for="bem-01-ex02">

**解答 1.2。** 平均温度为 $1$。频率 $2$ 的系数反解时乘 $4$，频率 $3$ 乘 $6$，故 $\sigma(t)=12\cos(2t)-6\sin(3t)$。内部温度为

$$
u(r e^{i\theta})=1+3r^2\cos(2\theta)-r^3\sin(3\theta).
$$

在 $z=i/2$ 处，$\cos(2\theta)=-1,\ \sin(3\theta)=-1$，得到 $1-3/4+1/8=3/8$。

</div>

<div data-mb-solution="bem-01-sol03" data-mb-for="bem-01-ex03">

**解答 1.3。** $V(4\cos t)=2\cos t$，而 $V$ 的核由常数密度组成。因此全部密度为 $4\cos t+c$，$c$ 为任意实数，等式理解为几乎处处成立。取 $c=0$ 和 $c=1$ 都给内部势 $2r\cos\theta$，因为常数部分的内部势为零。两者在 $z=1/2$ 处均为 $1$。每个 $V\sigma$ 的平均值为零，任何非零的边界平均值都须在单层势之外补上。

</div>

<div data-mb-solution="bem-01-sol04" data-mb-for="bem-01-ex04">

**解答 1.4。** 零平均密度为 $2m\cos(mt)$，所以范数比为 $2m$。归一化测度下 $\|\cos(mt)\|_2=1/\sqrt{2}$，因为 $\cos^2(mt)=(1+\cos(2mt))/2$。内部温度是 $r^m\cos(m\theta)$。其绝对值在 $r\le1/2$ 时至多为 $2^{-m}$，在 $r=1/2,\theta=0$ 取到。

</div>

<div data-mb-solution="bem-01-sol05" data-mb-for="bem-01-ex05">

**解答 1.5。** 由 $|z-Re^{it}|=R|z/R-e^{it}|$ 可把 $-\log R$ 从核中分离。它与密度积分后给 $-\bar\sigma\log R$，余下的是 $S\sigma(z/R)$。取 $R=2$，要得到边界常数 $1$，必须令 $\bar\sigma=-1/\log 2$。频率 $1$ 的边界振幅为 $1$，故密度为 $-1/\log 2+2\cos t$。代入 $z=0$，单位圆单层势在中心为零，故中心温度为 $1$。

</div>

## 第二章　用圆弧常数求边界密度和内部误差

<div data-mb-solution="bem-02-sol01" data-mb-for="bem-02-ex01">

**解答 2.1。** $g-\bar g=0$，故 $b=0$。在零平均空间中正定性给 $c=0$，所以内部的计算温度是 $3$。不加约束时，任意 $c$ 都可分解为平均系数 $d{\bf1}$ 与一个零和向量。第一部分在矩阵的核中，若 $Ac=0$，第二部分也在核中并由正定性等于零。因此全部解为 $c=d{\bf1}$，$d\in\mathbb R$。它们给出的密度都是常数，内部温度仍为 $3$。

</div>

<div data-mb-solution="bem-02-sol02" data-mb-for="bem-02-ex02">

**解答 2.2。** 自作用的未归一化积分取 $h=1$，得到 $3/2$。对于相邻区间，定义 $F(x)=\tfrac34x^2-\tfrac12x^2\log x$ 当 $x>0$，并令 $F(0)=0$。则 $F''(x)=-\log x$，且 $F'(x)\to0$ 当 $x\downarrow0$。先沿 $t$ 从 $1$ 到 $2$ 积分，再沿 $s$ 从 $0$ 到 $1$ 积分，得到

$$
\int_0^1\int_1^2-\log(t-s)\,\mathrm dt\,\mathrm ds
 =F(2)-2F(1)+F(0)=\frac32-2\log 2.
$$

这两个区域里的角度差绝对值至多为 $2<\pi$。对每个区域另求 $H(\theta-t)$ 的未归一化积分，与这里的奇性部分相加，再把和除以 $4\pi^2$ 即得相应的矩阵项。

</div>

<div data-mb-solution="bem-02-sol03" data-mb-for="bem-02-ex03">

**解答 2.3。** 两段弧的符号函数现在是 $\eta(t)=\chi(t+\pi/2)$，其中 $\chi$ 是 2.2 节的两段符号函数。位移只改变 Fourier 系数的相位，因此 $a(\eta,\eta)=7\zeta(3)/(2\pi^2)$。右端为 $2\int|\cos t|\,\mathrm d\mu=4/\pi$。所以两段的系数分别是 $c=8\pi/(7\zeta(3))$ 和 $-c$。中心处单层势为零，温度为 $\bar g=3$。一阶项来自 $\widehat\eta_1=e^{i\pi/2}\widehat\chi_1=2/\pi$ 和它的共轭系数。在正实轴 $z=r$ 上，它对温度的贡献为 $2cr/\pi$，其余非零项的次数至少为二。故方向导数为 $2c/\pi=16/(7\zeta(3))$。

</div>

<div data-mb-solution="bem-02-sol04" data-mb-for="bem-02-ex04">

**解答 2.4。** 这里 $L=2$，定理直接给界 $2\pi\sqrt{2\log(4/3)}/N$。取 $N=20$ 足够，例如 $\pi<22/7$ 且 $\log(4/3)\le1/3-1/18+1/81=47/162$，代入上界后得到小于 $1/4$。后一个对数界来自交错幂级数前三项。

还可用同样的试验函数得到较小的足够弧数。对长度为 $h$ 的弧 $I$，任取 $t\in I$，有

$$
|\sigma(t)-\tau_h(t)|\le \frac{L}{h}\int_I |t-s|\,\mathrm ds\le \frac{Lh}{2}.
$$

第二步因为该积分在区间端点最大，等于 $h^2/2$。用它替换证明中较粗的 $Lh$ 后，原温度误差界减半。于是 $N=10$ 也足够，$N=20$ 并非达到实际误差要求的最少弧数。

</div>

<div data-mb-solution="bem-02-sol05" data-mb-for="bem-02-ex05">

**解答 2.5。** 粗网格的每个分段常数在较细网格上仍是分段常数。两个离散密度都具有零平均值，所以 $\sigma_{h/2}-\sigma_h$ 可作细网格的试验函数。细网格的正交关系给

$$
a(\sigma-\sigma_{h/2},\,\sigma_{h/2}-\sigma_h)=0.
$$

把粗网格误差拆成这两个量的和，再取能量平方，就得到题给恒等式。可计算的 $\|\sigma_{h/2}-\sigma_h\|_E$ 给出粗网格误差的下界，因为还要加上一个非负的细网格误差平方。

</div>
