# 习题解答

## 第一章　把控制设置和噪声水平交叉起来

<div data-mb-solution="robust-sol-01-01" data-mb-for="robust-01-01">

**1.1　四格读数。** 对 $1,c,z,cz$ 四列分别求响应的格点对比，

$$
\begin{aligned}
\beta_0&=(3+7+5+13)/4=7,\\
a&=(-3-7+5+13)/4=2,\\
b&=(-3+7-5+13)/4=3,\\
d&=(3-7-5+13)/4=1.
\end{aligned}
$$

所以在 $c=-1$ 时，均值 $\beta_0-a$ 为 $5$，噪声系数 $b-d$ 为 $2$，方差为 $4$。在 $c=1$ 时，均值为 $9$，噪声系数为 $4$，方差为 $16$。对目标 $8$，风险依次为 $(5-8)^2+4=13$ 和 $(9-8)^2+16=17$。后一设置均值较近，但前一设置的总风险更小。

</div>

<div data-mb-solution="robust-sol-01-02" data-mb-for="robust-01-02">

**1.2　交互对比的精度。** 命题 1.1 给出 $\operatorname{Var}(\widehat d)=\sigma^2/(4r)$。估计两组噪声斜率之差用 $2\widehat d$，故它的方差为 $\sigma^2/r$。

在异方差设定中，

$$
\widehat a=\tfrac14\sum_{c,z}c\,\overline Y_{c,z},\qquad
\widehat b=\tfrac14\sum_{c,z}z\,\overline Y_{c,z}.
$$

不同格点的样本均值仍独立，所以

$$
\operatorname{Cov}(\widehat a,\widehat b)
=\frac1{16r}\sum_{c,z}cz\,\sigma_{c,z}^2
=\frac{3\sigma^2}{16r}.
$$

若四格方差相同，因 $\sum cz=0$，该和为零。题设只给 $(1,1)$ 增加了 $3\sigma^2$ 的误差方差，而这个格点的 $cz=1$，所以协方差变为上式。

</div>

<div data-mb-solution="robust-sol-01-03" data-mb-for="robust-01-03">

**1.3　同步改变两个因子。** 在 $z=c$ 时 $cz=1$，所以两个读数分别是 $(\beta_0+d)-(a+b)$ 和 $(\beta_0+d)+(a+b)$。取它们的平均与半差得到 $\beta_0+d$ 及 $a+b$，但无法分开这两个组合中的各参数。

模型 $m_1(c,z)=c$ 和 $m_2(c,z)=z$ 在 $z=c$ 上完全相同。对运行噪声等权，$m_1$ 在每个 $c$ 都恒为 $c$，故目标为 $1$ 的风险在 $c=-1,1$ 时分别为 $4,0$。$m_2$ 在每个设置下都以等概率取 $\pm1$，目标风险是 $(4+0)/2=2$。因此用同样的两个试验读数，可能得到不同的风险面。

</div>

<div data-mb-solution="robust-sol-01-04" data-mb-for="robust-01-04">

**1.4　两个噪声因子一起改变。** 独立等权时，三个非空对比 $Z_1,Z_2,Z_1Z_2$ 平均为零且两两正交，均值为 $2$，方差为 $1^2+(-2)^2+3^2=14$。目标也是 $2$，故风险为 $14$。

若 $Z_1=Z_2=Z$，则 $Z_1Z_2=1$，响应化为 $5-Z$。此时均值为 $5$、方差为 $1$，目标风险为 $(5-2)^2+1=10$。各单独符号仍等权，变化来自二者的联合律，它使交互项变成常量，并使两个线性项不再正交。

</div>

<div data-mb-solution="robust-sol-01-05" data-mb-for="robust-01-05">

**1.5　受到限制的均值调节。** 固定 $c$，偏置只把均值改为 $\mu(c)+h$，方差不变。对 $h\in[\ell,u]$，风险写为

$$
\bigl(h-(\tau-\mu(c))\bigr)^2+v(c).
$$

因此最优偏置是 $\tau-\mu(c)$ 在闭区间上的最近点，即 $\min\{u,\max\{\ell,\tau-\mu(c)\}\}$。也就是说，可以完全达标时取所需偏置，否则取靠近该偏置的区间端点。

本题在 $c=1$ 时，$\mu=10$、$v=16$，故取 $h=0$，风险仍为 $16$。在 $c=-1$ 时，$\mu=8$、$v=0$，所需偏置为 $2$，但可行上界为 $1$。因此取 $h=1$，调整后的均值为 $9$，风险为 $1$。

</div>

## 第二章　噪声的协方差怎样改变最优设置

<div data-mb-solution="robust-sol-02-01" data-mb-for="robust-02-01">

**2.1　中心化噪声造成均值偏移。** 写 $Z=2W$，其中 $W$ 是标准正态。$Y=2+2W-2W^2$ 的均值为 $2-2=0$。线性项 $2W$ 的方差为 $4$，二次项 $-2W^2$ 的方差为 $4\operatorname{Var}(W^2)=4\cdot2=8$。交叉协方差为零，因为 $\mathbb E W^3=\mathbb E W=0$。因此总方差为 $12$，而目标为 $0$ 时的均值偏离为零，平方损失也是 $12$。

</div>

<div data-mb-solution="robust-sol-02-02" data-mb-for="robust-02-02">

**2.2　同样方差，不一样的交叉项。** 逐点代入可得

$$
\begin{aligned}
\mathbb E Z&=\tfrac13\sqrt2-\tfrac{2}{3\sqrt2}=0,\\
\mathbb E Z^2&=\tfrac13\cdot2+\tfrac23\cdot\tfrac12=1,\\
\mathbb E Z^3&=\tfrac13\cdot2\sqrt2-\tfrac23\cdot\tfrac1{2\sqrt2}
=1/\sqrt2,\\
\mathbb E Z^4&=\tfrac13\cdot4+\tfrac23\cdot\tfrac14=\tfrac32.
\end{aligned}
$$

所以 $Y=Z+Z^2$ 的均值为 $1$，方差是

$$
1+2\,\mathbb E Z^3+\mathbb E Z^4-(\mathbb E Z^2)^2
=\tfrac32+\sqrt2 .
$$

标准正态下，$\mathbb E Z^3=0$、$\mathbb E Z^4=3$，得到方差 $3$。两者相比，线性部分的贡献相同。交叉贡献因第三阶矩而变，二次部分的离散则由第四阶矩改变。

</div>

<div data-mb-solution="robust-sol-02-03" data-mb-for="robust-02-03">

**2.3　改变目标会不会撞上另一边界。** 新目标下均值偏离为 $2x-1-h$，方差仍为 $3x^2$，于是损失为

$$
7x^2-4(1+h)x+(1+h)^2.
$$

配方或求导可知无约束最小点 $x_0=2(1+h)/7$。由于二次项系数正，唯一可行最小点是 $x_0$ 在 $[0,1/4]$ 上的最近点。$x_0\le0$ 当且仅当 $h\le-1$，此时取左端。$x_0\ge1/4$ 当且仅当 $h\ge-1/8$，此时取右端。介于两者之间时，$-1<h<-1/8$，最优点即区间内部的 $x_0$。

</div>

<div data-mb-solution="robust-sol-02-04" data-mb-for="robust-02-04">

**2.4　不只在退化协方差时会错。** 均值始终为 $\tau$。在真实协方差下，风险 $4x^2+(1-x)^2=5x^2-2x+1$，唯一最小点为 $1/5$，最小风险为 $4/5$。使用误设协方差时，计算的风险为 $x^2+4(1-x)^2$，其最小点是 $4/5$。把这个设置代入真实风险，得

$$
4(4/5)^2+(1/5)^2=\frac{13}{5}.
$$

因此风险增量为 $13/5-4/5=9/5$。两个最小点都在可行区间内，差异来自噪声强弱方向的交换。

</div>

<div data-mb-solution="robust-sol-02-05" data-mb-for="robust-02-05">

**2.5　在哪些方向还差一个试验点。** 原点读数直接给 $m$。第一轴和第二轴的正负点分别给 $2b_1$ 和 $2b_2$ 的差。五个点上 $z_1z_2=0$，故 $h$ 无法从它们辨识。

若 $\Sigma=\operatorname{diag}(1,0)$，运行时 $Z_2=0$ 几乎必然，响应化为 $m+b_1Z_1$，风险 $(m-\tau)^2+b_1^2$ 已由试验确定。若 $\Sigma=I_2$，交互对应

$$
H=\begin{pmatrix}0&h/2\\h/2&0\end{pmatrix}.
$$

这时 $\operatorname{tr}H=0$ 且 $2\|H\|_{\mathrm F}^2=h^2$。由定理 2.2 得风险为 $(m-\tau)^2+b_1^2+b_2^2+h^2$。随着未辨识的 $h$ 改变，风险可以改变。加入 $(1,1)$ 后，新增读数为 $m+b_1+b_2+h$，扣掉已知三项即得 $h$，两种噪声情形的风险都可由读数确定。

</div>
