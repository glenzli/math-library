# 第九十八章 Weierstrass 扭点平移求和、乘法迹与 σ 乘积公式

前几章的加法公式提供了椭圆函数在两个自变量相加时的精确关系。进一步需要理解整数倍自变量：当一个点被乘以整数后，哪些周期类被送往原点？这些类构成一个有限的扭点集合。对所有扭点平移的椭圆函数求和，恰能重建整数倍变量处的函数；而 ζ 的准周期还会消除极点比较中留下的常数。本章证明这一乘法迹恒等式，进一步推导 σ 的有限乘积公式以及扭点值的精确幂和。

## 98.1 扭点集合与极点比较

固定 $\Lambda=\mathbb Z\omega_1+\mathbb Z\omega_2$，取完整周期规范并令整数 $m\ge2$。以
$$
\mathcal T_m=\left\{t_{jk}=\frac{j\omega_1+k\omega_2}{m}:0\le j,k<m\right\}
$$
表示全部满足 $mt\in\Lambda$ 的点模 $\Lambda$ 的代表，恰有 $m^2$ 个，且包含零。它们互不相同模格点，因为若两代表之差落于格点，实线性无关性给指标差为 $m$ 的整数倍，而指标在长度 $m$ 的区间内。反过来 $mt\in\Lambda$ 可将两个整数系数分别模 $m$ 归约，正好得到这些代表。

对 $z\in\mathbb C$ 考察
$$
F(z)=\sum_{t\in\mathcal T_m}\wp(z+t)-m^2\wp(mz).
$$
左边平移求和的极点模格点恰在 $-\mathcal T_m$，与右边条件 $mz\in\Lambda$ 相同。在任何一个极点 $z_0$，第一项的和中恰有一项具有二阶极点主部 $(z-z_0)^{-2}$；右边由 $\wp$ 在某格点的主部得到 $m^2(m(z-z_0))^{-2}=(z-z_0)^{-2}$。两方无一次极点，所以差没有极点。它们均双周期，$F(z+\omega_i)=F(z)$，故 $F$ 全纯双周期，必为常数 $c_m$。这个常数不是自动从极点比较得到零；需利用其原函数的准周期消去。

## 98.2 用 ζ 的准周期消去常数

记 $\zeta_\Lambda'=-\wp$、$\zeta_\Lambda(z+\omega_i)=\zeta_\Lambda(z)+\eta_i$。定义
$$
Z_m(z)=\sum_{t\in\mathcal T_m}\zeta_\Lambda(z+t)-m\zeta_\Lambda(mz).
$$
从上一节的相同极点位置和每格点留数一可见，$Z_m$ 的所有极点消除：第二项的局部主部为 $m/(m(z-z_0))=1/(z-z_0)$，与第一项对应项一致。求导得 $Z_m'=-F=-c_m$。另一方面，当 $z$ 平移 $\omega_i$ 时，第一和式增加 $m^2\eta_i$，而第二项的增量恰为 $m(m\eta_i)=m^2\eta_i$，所以 $Z_m$ 双周期。一个线性函数若有非零周期则斜率必须零，因此 $c_m=0$。我们得到乘法迹
$$
\boxed{\sum_{t\in\mathcal T_m}\wp(z+t)=m^2\wp(mz).}
$$
同时 ζ 的相应差 $Z_m$ 为常数。在 $z\to0$ 时，两边的 $1/z$ 主部相消，剩余常数由非零代表给出
$$
\boxed{\sum_{t\in\mathcal T_m}\zeta_\Lambda(z+t)=m\zeta_\Lambda(mz)+L_m,
\qquad L_m=\sum_{t\in\mathcal T_m\setminus\{0\}}\zeta_\Lambda(t).}
$$
若改变代表，$\wp$ 周期性保持第一式不变；ζ 的常数 $L_m$ 则会相应改变准周期项。因此必须在 ζ 恒等式中同时说明代表及常数。

## 98.3 σ 的有限乘积公式

利用第96章 $\sigma'/\sigma=\zeta_\Lambda$，考虑
$$
G_m(z)=\frac{\prod_{t\in\mathcal T_m}\sigma(z+t)}{\sigma(mz)}.
$$
分子与分母零点完全相同：每个满足 $mz\in\Lambda$ 的点在分子中仅一项消失且为一阶，分母也是一阶；两方其余处不零。故商是全局无零整函数。在格点外对数导数
$$
G_m'(z)/G_m(z)=\sum_t\zeta_\Lambda(z+t)-m\zeta_\Lambda(mz)=L_m .
$$
因此 $G_m(z)=C_m e^{L_m z}$。令 $z\to0$，利用 $\sigma(z)\sim z,\ \sigma(mz)\sim mz$，得 $C_m=m^{-1}\prod_{t\ne0}\sigma(t)\ne0$。故
$$
\boxed{\prod_{t\in\mathcal T_m}\sigma(z+t)
=\frac{\sigma(mz)}m e^{L_m z}
\prod_{t\in\mathcal T_m\setminus\{0\}}\sigma(t).}
$$
这条公式有精确的乘法归一因子 $1/m$。指数补偿不是装饰，而来自 σ 本身的准周期性；若用其它扭点代表，非零点 σ 常数和 $L_m$ 都需要一起调整。

对于当前代表，还可以显式计算 $L_m$。对每个非零 $t_{jk}$，令 $t_{\bar j,\bar k}$ 为 $-t_{jk}$ 模格点的标准代表，其中 $\bar j=0$ 若 $j=0$，否则 $\bar j=m-j$；$\bar k$ 同理。因此
$$
t_{jk}+t_{\bar j,\bar k}
=1_{\{j>0\}}\omega_1+1_{\{k>0\}}\omega_2 .
$$
ζ 奇性与准周期给
$$
\zeta_\Lambda(t_{jk})+\zeta_\Lambda(t_{\bar j,\bar k})
=1_{\{j>0\}}\eta_1+1_{\{k>0\}}\eta_2 .
$$
将此式对所有非零代表相加，左边因指标反转为置换恰是 $2L_m$（固定点亦正确计两次），右边两个非零指标各有 $m(m-1)$ 个，故
$$
\boxed{L_m=\frac{m(m-1)}2(\eta_1+\eta_2).}
$$
这给出了有限乘积中指数部分只依赖两条准周期的准确表达。

## 98.4 扭点值的幂和

设 $G_4,G_6$ 为第94章偶权格点和，$g_2=60G_4,g_3=140G_6$。展开乘法迹在 $z=0$ 附近的 Laurent 系数：
$$
\wp(z)=z^{-2}+3G_4z^2+5G_6z^4+O(z^6),\quad
m^2\wp(mz)=z^{-2}+3m^4G_4z^2+5m^6G_6z^4+O(z^6).
$$
第一式中原点主项只来自扭点零，其余处正常 Taylor 展开。常数项比较得
$$
\boxed{\sum_{t\ne0}\wp(t)=0.}
$$
二次项给 $\sum_{t\ne0}\wp''(t)=6G_4(m^4-1)$。利用 $\wp''=6\wp^2-g_2/2$ 及非零扭点数 $m^2-1$，整理为
$$
\boxed{\sum_{t\ne0}\wp(t)^2=
G_4(m^4+5m^2-6)=\frac{g_2}{60}(m^4+5m^2-6).}
$$
四次项给 $\sum_{t\ne0}\wp''''(t)=120G_6(m^6-1)$。从 $\wp'''=12\wp\wp'$ 和第94章两条微分方程，
$$
\wp''''=12(\wp'^2+\wp\wp'')
=120\wp^3-18g_2\wp-12g_3.
$$
因此使用一次幂和为零，
$$
\boxed{\sum_{t\ne0}\wp(t)^3=
G_6(m^6+14m^2-15)=\frac{g_3}{140}(m^6+14m^2-15).}
$$
$m=2$ 时三个非零扭点即半周期，三值为 $e_1,e_2,e_3$，这些公式依次给零、$g_2/2$、$3g_3/4$，与 Vieta 等式一致；一般 $m$ 则把确定半周期三值的幂和推广到更多扭点的有限集合。

## 习题

<div data-mb-exercise="ch98-ex01">

证明 $\wp$ 的扭点迹差无极点且为常数，并用 ζ 准周期证明常数零。

</div>
<div data-mb-exercise="ch98-ex02">

证明 ζ 乘法差的常数表达式，再由标准代表的反号置换求显式 $L_m$。

</div>
<div data-mb-exercise="ch98-ex03">

由 σ 的零点及对数导数推导有限乘积式，核对比例因子 $1/m$。

</div>
<div data-mb-exercise="ch98-ex04">

从乘法迹的 Laurent 展开推导扭点值的一次、二次、三次幂和。

</div>
<div data-mb-exercise="ch98-ex05">

取 $m=2,3$，分别计算三个与八个非零扭点的一次、二次、三次幂和，核对 $m=2$ 与已有的三次方程一致。

</div>

[本章习题解答](SOLUTIONS.md#第九十八章)
