# 习题解答

## 第一章　只知道距离，怎样定一个平均位置

<div data-mb-solution="metric-means-01-01-answer" data-mb-for="metric-means-01-01">

**解 1.1。** 风险为
$$
\tfrac25(z+1)^2+\tfrac35(z-3)^2
=z^2-\tfrac{14}{5}z+\tfrac{29}{5}
=(z-7/5)^2+\tfrac{96}{25}.
$$
它在 $z=7/5$ 唯一达到最小值 $96/25$。还可以把均值看成从 $-1$ 向 $3$ 前进总长度 $4$ 的 $3/5$。距离两点分别为 $(3/5)\cdot4$ 与 $(2/5)\cdot4$。平方后加权，得到 $(2/5)(3/5)\cdot4^2=96/25$，与直接展开一致。

</div>

<div data-mb-solution="metric-means-01-02-answer" data-mb-for="metric-means-01-02">

**解 1.2。** 任意两个不同点相距至少 $1$、至多 $2$。若三点都不相同，任意两边之和至少为 $2$，能盖住第三边，所以三角不等式成立。若有重复点，三角不等式由对称性和自距为零直接得到。于是这是直径为 $2$ 的度量空间。任何 Cauchy 列最终两两相距小于 $1$，故必在有限项之后取同一个值，因而收敛。

等权观测下，$F(a)=F(b)=2$，$F(z_n)=(1+1/n)^2$。风险下确界为 $1$，所有候选点的风险都严格大于 $1$，所以均值集为空。半径为 $1/2$ 的开球各只含球心。用所有这些球覆盖整个空间，任一有限子族只能覆盖有限个点。因此空间虽是自身的闭有界子集，却不紧。

</div>

<div data-mb-solution="metric-means-01-03-answer" data-mb-for="metric-means-01-03">

**解 1.3。** 等权时 $s_1=1/3$、$s_2=2/3$、$s_3=1$，且 $s=2$。没有一项严格大于 $s/2$，所以三条支路上的最优点都在路口。等号 $2s_3=s$ 只让第三条支路的代价差变为 $t^2$，最小点仍唯一。

移动权重后，$s_1=1/3-\eta$、$s_2=2/3$、$s_3=1+3\eta$，故 $s=2+2\eta$。第三条支路上 $2s_3-s=4\eta>0$，同时 $4\eta<4/3<3$，坐标在这条支路允许的范围内。其他两支路仍有 $2s_j-s<0$。因此均值为第三条支路上距路口 $4\eta$ 的点，代价比这组权重下的路口代价小 $16\eta^2$。

</div>

<div data-mb-solution="metric-means-01-04-answer" data-mb-for="metric-means-01-04">

**解 1.4。** 圆弧距离下，令 $r=d(z,a)$。有 $d(z,b)=\pi-r$，风险可写作
$$
(1-q)r^2+q(\pi-r)^2=(r-q\pi)^2+q(1-q)\pi^2.
$$
因此最小风险为 $q(1-q)\pi^2$。因 $0<q\pi<\pi$，每条从 $a$ 到 $b$ 的半圆上都有一个距 $a$ 为 $q\pi$ 的点。均值集恰含这两个不同的点。

直线距离下，把 $a,b$ 写作单位向量 $a,-a$。候选 $z$ 也是单位向量，将距离平方展开得到
$$
(1-q)\|z-a\|^2+q\|z+a\|^2=2-2(1-2q)\langle z,a\rangle.
$$
内积的范围是 $[-1,1]$，分别只在 $z=-a,a$ 取到两端。因此 $q<1/2$ 时均值集为 $\{a\}$，$q>1/2$ 时为 $\{b\}$，$q=1/2$ 时风险恒等于 $2$，整个圆周都是均值集。

</div>

<div data-mb-solution="metric-means-01-05-answer" data-mb-for="metric-means-01-05">

**解 1.5。** 在任意 $|x|\le r<1$ 上，一阶、二阶导数级数分别可由收敛级数 $\sum_{j\ge1}j r^{j-1}$、$\sum_{j\ge2}j(j-1)r^{j-2}$ 控制，收敛性由比值判别得出。因而可以在 $(-1,1)$ 内逐项求导。对几何级数先求导再乘 $x$，之后对结果再做一次同样的运算，得到
$$
\sum_{j\ge1}j x^j=\frac{x}{(1-x)^2},\qquad
\sum_{j\ge1}j^2 x^j=\frac{x(1+x)}{(1-x)^3}.
$$
在 $x=1/2$ 处，原几何级数之和为 $1$，两阶矩分别为 $2$ 和 $6$。实数轴上平方风险的展开给出唯一均值 $2$，最小风险为 $6-2^2=2$。

</div>

## 第二章　中点不等式怎样控制平均位置

<div data-mb-solution="metric-means-02-01-answer" data-mb-for="metric-means-02-01">

**解 2.1。** 令 $m$ 为使式（2.1）对所有 $x$ 成立的中点。若 $m'$ 是任一中点，令 $x=m'$，则不等式右侧为 $\tfrac12(L/2)^2+\tfrac12(L/2)^2-L^2/4=0$。故 $d(m,m')=0$，即 $m'=m$。

在树形路网中，差值为 $h(L-2|r-L/2|)$，两因子都非负。第一因子为零当且仅当 $x$ 在 $a,b$ 之间的路径上。第二因子为零当且仅当 $r=0$ 或 $r=L$，也就是 $x$ 接入该路径的位置是 $a$ 或 $b$。这两种情形的并给出全部取等点。

</div>

<div data-mb-solution="metric-means-02-02-answer" data-mb-for="metric-means-02-02">

**解 2.2。** 令 $u=d(z,a)$、$v=d(z,b)$。三角不等式给出 $u+v\ge L$，所以
$$
F(z)=\tfrac12(u^2+v^2)=\tfrac14\bigl((u+v)^2+(u-v)^2\bigr)\ge L^2/4.
$$
在中点 $m$ 处，$u=v=L/2$，所以达到下界。取等必须同时满足 $u+v=L$、$u=v$，因此任一取等点都是中点。由上一题，中点唯一。现在用定理 2.1 得到更精确的比较 $F(z)-L^2/4\ge d(z,m)^2$。

</div>

<div data-mb-solution="metric-means-02-03-answer" data-mb-for="metric-means-02-03">

**解 2.3。** 定理 2.1 说明下确界等于 $F(b)$。由式（2.2），$d(\widetilde b,b)^2\le F(\widetilde b)-F(b)\le\epsilon$。取平方根得到所需的距离界。

当 $M=\mathbb R$ 且 $X$ 恒等于 $0$ 时，$F(z)=z^2$，均值为 $0$。给定任意 $\epsilon>0$，点 $\widetilde b=\sqrt\epsilon$ 的风险差恰为 $\epsilon$，距离也恰为 $\sqrt\epsilon$，所以统一的缩减系数不可能小于 $1$。

</div>

<div data-mb-solution="metric-means-02-04-answer" data-mb-for="metric-means-02-04">

**解 2.4。** 各支路长度为 $1$，故第一组权重的 $s=1$，且只有 $s_1=3/5$ 大于 $1/2$。均值沿第一支路距路口 $2\cdot(3/5)-1=1/5$。第二组权重的最大分量为 $1/2$，没有分量严格超过 $1/2$，故均值在路口。两均值相距 $1/5$。

以路口为 $o$，可取 $R=1$。权重差的绝对值之和为 $|3/5-2/5|+|1/5-1/2|+|1/5-1/10|=3/5$，所以式（2.5）的上界为 $9/5$，覆盖算出的 $1/5$。

</div>

<div data-mb-solution="metric-means-02-05-answer" data-mb-for="metric-means-02-05">

**解 2.5。** 对固定 $i$，$\widehat p_i$ 是 $n$ 个成功概率为 $p_i$ 的 Bernoulli 指示量的平均，所以期望为 $p_i$。这些指示量随抽样次数独立，因此方差可相加，得 $\mathbb E(\widehat p_i-p_i)^2=p_i(1-p_i)/n$。在同一次抽样里，不同 $i$ 的指示量可以相关，这里没有把它们的方差相加来计算频率和的方差。

用 Cauchy–Schwarz 不等式，有 $(\sum_i|\widehat p_i-p_i|)^2\le k\sum_i(\widehat p_i-p_i)^2$。式（2.5）平方再取期望，得到
$$
\mathbb E d(b_{\widehat p},b_p)^2
\le 9R^2k\sum_i\frac{p_i(1-p_i)}{n}
=\frac{9R^2 k}{n}\left(1-\sum_i p_i^2\right).
$$

</div>
