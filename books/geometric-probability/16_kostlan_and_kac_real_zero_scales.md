# 第十六章　Kostlan 与 Kac 随机多项式的实零点密度及增长阶

次数相同、全部系数都是高斯的两个随机多项式，实根数目也可能相差很远。一种让普通单项式的系数方差都相同，实根主要挤在 $-1$ 和 $1$ 附近；另一种给每个次数加上组合数权重，实根密度改在角度坐标里均匀。我们不逐个求根。只要写出两个位置的协方差，就能用上一章公式得到密度，并把平均个数的不同增长率定位到系数方差的选择上。

## 16.1　协方差函数与零点密度公式

对上一章的有限高斯和，记
$$
K(s,t)=\mathbb E[F(s)F(t)].
$$
由于只有有限项，可逐项求导。在对角线上，$K=A$、$\partial_s K=\partial_t K=B$、$\partial_s\partial_t K=C$。所以在对角线附近 $K>0$ 时，密度可写成
$$
\varrho(t)=\frac1\pi
 \sqrt{\left.\partial_s\partial_t\log K(s,t)\right|_{s=t}} .
\tag{16.1}
$$
这里先把 $s,t$ 当作两个独立变量求导，再令它们相同。若先把 $K$ 限到对角线再求二阶导数，混合项与两只纯二阶项会混到一起，通常得到错误的数。

## 16.2　角度均匀的 Kostlan 加权

取独立标准实高斯 $\xi_0,\ldots,\xi_n$，$n\ge1$，定义
$$
P_n(t)=\sum_{k=0}^n \sqrt{\binom nk}\,\xi_k t^k .
$$
因为每个位置的常数项系数为一，方差不会为零。二项式公式给 $K(s,t)=(1+st)^n$。于是（16.1）中的混合导数为 $n/(1+t^2)^2$，故
$$
\varrho_{\mathrm{Ko},n}(t)=\frac{\sqrt n}{\pi(1+t^2)},\qquad
\mathbb E N_{\mathbb R}(P_n)=\sqrt n.
\tag{16.2}
$$
后一式由对越来越大的紧区间应用（15.2），再以单调收敛取遍实轴。次数正好是 $n$ 几乎必然，因为最高项系数不为零的概率为一。

以 $\vartheta=\arctan t\in(-\pi/2,\pi/2)$ 表示角度，则 $\varrho_{\mathrm{Ko},n}(t)\,dt=(\sqrt n/\pi)d\vartheta$，即**角度上的平均密度均匀**。它不是说一组随机根是独立均匀撒下的；这里从第一矩公式只能得到期望测度。二项权的作用也可从归一化协方差看见：
$$
\frac{K(s,t)}{\sqrt{K(s,s)K(t,t)}}=\cos^n(\arctan s-\arctan t).
$$
因此角度差，而不是实轴位置本身，控制归一化后的二点相关。

## 16.3　等方差 Kac 模型的对数增长律

若改取
$$
Q_n(t)=\sum_{k=0}^n \xi_k t^k ,
$$
则 $K(s,t)=(1-(st)^{n+1})/(1-st)$ 在 $st\ne 1$ 时为几何和。令 $N=n+1$，在 $0<t<1$ 求混合导数，得到
$$
\varrho_{\mathrm{Ka},n}(t)=\frac1\pi
\sqrt{\frac{1}{(1-t^2)^2}-\frac{N^2t^{2n}}{(1-t^{2N})^2}}.
\tag{16.3}
$$
计算可令 $q=st$、$L(q)=\log(1-q^N)-\log(1-q)$，于是混合导数为 $(qL'(q))'$；分别对两个对数求导即得这两项。

**定理 16.1（等方差的实根数量级）。** 对 $n\to\infty$，
$$
\mathbb E N_{\mathbb R}(Q_n)=\frac2\pi\log n+O(1).
\tag{16.4}
$$

**证明。** 换 $t$ 为 $-t$ 只把奇数次的系数变号，不改其联合律；把系数倒序，对应 $t\mapsto1/t$ 后乘 $t^n$，也不改律。$0,\pm1$ 恰为零点的概率都为零，所以全实轴的期望等于 $(0,1)$ 上期望的四倍。

在 $(0,1)$ 令 $U(t)=(1-t^2)^{-1}$、$V(t)=N t^n/(1-t^{2N})$，则 $\pi\varrho=\sqrt{U^2-V^2}$，介于 $U-V$ 与 $U$ 之间（根式由协方差保证非负）。在 $0<t<t_N=1-1/N$ 有
$$
\int_0^{t_N}U(t)\,dt=\tfrac12\log(2N-1),\qquad
\int_0^{t_N}V(t)\,dt=\int_0^{t_N^N}\frac{ds}{1-s^2}=O(1),
$$
因为换元 $s=t^N$，且 $t_N^N\le e^{-1}$。故 $\pi\int_0^{t_N}\varrho\,dt=\tfrac12\log N+O(1)$。

最后一小段不能直接用 $U$ 界住其积分，但可用一个有界整数的方差。以 $t^{2k}/\sum_{j=0}^n t^{2j}$ 为 $k\in\{0,\ldots,n\}$ 的概率，由（15.2）的协方差式，
$$
\pi\varrho_{\mathrm{Ka},n}(t)=\frac{\sqrt{\operatorname{Var}_t(k)}}{t}.
\tag{16.5}
$$
因为 $k\in[0,n]$，$\operatorname{Var}_t(k)\le\mathbb E_t[(k-n/2)^2]\le n^2/4$。在 $t_N\le t\le1$，$t\ge1/2$，密度乘 $\pi$ 至多 $n$，而区间长仅为 $1/N$；这段贡献为 $O(1)$。乘回四倍并将 $\log N$ 换为 $\log n$ 完成证明。$\square$

固定 $r<1$ 时，$(0,r)$ 上的密度可由 $U/\pi$ 积分界住；实根数增长的来源，是越来越逼近 $1$ 但又没有落进最后那一小段的区域。两种模型的平方根和对数增长来自系数的尺度差异，而不是有一个模型的次数更高。经典结果与几何视角可对照 [Edelman 与 Kostlan](https://arxiv.org/abs/math/9501224)。

## 16.4　习题

<div data-mb-exercise="ch16-ex01">

**1.** 对 $n=2$ 的 Kostlan 多项式，求有两根不同实根的概率。说明平均实根数怎样变成这个概率，以及为何无需给重根单独记正概率。

</div>

<div data-mb-exercise="ch16-ex02">

**2.** 对随机三角函数 $F(t)=\sqrt{w_0}X_0+\sqrt w(X_1\cos kt+X_2\sin kt)$，其中 $w>0,w_0\ge0$、$k$ 为正整数，计算在一个周期区间 $[0,2\pi]$ 上的平均零点数。再直接从随机振幅与常数项的比较算有 $2k$ 个零点的概率。

</div>

<div data-mb-exercise="ch16-ex03">

**3.** 由（16.5）求 Kac 模型在 $t=1$ 的密度，并解释为何 $t=-1$ 相同。然后直接用 $F(0),F'(0)$ 算出 $t=0$ 的密度。

</div>

<div data-mb-exercise="ch16-ex04">

**4.** 固定 $0<r<1$，求 $n\to\infty$ 时 Kac 多项式在 $[-r,r]$ 的期望实根数极限。再用倒序对称得到固定 $R>1$ 时 $|t|>R$ 的期望极限，说明这两个固定远离 $\pm1$ 的区域为什么不贡献对数增长。

</div>

<div data-mb-exercise="ch16-ex05">

**5.** 固定 $c>0$。用（16.3）算缩放后的密度 $\varrho_{\mathrm{Ka},n}(1-s/N)/N$ 对固定 $s>0$ 的极限；再证明区间 $[1-c/N,1]$ 上的期望实根数趋于一个有限常数，并将常数写成积分。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
