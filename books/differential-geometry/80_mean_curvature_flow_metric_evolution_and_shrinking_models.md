# 第八十章　不再要求曲面驻定，而让它沿平均曲率不断缩小

极小浸入是面积泛函的驻点。以平均曲率向量的迹规范确定法向速度，可定义面积泛函的梯度下降流。由于诱导度量随时间演化，须同时研究其导数、体积元的变化以及位置向量的抛物型方程。利用位置方程，可得紧致无边界流的光滑存在时间上界。

## 80.1 选定速度的规范，再求面积耗散

令 $F_t:M^m\to\mathbb R^N$ （$M$ 非空且 $m\ge1$）为在时间区间 $[0,T)$ 上给定的光滑浸入族，$g_t$ 为各时刻的诱导度量。采用
$$
 \boldsymbol{\mathcal H}_t=\operatorname{tr}_{g_t} B^{\mathbb R}_t=mH^{\mathbb R}_t
$$
作为平均曲率**迹向量**，区别于第六十四章除以 $m$ 的平均值规范。纯法向参数化的平均曲率流方程取
$$
 \partial_t F_t=\boldsymbol{\mathcal H}_t=\Delta_{g_t}F_t .
 \tag{80.1}
$$
第二个等号由 (64.1) 导出。仅规定 $\partial_tF_t$ 的法向分量满足该式即可确定同一几何法向运动；切向分量对应重参数化。以下在 (80.1) 的参数化及给定光滑存在区间内进行计算，不预设全局存在性。

对时间固定的局部坐标向量 $e_i$，$g_{ij}=\langle dF_t(e_i),dF_t(e_j)\rangle$，因此
$$
 \partial_tg_{ij}
 =\langle D_{e_i}\boldsymbol{\mathcal H},dF(e_j)\rangle
      +\langle dF(e_i),D_{e_j}\boldsymbol{\mathcal H}\rangle
 =-2\langle\boldsymbol{\mathcal H},B^{\mathbb R}(e_i,e_j)\rangle .
$$
最后一步由曲率向量与切向量 $dF(e_j)$ 的内积为零的恒等式沿空间方向微分得到。体积密度的相对变化率为度量时间导数的半迹，故

事实上 $\partial_t\log\sqrt{\det g}=\frac12g^{ij}\partial_tg_{ij}$，再用 $g^{ij} B^{\mathbb R}_{ij}=\boldsymbol{\mathcal H}$，即可得体积密度的公式。
$$
 \boxed{\partial_t dV_{g_t}=-|\boldsymbol{\mathcal H}_t|^2 dV_{g_t}.}
 \tag{80.2}
$$
若 $M$ 紧且无边界，积分得到 $\frac d{dt}\operatorname{Vol}_{g_t}(M)=-\int_M|\boldsymbol{\mathcal H}_t|^2dV_{g_t}\le0$。在某个时刻导数为零，当且仅当当时的浸入极小。对非紧流，局部密度公式仍成立，但不能未经可积性与端部控制就给总体积求导。

特别地，任取两个已有光滑时刻 $0\le t_0<t_1<T$，有
$$
 \operatorname{Vol}_{g_{t_0}}(M)-\operatorname{Vol}_{g_{t_1}}(M)
 =\int_{t_0}^{t_1}\!\int_M|\boldsymbol{\mathcal H}_t|^2\,dV_{g_t}\,dt.
$$
若初末体积相等，由连续性，曲率迹向量在整个区间上处处为零；在纯法向参数化中此时 $F_t$ 为静止浸入。

## 80.2 位置向量的方程及包围球

固定环境点 $p$，令 $\rho_t^2=|F_t-p|^2$。由 $\partial_tF_t=\Delta_{g_t}F_t$，并在任意时刻用等距浸入的 $|dF_t|^2=m$，直接计算得
$$
 (\partial_t-\Delta_{g_t})|F_t-p|^2=-2m .
 \tag{80.3}
$$
这里 Laplace 的度量虽随 $t$ 变化，但乘积求导是在固定时刻进行的；不需要与时间微分交换。若 $M$ 紧闭，令 $v=|F_t-p|^2+2mt$，它满足时变度量的热方程 $(\partial_t-\Delta_{g_t})v=0$。其最大值不随时间增加：在任一紧时间段，对 $v-\epsilon t$，若它在正时间取得比初始最大值更大的时空最大值，则在该点有时间左导数非负、空间 Laplace 非正，从而 $(\partial_t-\Delta)(v-\epsilon t)\ge0$，矛盾于 $-\epsilon$；再令 $\epsilon\downarrow0$。

因此如果 $F_0(M)$ 落在中心为 $p$、半径为 $R$ 的闭球中，则
$$
 |F_t-p|^2\le R^2-2mt .
 \tag{80.4}
$$
若右端为负，则不存在满足该不等式的环境点；若右端为零，整个浸入退化至一点，不再是正维浸入。因此紧致无边界平均曲率流的光滑存在时间不超过 $R^2/(2m)$。这是时间上界，并不确定首次奇异时刻；流可能更早失去光滑性。

若给定的存在区间为 $[0,T)$，且 $F_0(M)$ 位于所述球中，必有 $T\le R^2/(2m)$：若 $T$ 大于该数值，等号时刻属于光滑区间，与浸入非退化性矛盾。等号时刻即使是区间终点，也不能延拓为该时刻的正维浸入。

## 80.3 球面模型与同位收缩

半径为 $r(t)$ 的同心圆球 $S^m$，迹向量为 $-mF_t/r(t)^2$，由 (80.1) 得 $r'(t)=-m/r(t)$，即 $r(t)^2=r(0)^2-2mt$。它在 (80.4) 中恰取等。

更一般地，某初始浸入 $F_0$ 若满足
$$
 \boldsymbol{\mathcal H}_0=-\lambda F_0^\perp,\qquad \lambda>0 ,
$$
则考察 $F_t=s(t)F_0$、$s(t)=\sqrt{1-2\lambda t}$。其平均曲率迹向量为 $s^{-1}\boldsymbol{\mathcal H}_0$（诱导度量乘 $s^2$，位置向量乘 $s$），速度的法向部分为 $s'F_0^\perp=-\lambda s^{-1}F_0^\perp$，恰满足几何流方程。若 $F_0$ 并非处处径向法向，$s'F_0^\top$ 为额外切向速度；在紧光滑时间区间上，用 $dF_t$ 拉回其相反向量场并积分，可作随时间微分同胚消去该项。因此这个方程是关于以原点同位收缩的判据，而非要求每个参数点都必须只有法向速度。

在重参数化中，若切向速度等于 $dF_t(b_t)$，则令 $\psi_t$ 解 $\partial_t\psi_t=-b_t\circ\psi_t$，$F_t\circ\psi_t$ 的时间导数即为所需的纯法向速度。紧性保证 $b_t$ 在任一远离坍缩时刻的紧时间区间上具有整体流；非紧情形不能由局部速度计算单独推出此全局重参数化。

## 80.4 图像描述中的速度和法向速度

设一族超曲面是 Euclidean 图像 $F_t(x)=(x,f(x,t))$。写 $W=(1+|Df|^2)^{1/2}$，取向上的法向 $n=(-Df,1)/W$。诱导度量为 $g_{ij}=\delta_{ij}+f_if_j$，其逆矩阵
$$
 g^{ij}=\delta_{ij}-\frac{f_if_j}{1+|Df|^2}
$$
可直接相乘检查。标量第二基本形式是 $A_{ij}=f_{ij}/W$，故迹平均曲率标量为 $g^{ij} f_{ij}/W$。图像的垂直速度向量 $(0,f_t)$ 的法向分量标量为 $f_t/W$，令它等于平均曲率迹标量，得到
$$
 \boxed{f_t=\sum_{i,j}\left(\delta_{ij}-\frac{f_if_j}{1+|Df|^2}\right)f_{ij}.}
 \tag{80.5}
$$
该参数化的速度一般含切向分量，但其法向速度满足平均曲率流方程。系数矩阵在 $Df$ 的正交方向上的特征值为 $1$，沿其方向的特征值为 $1/(1+|Df|^2)$；当 $Df=0$ 时全部特征值为 $1$。因此梯度有界时方程一致抛物。仅凭初始图像条件不能推出任意时间的光滑存在性，尚须梯度控制及相应的正则性估计。

具体地，若 $|Df|\le M_0$，则对任意水平向量 $\xi$，有
$$
 \frac{1}{1+M_0^2}|\xi|^2\le
       a^{ij}(Df)\xi_i\xi_j\le|\xi|^2.
$$
下界由 Cauchy–Schwarz 得出；当 $Df\ne0$ 时，沿梯度方向达到该点主系数的最小特征值。

## 习题

<div data-mb-exercise="ch80-ex01">

**练习 80.1。** 设 $F_0:M^m\to S_R^{N-1}$ 为球面内极小且等距的紧浸入。使用 (64.2) 直接算其 Euclidean 平均曲率迹，证明整体收缩给 (80.1) 的一个精确解，并计算其体积耗散。

</div>

<div data-mb-exercise="ch80-ex02">

**练习 80.2。** 对紧闭 Euclidean 平均曲率流，固定任意环境常向量 $b$，证明 $\langle b,F_t\rangle$ 满足纯热方程。利用最大原理说明流的像一直留在初始像的闭凸包内。

</div>

<div data-mb-exercise="ch80-ex03">

**练习 80.3。** 在 Euclidean 环境中取非紧圆柱 $S^p(R)\times\mathbb R^{m-p}$，$1\le p<m$。求它的迹平均曲率及轮廓半径随时间的收缩公式；为何不能使用紧闭流的总体积耗散式？

</div>

<div data-mb-exercise="ch80-ex04">

**练习 80.4。** 在图像方程 (80.5) 中，验证空间中的仿射函数给静态解，并写出仅依赖一条空间坐标时的方程。解释为什么即便函数值有界，主部的一致正性也不由此自动获得。

</div>

<div data-mb-exercise="ch80-ex05">

**练习 80.5。** 给定满足 (80.1) 的流 $F_t$，对 $s>0$ 定义 $G_t=sF_{t/s^2}$。证明它仍满足平均曲率流方程，计算时间、度量、迹曲率向量及体积的倍率。

</div>

[查看本章题解](SOLUTIONS.md#第八十章)
