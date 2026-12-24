# 第三十八章　轨道前若干步都走得很近，Bowen 球会被压缩到多小

看两点是否靠近，和看它们的轨道在前十步是否一直靠近，是两种不同的要求。双曲环面在稳定方向允许初始误差慢慢缩小；在不稳定方向，初始误差则必须预先缩到后来扩张也不会出界的大小。要把这一幅图变成熵的证明，首先得排除格点卷回产生的假象；然后测一测这样的小邻域有多大，便知道独立可分辨的轨道段有多少。

## 38.1 小尺度下，近轨道的提升不能跳格

仍设 $A\in GL_d(\mathbb Z)$ 双曲，写 $\mathbb R^d=E^s\oplus E^u$ 为稳定与不稳定广义特征子空间。用平坦环面距离，定义
$$
d_n(x,y)=\max_{0\le j<n}d(T_A^j x,T_A^j y),\qquad
B_n(x,\varepsilon)=\{y:d_n(x,y)<\varepsilon\}.
$$
取 $\varepsilon$ 足够小，使 $(1+\|A\|)\varepsilon<1$，并且 $\varepsilon<1/2$。若 $y\in B_n(x,\varepsilon)$，每步差值都有唯一范数小于 $\varepsilon$ 的实向量代表 $v_j$。因为在环面上 $v_{j+1}=Av_j$ 模 $\mathbb Z^d$，所以 $v_{j+1}-Av_j$ 是格点，且范数小于 $(1+\|A\|)\varepsilon<1$；它只能为零。于是 $v_j=A^j v_0$。反过来，若实向量 $v_0$ 的前 $n$ 个像都在该小球内，投到环面自然满足要求。因此 $B_n(x,\varepsilon)$ 在平移后，是实空间
$$
\mathcal B_n(\varepsilon)=\bigcap_{j=0}^{n-1}A^{-j}B(0,\varepsilon)
\tag{38.1}
$$
在局部图内的等体积像。小尺度条件的重要性正在于把各步可能采用不同格点代表的问题消掉。

## 38.2 $n$ 只出现在不稳定方向的末端约束里

对 $v=v_s+v_u$，若它在 (38.1) 内，则由 $j=0$ 可知 $v_s$ 的范数不超过 $C\varepsilon$，由 $j=n-1$ 可知 $A_u^{n-1}v_u$ 的范数也不超过 $C\varepsilon$，其中 $C$ 可取为两个固定投影范数的较大者。反过来，若
$$
|v_s|\le c\varepsilon,\qquad |A_u^{n-1}v_u|\le c\varepsilon
$$
且 $c$ 足够小，那么前 $n$ 步都在 (38.1) 内：稳定部分 $A_s^j v_s$ 用有界的正向幂控制，不稳定部分写成
$A_u^{-(n-1-j)}(A_u^{n-1}v_u)$，用有界的逆向幂控制。上、下两个夹逼只改变常数，不改变对 $n$ 的指数。

这个比较区域的稳定部分体积是固定球的体积，不稳定部分是固定球经 $A_u^{-(n-1)}$ 拉回。把两块相加到实空间，只再乘一个不随 $n$ 变化的坐标体积因子。因此
$$
m(B_n(x,\varepsilon))
\asymp_A \varepsilon^d\,|\det A_u|^{-(n-1)}.
\tag{38.2}
$$
等价符号的两个常数与 $x,n$ 无关，并能在上述小 $\varepsilon$ 范围内统一选取。上式不是把局部斜矩阵改写成对角阵得来的；稳定、非稳定的广义特征空间和有界幂已足够。

## 38.3 用分离集把体积换成熵

令 $s_n(\varepsilon)$ 是 $d_n$ 下两两距离至少 $\varepsilon$ 的点集的最大大小。这样的点集以 $\varepsilon/2$ 为半径的开球两两不交，最大集合以 $\varepsilon$ 为半径的开球则覆盖环面，否则仍能加一个点。由于 $T_A$ 是群自同构，$d_n$ 平移不变，故球体积与球心无关。于是
$$
\frac1{m(B_n(0,\varepsilon))}\le s_n(\varepsilon)
 \le\frac1{m(B_n(0,\varepsilon/2))}.
$$
用 (38.2) 夹逼，先固定足够小的 $\varepsilon$，再让 $n\to\infty$，得到拓扑熵
$$
h_{\rm top}(T_A)=\log|\det A_u|
=\sum_{|\lambda_i|>1}\log|\lambda_i|.
\tag{38.3}
$$
它和[前章的固定点增长指数](37_hyperbolic_toral_characters_mixing_and_periodic_points.md)一致，却是由近轨道邻域的体积直接推出的。这次真正需要数的是可分开的轨道段，而不是把周期点的计数公式当作熵的定义。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 在标准欧氏环面上，若 $d(T_A^j x,T_A^j y)<\varepsilon$ 对 $0\le j<n$ 成立，证明当 $\varepsilon$ 满足本章小尺度条件时，小代表 $v_j$ 的唯一性及 $v_{j+1}=Av_j$ 的结论。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 对矩阵 $\begin{pmatrix}2&1\\1&1\end{pmatrix}$，在正交的稳定与不稳定坐标中改用最大范数，写出足够小的 Bowen 球在实空间里的精确形状和面积。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 若 $A,B$ 都是双曲整矩阵自同构，使用 (38.3) 证明它们的直积自同构的熵等于各自熵之和。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 对任意非零整数 $k$，用 (38.3) 求 $T_{A^k}$ 的熵。为什么即使 $k<0$，结果仍乘 $|k|$？

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 固定小 $\varepsilon$。若已知 (38.2) 的两个常数，证明 $\log s_n(\varepsilon)$ 与 $(n-1)\log|\det A_u|$ 的差被一个与 $n$ 无关的常数控制（可依赖 $\varepsilon$）。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
