# #h-699d9afec678c1f2 闭环域坐标互换的来源对象

习题 #h-9b5d0d8c4ee42766（闭环域坐标互换）：证明交换 $T$ 和 $U$ 在 $A_a$ 上诱导一个等距 $K$ 代数自同构 $\sigma$，且 $\sigma^2=\mathrm{id}_{A_a}$。对任意 $f\in A_a$ 和 $r\in[|a|,1]$，求 $\gamma_r(\sigma(f))$ 与 $\gamma_{|a|/r}(f)$ 的关系。

解答 #h-fbf25028b165884d（对应 @h-9b5d0d8c4ee42766）：交换变量交换 $B$ 中系数的两个指标，保留 Gauss 范数，同时保持乘法与单位。它固定 $TU-a$，所以保留理想 $I$ 并诱导 $K$ 代数同态 $\sigma$。交换两次为恒等，故 $\sigma$ 是自同构。写出轴上展开式可见
$$
\sigma\left(b_0+\sum_{n\ge1}b_nT^n+\sum_{n\ge1}c_nU^n\right)
=b_0+\sum_{n\ge1}c_nT^n+\sum_{n\ge1}b_nU^n.
$$
两边的商范数相等，因为正幂与负向坐标幂的系数列只是互换。

对 Laurent 多项式 $f=\sum_n d_nT^n$，$\sigma$ 把 $d_nT^n$ 送到 $d_na^n T^{-n}$，不同指标仍对应不同幂。故
$$
\gamma_r(\sigma(f))
=\sup_n |d_n||a|^n r^{-n}
=\gamma_{|a|/r}(f).
$$
其中 $|a|/r$ 仍在 $[|a|,1]$ 内。对一般 $f\in A_a$，取 Laurent 多项式在商范数下逼近 $f$。$\sigma$ 的等距性与两个半径的 Gauss 范数对商范数的连续性保证同一等式在极限中成立。
