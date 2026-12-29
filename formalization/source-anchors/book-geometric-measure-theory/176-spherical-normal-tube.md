# #h-6cbbe8264086621d 球面短法管的精确体积

习题 #h-31cc889ba9f8fe44（三维球面的短法管）：在 $\mathbb R^3$ 的半径 $R$ 球面上检查 (36.1)，直接将两只球的体积相减，核对一次与三次系数。

解答 #h-960de5aefc1a4711（对应 @h-31cc889ba9f8fe44）：对 $\varepsilon<R$，体积差为
$$
\frac{4\pi}{3}\big((R+\varepsilon)^3-(R-\varepsilon)^3\big)
=8\pi R^2\varepsilon+\frac{8\pi}{3}\varepsilon^3.
$$
另一方面球面积为 $4\pi R^2$，两个主曲率各为 $1/R$，故 $\int_M\kappa_1\kappa_2\,dA=4\pi$。代入 (36.1) 对称积分得到完全相同的一次与三次系数。
