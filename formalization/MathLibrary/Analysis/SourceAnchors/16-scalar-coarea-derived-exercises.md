# #h-9b3521f5d198f898 球面积与高度密度练习

习题 #h-b3807e9232cb46e6（球面的规范面积）：对 $u(x)=|x|$，用余面积公式和球体积 $|B_R|=\omega_n R^n$ 算出半径为 $r>0$ 的球面的 $\mathcal H^{n-1}$ 测度。说明怎样把几乎处处的答案提升到所有 $r>0$。

解答 #h-bd498ceb00925d64（对应 @h-b3807e9232cb46e6）：**31.2** 在 $B_R$ 内取权一（或在整个空间用球的指示函数），有 $|\nabla|x||=1$ 除原点外，故
$$
             \omega_n R^n=\int_0^R\mathcal H^{n-1}(\partial B_r)\,dr .
$$
对 $R$ 微分得几乎处处 $\mathcal H^{n-1}(\partial B_r)=n\omega_n r^{n-1}$。Hausdorff 测度在相似缩放下严格乘 $r^{n-1}$，所以 $\mathcal H^{n-1}(\partial B_r)/r^{n-1}$ 对所有正 $r$ 等于同一个常数。这个常数取已求得的值，便获得每一个正半径的结论。

习题 #h-0df2d58f455ed1a6（正则集高度推前的密度）：令 $R$ 为 $u$ 可微且 $|\nabla u|>0$ 的点集，定义 $\nu(A)=|R\cap u^{-1}(A)|$，其中 $A\subset\mathbb R$ 为 Borel 集。求 $\nu$ 关于 Lebesgue 测度的密度。再说明把 $R$ 换成整个 $U$ 时为什么不一定仍然绝对连续。

解答 #h-7ccf9d7305932cff（对应 @h-0df2d58f455ed1a6）：**31.5** 对给定 $A$，取权重 $1/|\nabla u(x)|$ 于 $R\cap u^{-1}(A)$，其他点取零。余面积公式给
$$
 \nu(A)=\int_A h(t)\,dt,\qquad
 h(t)=\int_{R\cap u^{-1}(\{t\})}\frac{1}{|\nabla u(x)|}\,d\mathcal H^{n-1}(x).
$$
所以这部分体积绝对连续，密度就是 $h$。如果把临界点也计回，前一题的平台 $x_1<0$ 会把体积一整个单位送到高度零，于是在该点增加一个原子，便不再绝对连续。
