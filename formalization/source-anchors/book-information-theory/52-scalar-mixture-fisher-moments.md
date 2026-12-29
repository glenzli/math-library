# #h-fbed1f50208ddef0 高斯混合的 score 矩和严格 Fisher 界

引理 #h-0ee7fba338935b9a（式 (19.3)）。设 $X$ 是 $d\ge1$ 维非退化有限高斯混合。其 score 期望为零，且 $\mathbb E\langle X-\mathbb EX,\rho_X(X)\rangle=-d$。混合协方差正定，其迹等于 $\mathbb E\|X-\mathbb EX\|^2$，并有 $J(X)\ge d^2/\mathbb E\|X-\mathbb EX\|^2>0$。

习题 #h-60a7b51cec2312e4。对称等权混合 $\mathcal N(m,s^2)$ 与 $\mathcal N(-m,s^2)$，其中 $m,s>0$。证明 Fisher 的两个界，并核验上界严格。

解答 #h-1e70e6d34a9fda0d（对应 @h-60a7b51cec2312e4）。每个观测集合上的分量后验权积分等于该分量的联合概率。两个分量 score 在每点相差 $2m/s^2$，且后验权都为正，所以实际 score 平方积分严格小于带标签的 $1/s^2$。真实二阶矩为 $s^2+m^2$，给出下界。
