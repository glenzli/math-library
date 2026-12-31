# #h-0b9ed45f34fcaef1 Stieltjes 宽度的递减性与对数凸性

综上，把已知最高阶记为 $k$（本文奇数阶 $k=2n-1$、偶数阶 $k=2n$），区间宽度 $\Delta_k(s)=U(s)-L(s)$ 具有形状
$$
 \Delta_k(s)=\frac{C_k}{\prod_{i=1}^{k+2}(s+\rho_i)},\qquad C_k>0,
 \quad a\le\rho_i\le b ,
 \tag{39.6}
$$

习题 #h-4b20808ebd2a1ee8（宽度的导数与对数凸性）。 直接由 (39.6) 求 $\Delta_k'(s)$，证明 $\Delta_k$ 严格递减。再证明 $\log\Delta_k$ 严格凸。

解答 #h-ba0b956debdbef1b（对应 @h-4b20808ebd2a1ee8）。对正分式取对数，
$$
 (\log\Delta_k)'=-\sum_{i=1}^{k+2}\frac1{s+\rho_i}<0,\quad
 (\log\Delta_k)''=\sum_{i=1}^{k+2}\frac1{(s+\rho_i)^2}>0 .
$$
所以 $\Delta_k'=-\Delta_k\sum_i1/(s+\rho_i)<0$，严格递减，且其对数严格凸。所有分母在 $s>0$ 均严格正，不存在该区间的极点。
