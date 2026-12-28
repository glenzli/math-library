# #h-0687d9dc6c88ecd4 Cantor 混合函数的逆

习题 #h-ae8b4e5bec626039（Cantor 混合函数的像长度与逆导数）：取 $\beta\in(0,1)$，$f(x)=\beta x+(1-\beta)C(x)$，其中 $C$ 是例 38.1 的 Cantor 函数。计算 $f(K)$ 的长度，并说明 $g=f^{-1}$ 的导数在 $f(K)$ 上及在其补集上分别取何值（几乎处处）。

解答 #h-a44860f127775456（对应 @h-ae8b4e5bec626039）：**38.2** $\nu_f=\beta\lambda+(1-\beta)\nu_C$，而 $\lambda(K)=0,\nu_C(K)=1$，故 $\lambda(f(K))=1-\beta$。由于 $f(t)-f(s)\ge\beta(t-s)$，逆函数是 $1/\beta$-Lipschitz，因而绝对连续。$g(f(K))=K$ 为零集，故 $\int_{f(K)}g'=\nu_g(f(K))=0$；$g'\ge0$，所以在这里几乎处处为零。在 $K$ 的各个补集开区间内，$C$ 恒定，$f$ 以斜率 $\beta$ 仿射地送到对应的像区间，因此在其上 $g'=1/\beta$，这覆盖了 $f(K)$ 的补集（不计端点）。
