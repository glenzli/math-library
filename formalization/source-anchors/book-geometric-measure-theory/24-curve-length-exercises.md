# #h-090bd2906e6dfb59 单射曲线长度与轨迹测度

习题 #h-854c19d7bcd367c1（连续轨迹的 Hausdorff 指数）：设 $\gamma:[a,b]\to X$ 是到度量空间的连续曲线且不恒定。证明 $0<s<1$ 时 $\mathcal H^s(\gamma([a,b]))=+\infty$。若另有有限的参数长度 $\ell(\gamma)<\infty$，求 $s>1$ 时 $\mathcal H^s(\gamma([a,b]))$。

解答 #h-8877b78306db9663（对应 @h-854c19d7bcd367c1）：记 $E=\gamma([a,b])$。曲线不恒定，所以存在 $u<v$ 使 $D=d_X(\gamma(u),\gamma(v))>0$。到 $\gamma(u)$ 的距离函数 $F$ 由三角不等式是 $1$-Lipschitz 的。$F\circ\gamma$ 在 $[u,v]$ 上连续，端值为 $0$ 与 $D$，故 $F(E)$ 包含 $[0,D]$。若 $0<s<1$，由命题 1.10 得 $\mathcal H^s([0,D])=+\infty$，再由单调性和命题 3.2 得 $\mathcal H^s(E)=+\infty$。

若 $\ell(\gamma)<\infty$ 且 $s>1$，每个直径为 $d_i\le\delta$ 的盖片满足 $d_i^s\le\delta^{s-1}d_i$。如命题 1.8 的证明，比较同一组盖片，再对所有尺度 $\delta$ 的覆盖取下确界，得
$$
\mathcal H_\delta^s(E)\le\delta^{s-1}\mathcal H_\delta^1(E)
\le\delta^{s-1}\ell(\gamma).
$$
最后一个不等式用到命题 3.9。令 $\delta\downarrow0$，得到 $\mathcal H^s(E)=0$。

习题 #h-2937fa4732316d0d（单射曲线的轨迹测度与参数变差）：设 $X$ 是度量空间，$a<b$，$\gamma:[a,b]\to X$ 连续且单射。证明 $\mathcal H^1(\gamma([a,b]))=\ell(\gamma)$，允许两边同为 $+\infty$。提示：先用到一个端点的距离，把一小段轨迹映到实线上。

解答 #h-7fb5dba4d578737a（对应 @h-2937fa4732316d0d）：命题 3.9 已给出 $\mathcal H^1(\gamma([a,b]))\le\ell(\gamma)$。为证明反向不等式，先取任意 $[u,v]\subset[a,b]$。距离函数 $x\mapsto d_X(x,\gamma(u))$ 由三角不等式是 $1$-Lipschitz 的。它与 $\gamma$ 复合后是连续实函数，在 $u,v$ 分别取值 $0$ 和 $d_X(\gamma(v),\gamma(u))$。由介值定理，小段轨迹在该距离函数下的像包含这两个值之间的整个区间。于是由命题 3.2、命题 3.3 和单调性，
$$
\mathcal H^1(\gamma([u,v]))\ge d_X(\gamma(u),\gamma(v)).
$$

现在固定任意划分 $a=t_0<\cdots<t_n=b$。取 $0<2\eta<\min_j(t_j-t_{j-1})$，令 $A_j=\gamma([t_{j-1}+\eta,t_j-\eta])$。参数区间不交，因 $\gamma$ 单射，各 $A_j$ 也不交。它们是紧集，任意两块间的距离由某一对点取到，故为正。引理 3.5 的等号和上面的小段下界给出
$$
\mathcal H^1(\gamma([a,b]))
\ge\sum_{j=1}^n\mathcal H^1(A_j)
\ge\sum_{j=1}^n d_X(\gamma(t_{j-1}+\eta),\gamma(t_j-\eta)).
$$
令 $\eta\downarrow0$，由连续性，右边趋于原划分的距离和。再取所有有限划分的上确界，得到 $\mathcal H^1(\gamma([a,b]))\ge\ell(\gamma)$。若上确界无穷，同一论证也说明轨迹测度无穷。
