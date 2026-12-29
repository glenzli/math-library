# #h-d776f7c9f0d7e4fd 像长等号及非单射例

习题 #h-851cdf268347f357（曲线像长与参数长度的等号）：对任意 Lipschitz 曲线证明，图形长度 $\mathcal H^1(\gamma(I))$ 等于参数长度 $\ell(\gamma)$，当且仅当 $\mathcal H^1$ 几乎每个像点恰经过一次。给一个不是处处单射却有等号的曲线。

解答 #h-840b5a273f657733（对应 @h-851cdf268347f357）：令 $\Gamma=\gamma(I)$。在 $\Gamma$ 上计数 $N\ge1$，在其外为零。由定理 10.2 和推论的参数长度等式，
$$
\ell(\gamma)-\mathcal H^1(\Gamma)=\int_\Gamma(N-1)\,d\mathcal H^1.
$$
两项有限，因为 $\gamma$ 有有限 Lipschitz 常数、参数区间有界。因此等号恰在右侧的非负函数几乎处处为零时成立。例子是 $\gamma(t)=(\cos t,\sin t)$、$0\le t\le2\pi$：出发与结束参数是两个不同参数，映到同一点；除此之外恰经过每点一次。唯一重复的点的长度为零，所以有等号。
