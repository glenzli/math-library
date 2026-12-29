# #h-e024137daaec9c0e 有限原子平坦范数的尺度律

习题 #h-250e283e495e35ed（固定原子流的正尺度律）：对固定的有限点质量，证明 $\lambda\mapsto\mathcal F_\lambda(T)$ 是非减、分段仿射的凹函数。若 $D_t(x)=tx$ 且 $t>0$，比较 $\mathcal F_\lambda((D_t)_\#T)$ 与 $\mathcal F_{\lambda t}(T)$。

解答 #h-17582659c8f19af9（对应 @h-250e283e495e35ed）：每个固定配对的代价关于 $\lambda$ 为仿射，斜率 $\sum |x_i-y_j|z_{ij}\ge0$。故所有这些函数的下确界仍非减且凹。又对每个 $\lambda$ 都在同一紧的多面体上取线性目标最优，可选在它的一个极点上达到；多面体极点有限，因而这个下确界是有限个仿射函数的最小值，分段仿射。$x\mapsto tx$ 保留质量与行列容量，只把每个距离乘 $t$，所以所有配对成本刚好把 $\lambda$ 换成 $\lambda t$。由最小值公式得 $\mathcal F_\lambda((D_t)_\#T)=\mathcal F_{\lambda t}(T)$。
