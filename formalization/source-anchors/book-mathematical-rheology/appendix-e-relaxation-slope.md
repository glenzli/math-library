# #h-bd5eb6f0eb1bf526 正 Maxwell 谱的相对衰减率

习题 #h-d18db5f87e51503a（曲线为什么越往后显得越慢）。 设 $G$ 来自定义 3.1 中至少有一条 Maxwell 支路的模型，扣除平台得到 $F(t)=G(t)-E_\infty$。对 $t>0$ 定义 $q(t)=-F'(t)/F(t)$。证明 $q$ 不增，指出何时恒定、何时严格下降，并求 $\lim_{t\to\infty}q(t)$。

解答 #h-1c748dc1e4d223a2（对应 @h-d18db5f87e51503a）。由命题 3.4，合并相同衰减率后，$F(t)=\sum_{k=1}^m c_k e^{-\lambda_k t}$，其中 $m\ge1$，各权重为正，各衰减率互异。因此 $F(t)>0$。令
$$
p_k(t)=\frac{c_k e^{-\lambda_k t}}{F(t)}.
$$
于是 $p_k(t)>0$，$\sum_k p_k(t)=1$，且 $q(t)=\sum_k p_k(t)\lambda_k$。对 $q=-F'/F$ 求导，有
$$
\begin{aligned}
q'(t)
&=\frac{F'(t)^2-F(t)F''(t)}{F(t)^2}\\
&=q(t)^2-\sum_k p_k(t)\lambda_k^2
=-\sum_k p_k(t)\bigl(\lambda_k-q(t)\bigr)^2.
\end{aligned}
$$
最后一个等号用到了 $\sum_k p_k=1$ 和 $\sum_k p_k\lambda_k=q$。所以 $q'(t)\le0$。只有一种衰减率时，$q$ 恒等于该衰减率；有两种或更多时，因为每个 $p_k$ 都为正，不可能让所有平方同时为零，故 $q'(t)<0$，$q$ 严格下降。

设 $\lambda_*=\min_k\lambda_k$。在 $q(t)=(-F'(t))/F(t)$ 的分子和分母同乘 $e^{\lambda_*t}$，则所有比 $\lambda_*$ 快的项都趋于零，最慢项的权重在分子和分母中相消。故 $\lim_{t\to\infty}q(t)=\lambda_*$，即最长松弛时间的倒数。
