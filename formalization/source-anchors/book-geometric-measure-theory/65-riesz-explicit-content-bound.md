# #h-63cc8066cd2cc23b 有限 Riesz 能量与 Hausdorff 内容

以下 $d\ge1$、$t>0$，测度都指 $\mathbb R^d$ 上有限非负的 Borel 测度。

习题 #h-6b446649b9bad2bd（有限 Riesz 能量的定量内容下界）：设 $E$ 是 Borel 集，$\mu$ 集中在 $E$ 上，总质量 $M>0$，且 $I_t(\mu)=I<\infty$。用命题 7.3 的证明得到定量界 $\mathcal H_\infty^t(E)\ge M^2/(2^{t+2}I)$。提示：取势不超过 $2I/M$ 的部分。

解答 #h-d924d96eb57c825c（对应 @h-6b446649b9bad2bd）：$I>0$，因为核在每个点对上都严格正，总乘积质量为 $M^2>0$（核可为无穷，但不能为零）。由 Markov 不等式，$A=\{x\in E:U_t^\mu(x)\le2I/M\}$ 的质量至少为 $M/2$。对 $x\in A$，有 $\mu(\overline B(x,r))\le(2I/M)r^t$。将 $\mu$ 限制为 $\nu=\mu|_A$；对任意球，若其与 $A$ 相交，取交中的点重新作中心并把半径加倍，得到 $\nu(\overline B(x,r))\le (2I/M)2^t r^t$，不交情形为零。由命题 6.2，
$$
\mathcal H_\infty^t(E)\ge\frac{\nu(E)}{(2I/M)2^t}
\ge \frac{M^2}{2^{t+2}I}.
$$
这里使用的是不限制覆盖尺度的内容界，而非先取测度极限再倒推的结论。
