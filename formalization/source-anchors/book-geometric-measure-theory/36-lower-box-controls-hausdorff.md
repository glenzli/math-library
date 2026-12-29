# #h-358b366a41367389 下盒维数与 Hausdorff 维数

习题 #h-9a553b620e07013a（较低的增长指数就够了）：设 $E\subset\mathbb R^d$ 非空有界，证明 $\dim_{\mathrm H}E\le\underline{\dim}_{\mathrm B}E$。给定 $s>\underline{\dim}_{\mathrm B}E$ 时，只需要找到任意小的合适尺度，不必控制每一个小尺度上的覆盖数。

解答 #h-b3089d329e4ae3e0（对应 @h-9a553b620e07013a）：固定 $s>\underline{\dim}_{\mathrm B}E$，再选一个数 $t$，使 $\underline{\dim}_{\mathrm B}E<t<s$。由命题 4.4，在 $r_n=2^{-n}$ 中有无穷多个尺度满足
$$
\frac{\log N_{r_n}(E)}{\log(1/r_n)}<t,
\qquad\text{因而}\qquad
N_{r_n}(E)\le r_n^{-t}.
$$
在这些尺度中的任意一个，取由 $N_{r_n}(E)$ 块组成的覆盖。每块的直径至多为 $r_n$，故直径的 $s$ 次幂之和至多为
$$
N_{r_n}(E)r_n^s\le r_n^{s-t}.
$$
给定任意 $\delta,\varepsilon>0$，可在上述无穷多个尺度中取一个满足 $r_n<\delta$ 和 $r_n^{s-t}<\varepsilon$ 的尺度。于是按第一章《覆盖尺度与 Hausdorff 测度》的定义，和例 4.8 一样，任意尺度限制下的覆盖总和都能任意小，故 $\mathcal H^s(E)=0$。这对每个 $s>\underline{\dim}_{\mathrm B}E$ 都成立，因此 $\dim_{\mathrm H}E\le\underline{\dim}_{\mathrm B}E$。
