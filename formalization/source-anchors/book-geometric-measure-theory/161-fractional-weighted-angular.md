# #h-b34bb8be4d784b3c 依方向加权的分数径向极限

习题 #h-82b034f9694ff841（加权极限和各向异性系数）：若只对方向 $\theta$ 取权 $w(\theta)\ge0$ 并在 (40.2) 的外层积分乘它，其中 $w\in L^1(S^{d-1})$，写出对应的 $s\uparrow1$ 极限。各向同性常数会变成什么？

解答 #h-6bde6e1f90820165（对应 @h-82b034f9694ff841）：尾项把 $|S^{d-1}|$ 换为 $\|w\|_1$ 仍趋于零，短尺度差商由 $|Du|(\mathbb R^d)$ 控制，故可用 $w\,d\theta$ 作支配积分。极限为
$$
\int_{\mathbb R^d}\left(\int_{S^{d-1}}w(\theta)|\theta\cdot\nu(x)|\,d\theta\right)d|Du|(x).
$$
内层一般依赖方向 $\nu(x)$，不再是对所有法向相同的常数。
