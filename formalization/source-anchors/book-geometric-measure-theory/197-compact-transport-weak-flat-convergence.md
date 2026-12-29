# #h-82cd69ce2586bac3 带符号测度的弱收敛与平坦范数

习题 #h-7d9e14d5a6eb211c（弱收敛推出平坦范数收敛）：设 $T_j,T$ 是支集共同包含在紧集 $K$ 内的带符号测度，$T_j$ 对每个连续测试函数弱收敛到 $T$，且 $\sup_j\mathbf M(T_j)<\infty$。证明对固定 $\lambda>0$，$\mathcal F_\lambda(T_j-T)\to0$。提示：若不收敛，从验证距离的测试函数中抽取一致收敛子列。

解答 #h-1b5a452fb15d0060（对应 @h-7d9e14d5a6eb211c）：假定某个子列的平坦范数始终大于等于 $\eta>0$，由 (35.2) 选各自满足 $|\varphi_j|\le1,\operatorname{Lip}(\varphi_j)\le\lambda$ 的最优函数。限制到紧集 $K$ 后，这些函数一致有界且等度连续；由 Arzelà–Ascoli 再取子列，使 $\varphi_j\to\varphi$ 一致。极限保持原有的两个约束，可延拓到整个空间作为连续测试函数，必要时乘一个在 $K$ 上恒一的紧支截断。于是
$$
|(T_j-T)(\varphi_j)|
\le |(T_j-T)(\varphi)|+
(\mathbf M(T_j)+\mathbf M(T))\|\varphi_j-\varphi\|_{\infty,K}\longrightarrow0.
$$
第一项由弱收敛，第二项由质量界及一致收敛，这与其始终大于等于 $\eta$ 矛盾。
