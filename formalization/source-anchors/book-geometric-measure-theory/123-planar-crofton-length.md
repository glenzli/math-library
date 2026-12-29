# #h-15a2a604c9f663d6 平面 Crofton 长度公式

定理 #h-a51efe941aa2e50c（平面 Crofton 长度公式）：在上述假设下，
$$
\mathscr H^1(E)=\frac12\int_0^\pi\int_{\mathbb R}
           N_E(\theta,t)\,dt\,d\theta .
\tag{13.2}
$$
交点计数在二元参数 $(\theta,t)$ 中 Lebesgue 可测（取乘积测度的完备化），允许两边为无穷。

**证明。** 先补上联合可测性，不能只从每个方向的可测性推出。若 $K\subset E$ 紧，给正整数 $m$，条件 $N_K(\theta,t)\ge m$ 等价于存在 $m$ 个在 $K$ 中的截线交点，它们两两相距至少 $1/r$，其中 $r$ 可以在正整数中任取其一。对固定 $r$，把这些点作为附加变量：条件在 $\theta\in[0,\pi]$、$t$ 的一个包含 $p_\theta(K)$ 的闭有界区间以及 $K^m$ 的乘积里是闭的。因此投到 $(\theta,t)$ 后仍是紧集；对 $r$ 取可数并，再限于半开角区间，给出 Borel 集。由此 $N_K$ 可测。

第十一章引理 11.2 中的紧近似应用到前述各双 Lipschitz 块：在每个有界 Borel 参数集内用 Lebesgue 内正则性取紧集，送到 $E$ 内，遗漏部分的长度为零。将得到的所有紧集列为 $K_j\subset E$，取前 $j$ 个的有限并 $Q_j$，使 $Q_j$ 紧且递增。于是 $N_{\bigcup_j Q_j}=\sup_j N_{Q_j}$，是可测函数。对余下的零长集 $Z=E\setminus\bigcup_j Q_j$，为每个整数 $r\ge1$ 用球 $B(x_i,r_i)$ 覆盖它且 $\sum_i r_i<2^{-r}$。遇到哪个球，截线参数就满足 $|t-p_\theta(x_i)|\le r_i$。这些 Borel 带的并在乘积空间的测度不超过 $2\pi\,2^{-r}$，由对每个角度量出各带的 $t$ 长度得到。遇到 $Z$ 的参数同时在所有这些并里，故包含于同一个乘积零测集。这样 $N_E$ 在完备乘积测度下可测。

现在用命题 13.1 与 Tonelli（右侧被积函数可由逐块选择的 $\tau_E$ 写出一个非负联合可测代表）：
$$
\begin{aligned}
\int_0^\pi\int_{\mathbb R} N_E(\theta,t)\,dt\,d\theta
&=\int_E\left(\int_0^\pi |u_\theta\cdot\tau_E(x)|\,d\theta\right)d\mathscr H^1(x)\\
&=2\,\mathscr H^1(E).
\end{aligned}
$$
最后一步因为对任一单位切向，内积分平移角度后仍是半圈上的 $|\cos|$ 积分，等于 $2$。公式没有对倒向作第二次计数；若改用 $[0,2\pi)$ 的有向法向角，前因子会变成 $1/4$。这一按直线计量的思想起源于 [Crofton 的原论文](https://doi.org/10.1098/rstl.1868.0008)。
