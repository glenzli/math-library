# #h-29a2813a38c7f2ee 临界纤维的零面积

设 $U\subset\mathbb R^d$ 开，$f:U\to\mathbb R^k$ 为 $C^1$，且 $1\le k\le d$。令
$$
J_k f(x)=\sqrt{\det\bigl(Df(x)Df(x)^{\mathsf T}\bigr)}.
\tag{12.1}
$$
根号内是 $k$ 个行梯度的 Gram 行列式。这一定义给的是非负体积倍率，不是带方向的行列式。$k=1$ 时为 $|\nabla f|$；$k=d$ 时为 $|\det Df|$。由 Gram 矩阵的正定性判据，$J_k f>0$ 正好等价于 $Df$ 满秩。记满秩点集为 $R_f$，其余点集为 $C_f$。

记 $F_t=f^{-1}(t)$，用第八章的归一化 $\mathscr H^{d-k}$（$\mathscr H^0$ 为计数测度）。

引理 #h-297ae29bdb8cd8d1（临界部分几乎处处可以略去）：在上述 $C^1$ 假设下，对 $\mathcal L^k$ 几乎每个 $t$，都有 $\mathscr H^{d-k}(C_f\cap F_t)=0$。

证明。固定紧集 $K\subset C_f$。用边长 $\delta$ 的闭立方网格覆盖 $U$ 中的 $K$，只取碰到 $K$ 的格子 $Q$；足够细时每个这样的 $Q$ 都含在 $U$ 中，一共有 $O_K(\delta^{-d})$ 个。选 $x_Q\in K\cap Q$。由于 $Df$ 在 $K$ 的一个紧邻域内一致连续，存在 $\eta_\delta\to0$（取 $\eta_\delta\le1$），使
$$
\big|f(x)-f(x_Q)-Df(x_Q)(x-x_Q)\big|
\le \eta_\delta\sqrt d\,\delta\qquad (x\in Q).
\tag{12.4}
$$
这是沿线段积分导数差得到的。$Df(x_Q)$ 的像含在某个 $(k-1)$ 维线性子空间中，由导数统一有界可知：在与该子空间适配的正交坐标里，$f(K\cap Q)$ 含在一个盒子中，前 $k-1$ 边长至多 $C\delta$，最后一边长至多 $2\sqrt d\,\eta_\delta\delta$。故其 $k$ 维测度 $\le C'\eta_\delta\delta^k$。当 $k=1$，这就是第九章的一维振幅估计。

只要 $t$ 不在 $f(K\cap Q)$，该格子就不用参加 $K\cap F_t$ 的覆盖。因此归一化 Hausdorff 尺度费用满足
$$
\mathscr H^{d-k}_{\sqrt d\,\delta}(K\cap F_t)
\le C''\,\delta^{d-k}\sum_Q \mathbf1_{f(K\cap Q)}(t).
\tag{12.5}
$$
当 $d=k$ 时，每个格子的尺度费用取 $1$，极限是计数测度。右边各像集紧，所以上界可测；它的积分至多为
$$
C'''\,\delta^{d-k}\delta^{-d}\eta_\delta\delta^k=C'''\eta_\delta.
$$
沿任意趋零格长取下极限，用 Fatou 得此下极限几乎处处为零。左边的尺度费用趋于 $\mathscr H^{d-k}(K\cap F_t)$，所以结论对 $K$ 成立。将相对闭集 $C_f$ 按有界且离 $U$ 外部保持正距离的紧集耗尽（若 $U=\mathbb R^d$，直接用闭球），例外值是可数个零测集的并，故结论成立。
