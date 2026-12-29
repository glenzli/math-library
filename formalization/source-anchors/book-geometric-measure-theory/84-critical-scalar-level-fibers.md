# #h-319cbac126a5e0fc 临界标量纤维

引理 #h-430484666b24fa51（临界纤维几乎处处面积为零）：在上述 $C^1$ 条件下，对 Lebesgue 几乎每个 $t\in\mathbb R$，
$$
\mathscr H^{d-1}(C_f\cap\Sigma_t)=0 .
\tag{9.3}
$$

**证明。** 先固定紧集 $K\subseteq C_f$。用边长 $\delta$ 的闭格子覆盖空间，只考虑与 $K$ 相交的那些格子 $Q$。因为 $K$ 紧且包含于开集 $U$，在 $\delta$ 充分小时，所有这些格子都在 $U$ 内；因 $K$ 有界，数目至多为 $C_K\delta^{-d}$。在每个格子中固定一个 $K$ 点，梯度在它处为零；在 $K$ 的一个紧邻域内，梯度一致连续，因此有不依赖格子的 $\eta_\delta\to0$，使得 $\sup_Q|\nabla f|\le\eta_\delta$。利用格子是凸的，$f$ 在 $K\cap Q$ 上的振幅至多为 $\eta_\delta\sqrt d\,\delta$。令 $I_Q$ 为从该集合的最小函数值到最大函数值的闭区间，包括振幅为零时的单点。

对任意 $t$，格子中只有 $t\in I_Q$ 的那些格子才能接触 $K\cap\Sigma_t$。于是该水平截面的归一化尺度费用有上界
$$
\mathscr H_{\sqrt d\,\delta}^{d-1}(K\cap\Sigma_t)
\le M_\delta(t):=\frac{1}{c_{d-1}}
(\sqrt d\,\delta)^{d-1}\sum_{Q:Q\cap K\ne\varnothing}\mathbf 1_{I_Q}(t).
\tag{9.4}
$$
这里仍用（8.1）的常数，即尺度费用也除以 $c_{d-1}$。函数 $M_\delta$ 是非负可测的。使用区间长度界与格子数界，
$$
\int_{\mathbb R}M_\delta(t)\,dt
\le \frac{C_K}{c_{d-1}}\delta^{-d}
(\sqrt d\,\delta)^{d-1}\,(\eta_\delta\sqrt d\,\delta)
=\frac{C_K d^{d/2}}{c_{d-1}}\,\eta_\delta\ \longrightarrow\ 0 .
$$
取任意趋于零的格长序列 $\delta_i$。由尺度费用的定义，$\mathscr H^{d-1}(K\cap\Sigma_t)\le\liminf_i M_{\delta_i}(t)$。对右边用 Fatou 引理可知它几乎处处为零。这个步骤只对明确可测的上界函数用 Fatou，不需要预先证明 $K$ 的纤维面积随 $t$ 可测。最后 $C_f$ 在 $U$ 中相对闭，用紧子集可数耗尽它；将可数个零测例外高度合起来，再用 Hausdorff 测度次可加性，即得（9.3）。
