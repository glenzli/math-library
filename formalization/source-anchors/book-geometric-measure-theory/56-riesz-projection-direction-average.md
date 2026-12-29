# #h-30f930e4d9283935 投影能量的方向平均

对 $0\le\theta<\pi$，记 $e_\theta=(\cos\theta,\sin\theta)$，$P_\theta:\mathbb R^2\to\mathbb R$ 定义为 $P_\theta x=\langle x,e_\theta\rangle$。这是把正交投影到该方向直线后，用单位向量表示为一个标量。对于平面测度 $\mu$，写 $\mu_\theta=(P_\theta)_*\mu$。

引理 #h-9e3eddde9d581b15（投影能量的方向平均）：对 $0<t<1$，令
$$
c_t=\frac1\pi\int_0^\pi|\cos\theta|^{-t}\,d\theta.
$$
则 $0<c_t<\infty$，而对平面有限非负 Borel 测度 $\mu$，
$$
\frac1\pi\int_0^\pi I_t(\mu_\theta)\,d\theta=c_t I_t(\mu)
\tag{7.4}
$$
两端可取无穷。

**证明。** 对非零 $w\in\mathbb R^2$，选一个方向角 $\varphi$ 使 $w=|w|e_\varphi$，则 $|P_\theta w|^{-t}=|w|^{-t}|\cos(\theta-\varphi)|^{-t}$。后一个角度因子以 $\pi$ 为周期，所以它在任一长度为 $\pi$ 的区间的积分相同。在 $\pi/2$ 附近，令 $u=|\theta-\pi/2|$，有 $|\cos\theta|=\sin u\ge2u/\pi$ 对 $0\le u\le\pi/2$ 成立（正弦曲线在该区间位于端点弦线上方）。因此 $|\cos\theta|^{-t}\le(\pi/2)^t u^{-t}$，$t<1$ 时在零附近可积，且 $c_t$ 有限为正。若 $w=0$，角平均和 $c_t|w|^{-t}$ 都按无穷解释。

按照推前测度的积分公式，对每个 $\theta$，
$$
I_t(\mu_\theta)=\int\int |P_\theta(x-y)|^{-t}\,d\mu(x)\,d\mu(y).
$$
联合核非负 Borel 可测，包括零投影处的无穷值。因此可用 Tonelli 先算关于 $\theta$ 的平均，再积分于各点对，所得就是式（7.4）。
