# 第二章　节点加密以后怎样保证解也靠近

即使在真正的解上，求积误差已很小，离散方程若接近奇异，解出来的误差仍可能很大。第一章给出了一个共同的紧性控制。利用它可以证明，如果连续齐次方程只有零解，足够细的节点系统就都可逆，而且逆算子的范数有统一上界。随后才有理由把一个求积误差变成解的误差。

<a id="nystrom-uniform-invertibility"></a>

## 2.1 从齐次方程推出统一稳定性

沿用[第一章](01_midpoint_nystrom_operators.md)的 $I,X,K,K_N$。固定 $\lambda\in\mathbb C$，设连续齐次方程 $u-\lambda Ku=0$ 在 $X$ 中只有零解。

**定理 2.1（足够细网格上的一致可逆性）。** 存在 $N_0\ge1$ 和 $C<\infty$，使每个 $N\ge N_0$ 的 $\mathrm{Id}-\lambda K_N$ 都可逆，且

$$
\|(\mathrm{Id}-\lambda K_N)^{-1}\|\le C.
$$

连续算子 $\mathrm{Id}-\lambda K$ 也可逆。对任意 $g\in X$，相应解 $u$ 和 $u_N$ 满足

$$
u_N-u=(\mathrm{Id}-\lambda K_N)^{-1}\lambda(K_N-K)u,\qquad
\|u_N-u\|_\infty\le C|\lambda|\,\|(K_N-K)u\|_\infty. \tag{2.1}
$$

**证明。** 先证明稳定下界。若对足够大的 $N$ 没有统一的正下界，存在 $N_m\ge m$ 和单位向量 $w_m$，使 $\|w_m-\lambda K_{N_m}w_m\|_\infty<1/m$。由集体紧性，可取子列使 $K_{N_m}w_m$ 在 $X$ 中趋于某个 $v$。于是 $w_m$ 趋于 $w=\lambda v$，且 $\|w\|_\infty=1$。用第一章的统一算子界和固定输入收敛，

$$
\|K_{N_m}w_m-Kw\|_\infty
\le M\|w_m-w\|_\infty+\|(K_{N_m}-K)w\|_\infty\longrightarrow0 .
$$

故 $v=Kw$，从而 $w-\lambda Kw=0$，与齐次假设矛盾。于是存在 $c>0$ 和 $N_0$，使 $\|w-\lambda K_Nw\|_\infty\ge c\|w\|_\infty$ 对这些 $N$ 一致成立。

这给出离散单射性。为证满射，设 $F_N$ 是 $K_N$ 的值域，为有限维空间。$\mathrm{Id}-\lambda K_N$ 把 $F_N$ 送入自身，在其中也是单射，故为满射。对任意 $g\in X$，可以在 $F_N$ 中求解 $z-\lambda K_Nz=\lambda K_Ng$。令 $u_N=g+z$，便有 $u_N-\lambda K_Nu_N=g$。由下界，$\|u_N\|_\infty\le c^{-1}\|g\|_\infty$，给出所需统一逆范数界。

再对同一个 $g$ 验证连续满射。解列 $(u_N)$ 有界，故由集体紧性，$(K_Nu_N)$ 有收敛子列。沿此子列，$u_N=g+\lambda K_Nu_N$ 也收敛，极限记为 $u$。如上式的分拆可知 $K_Nu_N\to Ku$，故 $u-\lambda Ku=g$，而齐次假设给出唯一性。取子列的范数极限，还得到 $\|u\|_\infty\le c^{-1}\|g\|_\infty$，所以连续逆有界。

最后把确切等式相减，$(\mathrm{Id}-\lambda K_N)(u_N-u)=\lambda(K_N-K)u$。左乘离散逆给出 (2.1)。第一章已知右端的求积误差趋零，故整个解列都一致趋于 $u$。$\square$

若只知道每个固定输入有 $K_Nw\to Kw$，那么把输入改成随 $N$ 变化的近零模态 $w_m$ 后，上述证法需要额外的子列收敛。集体紧性恰好给出这一子列。习题 2.5 将构造一个失去该条件时离散逆始终不存在的模型。

<a id="nystrom-midpoint-error-bounds"></a>

## 2.2 中点的对称性怎样提高精度

令 $u$ 为连续方程的解，记 $\Phi_x(y)=k(x,y)u(y)$。由 (2.1)，只需给每个 $\Phi_x$ 的中点误差一个对 $x$ 一致的估计。

**命题 2.2（两个中点误差界）。** 若 $\Phi_x$ 对 $y$ 一致为 $L$-Lipschitz，则

$$
\|(K_N-K)u\|_\infty\le\frac{L}{4N}.
$$

若每个 $\Phi_x$ 对 $y$ 有连续二阶导数，且 $|\Phi_x''(y)|\le A$ 对所有 $x,y$ 成立，则

$$
\|(K_N-K)u\|_\infty\le\frac{A}{24N^2}.
$$

在定理 2.1 的假设下，解误差分别最多为这些界乘 $C|\lambda|$。

**证明。** 设 $h=1/N$。在中点 $\tau$ 的小区间上写 $y=\tau+r$，其中 $-h/2\le r\le h/2$。用 Lipschitz 界，积分与中点值乘以 $h$ 的差至多 $L\int_{-h/2}^{h/2}|r|\,dr=Lh^2/4$。$N$ 个区间求和便得第一式。

若有二阶导数界，在中点作一次展开，余项绝对值至多 $Ar^2/2$。一阶项是 $\Phi_x'(\tau)r$，在对称区间上的积分为零。剩余误差绝对值至多 $(A/2)\int_{-h/2}^{h/2}r^2\,dr=Ah^3/24$。求和得第二式。最后引用 (2.1)。$\square$

## 2.3 直接计算一个二阶误差

取 $k(x,y)=xy$、$\lambda=1$ 和 $g(x)=x$。对单位球有 $\|Ku\|_\infty\le\int_0^1y\,dy=1/2$，所以齐次式 $u=Ku$ 只有零解。连续方程的右侧 $g+Ku$ 总是 $x$ 的倍数。令 $u(x)=cx$，则 $c=1+c\int_0^1 y^2\,dy=1+c/3$，故 $c=3/2$。

离散方程令 $u_N(x)=c_Nx$，得到 $c_N=1+c_N N^{-1}\sum_j\tau_j^2$。在每个小区间积分 $y^2=(\tau+r)^2$ 时，线性项积分为零，二次项的积分为 $h^3/12$。这给出

$$
\frac1N\sum_{j=1}^N\tau_j^2=\frac13-\frac1{12N^2},\qquad
c_N=\frac{12N^2}{8N^2+1}.
$$

因此一致误差为 $3/[2(8N^2+1)]$，而 $N^2\|u-u_N\|_\infty\to3/16$。在这个模型上，二阶量级能由精确解和离散解的差直接看到。

## 习题

<div data-mb-exercise="nystrom-02-neumann-bound">

**2.1　直接得到稳定常数。** 若 $\|K_N\|\le M$ 且 $|\lambda|M<1$，用算子几何级数证明每个节点尺度都可逆，并求对 $N$ 一致的逆范数上界。

</div>

<div data-mb-exercise="nystrom-02-near-singular">

**2.2　唯一性附近的放大。** 取 $k=1$ 和实数 $0\le\lambda<1$。求 $\|(\mathrm{Id}-\lambda K)^{-1}\|$ 及 $\|(\mathrm{Id}-\lambda K_N)^{-1}\|$ 的准确值，并说明 $\lambda=1$ 时齐次方程发生什么。

</div>

<div data-mb-exercise="nystrom-02-residual">

**2.3　右端和节点求解都带误差。** 在定理 2.1 中，给定 $\widetilde g_N\in X$ 及近似函数 $\widetilde u_N$，满足 $\|(\mathrm{Id}-\lambda K_N)\widetilde u_N-\widetilde g_N\|_\infty\le\varepsilon_N$。给出 $\|\widetilde u_N-u\|_\infty$ 关于右端误差、求解余量和求积误差的上界。

</div>

<div data-mb-exercise="nystrom-02-lipschitz-solution">

**2.4　从核和右端估计求积误差。** 若 $g$ 是 $L_g$-Lipschitz 的，且 $k$ 关于 $x,y$ 分别一致为 $L_x,L_y$-Lipschitz，先给出 $u$ 的一个 Lipschitz 常数，再求每个 $\Phi_x(y)=k(x,y)u(y)$ 的统一 Lipschitz 常数。把它代入命题 2.2。

</div>

<div data-mb-exercise="nystrom-02-compactness-counterexample">

**2.5　缺了统一紧性会怎样。** 在 $X=C([0,1];\mathbb C)$ 中，令 $x_N=1/N$、$\psi_N(x)=(1-2N|x-x_N|)_+$，并定义 $A_Nu=(u(x_N)-u(0))\psi_N$。证明 $A_N$ 一致有界且对每个固定 $u$ 有 $A_Nu\to0$，但 $\mathrm{Id}-A_N$ 对每个 $N$ 都非单射。进一步验证这族算子不具集体紧性。

</div>
