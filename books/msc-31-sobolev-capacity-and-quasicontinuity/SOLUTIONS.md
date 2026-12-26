# 习题解答

## 第一章　把一个集合托到高度一需要多少能量

<div data-mb-solution="sobcap-01-ball-bounds-answer" data-mb-for="sobcap-01-ball-bounds">

**1.1　球的体积项与梯度项。** 取 $v(x)=\max(0,\min(1,2-|x|/R))$。它等于一于开球 $B_R$，所以对 $B_R$ 可行。它在内球和外域的弱梯度为零，在球壳 $R<|x|<2R$ 梯度范数为 $1/R$。分块积分时两侧台阶值连续，故没有额外的边界导数项。由 $|v|\le1$ 和梯度界，

$$
\mathcal E_p(v)\le |B_{2R}|+R^{-p}|B_{2R}|=2^n\omega_n(R^n+R^{n-p}).
$$

容量支配 Lebesgue 外测度，给出 $\operatorname{Cap}_p(B_R)\ge|B_R|=\omega_nR^n$。

</div>

<div data-mb-solution="sobcap-01-planar-log-cutoff-answer" data-mb-for="sobcap-01-planar-log-cutoff">

**1.2　平面对数截断的精确梯度项。** 在 $e^{-m}<|x|<1$ 上，梯度范数为 $1/(m|x|)$，其余处梯度为零。用半径 $s$ 积分得到

$$
\int |\nabla u_r|^2\,dx=\frac{2\pi}{m^2}\int_{e^{-m}}^1\frac{ds}{s}=\frac{2\pi}{m}.
$$

内球中 $u_r=1$，贡献为 $\pi e^{-2m}$。球壳部分可以向内延拓上界，得到

$$
\frac{2\pi}{m^2}\int_{e^{-m}}^1 s(\log(1/s))^2\,ds
\le\frac{2\pi}{m^2}\int_0^\infty e^{-2t}t^2\,dt=\frac{\pi}{2m^2}.
$$

最后用 $t=\log(1/s)$ 与两次分部积分。两部分相加给出所需界。

</div>

<div data-mb-solution="sobcap-01-dense-countable-set-answer" data-mb-for="sobcap-01-dense-countable-set">

**1.3　稠密点集与其闭包。** 定理 1.3 说明每个单点容量为零，而 $E$ 可数，故由可数次可加性 $\operatorname{Cap}_p(E)=0$。$E$ 在闭立方体中稠密，故 $\overline E=[0,1]^n$。由容量支配外测度，$\operatorname{Cap}_p(\overline E)\ge|[0,1]^n|=1$。因此取闭包能够把零容量变成正容量。

</div>

<div data-mb-solution="sobcap-01-max-min-answer" data-mb-for="sobcap-01-max-min">

**1.4　同一对障碍同时控制并与交。** 最小值满足 $\min(u,v)=(u+v-|u-v|)/2$，因此与最大值一样属于 $W^{1,p}$。在 $u\ne v$ 的位置，它们的梯度对就是 $(\nabla u,\nabla v)$ 的某种排列。在 $u=v$ 的位置，两个梯度均是 $(\nabla u+\nabla v)/2$，所以梯度的两个 $p$ 次方之和由凸性至多为 $|\nabla u|^p+|\nabla v|^p$。点值的 $p$ 次绝对值之和恰好与原函数对相等，积分给出能量界。

若右边两个容量之和有限，对 $E,F$ 分别取能量接近各自容量的 $u,v$，及其开邻域 $U,V$。最大值在 $U\cup V$ 上几乎处处达到一，最小值在 $U\cap V$ 上也如此，分别为并与交的候选。用能量界并令两个近似误差趋零，即得容量不等式。右边无限时不等式自动成立。

</div>

<div data-mb-solution="sobcap-01-line-point-answer" data-mb-for="sobcap-01-line-point">

**1.5　实线上一个点的二次容量。** 右半轴上因 $v$ 紧支撑，由微积分基本定理及 $2|v v'|\le v^2+|v'|^2$，

$$
|v(0)|^2=-\int_0^\infty (v^2)'\,dx\le\int_0^\infty(v^2+|v'|^2)\,dx.
$$

左半轴同理，此时积分 $(v^2)'$ 本身给出 $|v(0)|^2$。相加得 $\mathcal E_2(v)\ge2|v(0)|^2$。通过光滑紧支撑函数的 $W^{1,2}$ 逼近，以及定理 1.3 中 $p>n$ 时的一致范数估计，原点的值亦收敛，所以不等式延拓到连续代表。每个可行函数在原点至少为一，故容量至少为 $2$。

对 $u_r$，在 $[-r,r]$ 上恒为一，所以对原点可行，内段能量为 $2r$。两段外尾对称，各自满足 $|u_r'|=u_r$，每段的能量是 $2\int_r^\infty e^{-2(x-r)}\,dx=1$。连续的分段公式给出上述弱导数，所以 $\mathcal E_2(u_r)=2r+2$。令 $r\downarrow0$，得 $\operatorname{Cap}_2(\{0\})=2$。

</div>

## 第二章　去掉小容量的开集以后恢复连续性

<div data-mb-solution="sobcap-02-dense-modification-answer" data-mb-for="sobcap-02-dense-modification">

**2.1　修改稠密点集以后。** 当 $p\le n$，每个单点零容量，故可数集 $D$ 也零容量。给定 $\varepsilon>0$，由容量的开逼近选开集 $G\supseteq D$，容量小于 $\varepsilon$。在 $G^c$ 上 $\mathbf1_D$ 恒为零，故准连续。$D$ 零测保证它代表零 Sobolev 函数。由于 $D$ 及其余集都在空间中稠密，每个点的任意邻域内函数值都同时取 $0$ 与 $1$，故处处不连续。

若 $p>n$，每个非空集容量至少为 $c_{n,p}>0$。取 $\varepsilon<c_{n,p}$，定义中的异常开集只能为空。因此准连续要求在全空间连续，而把零函数仅在单点改为非零会使该点不连续。

</div>

<div data-mb-solution="sobcap-02-fill-hole-answer" data-mb-for="sobcap-02-fill-hole">

**2.2　填上开集中的点洞。** $G\cup V=B_2$，$V\setminus G=\{0\}$ 是 Lebesgue 零测集。对开集 $G$ 可行的 $u$ 已在 $G$ 上几乎处处达到一，向障碍集补进去一个 Lebesgue 零测集不改变这个几乎处处条件。因为补完后的 $B_2$ 仍开，所以同一函数对 $B_2$ 可行。结合单调性，得 $\operatorname{Cap}_p(G)=\operatorname{Cap}_p(B_2)$。即使单点自身有正容量，这个证明也成立。单独给该点施加障碍，要求在它的整个开邻域上几乎处处满足条件，而已挖掉点的球覆盖了那个邻域几乎所有位置。

</div>

<div data-mb-solution="sobcap-02-tail-bound-answer" data-mb-for="sobcap-02-tail-bound">

**2.3　给逼近列一个明确的尾界。** 引理 2.1 给出第 $j$ 个超阈集的容量至多 $(2^j2^{-3j})^p=2^{-2jp}$。由可数次可加性，

$$
\operatorname{Cap}_p(G_m)\le\sum_{j\ge m}2^{-2jp}=\frac{2^{-2mp}}{1-2^{-2p}}.
$$

在 $G_m$ 外，$|u_{j+1}-u_j|\le2^{-j}$ 对每个 $j\ge m$ 成立。逐项相加得到 $|u_k-u_m|\le\sum_{j=m}^{k-1}2^{-j}\le2^{1-m}$，其中 $k=m$ 时和为空，函数差为零。

</div>

<div data-mb-solution="sobcap-02-subsequence-convergence-answer" data-mb-for="sobcap-02-subsequence-convergence">

**2.4　强收敛列的准处处子列。** 准连续代表的差仍准连续。为一个任意正的误差阈值，先对两个函数各自选容量小于一半的异常开集，在二者的并之外两函数都连续，差也连续。于是可把定理 2.4 用于 $\widetilde u_{j_k}-\widetilde u$。选严格递增的 $j_k$ 使 $\|u_{j_k}-u\|_{1,p}^p\le2^{-k(p+1)}$，并令 $E_k=\{|\widetilde u_{j_k}-\widetilde u|>2^{-k}\}$。则

$$
\operatorname{Cap}_p(E_k)\le2^{kp}2^{-k(p+1)}=2^{-k}.
$$

对 $Z=\bigcap_m\bigcup_{k\ge m}E_k$，有 $\operatorname{Cap}_p(Z)\le\sum_{k\ge m}2^{-k}$ 对每个 $m$ 成立，故 $Z$ 的容量为零。在其余每点只会有限次超过相应阈值，从而子列的代表逐点收敛。

</div>

<div data-mb-solution="sobcap-02-uniform-versus-energy-answer" data-mb-for="sobcap-02-uniform-versus-energy">

**2.5　能量收敛何时迫使一致收敛。** 当 $p>n$，点容量下界和定理 2.4 应用于差的准连续代表，得

$$
\|\widetilde u_j-\widetilde u\|_\infty\le c_{n,p}^{-1/p}\|u_j-u\|_{1,p}\longrightarrow0.
$$

这里差函数准连续，因为可同时去掉两个原代表的异常开集。若 $1<p<n$，取第一章在原点附近恒一且值域在 $[0,1]$ 内的截函数 $\varphi(x/r)$。其能量随 $r\downarrow0$ 趋于零，但最大值为一。若 $p=n\ge2$，取第一章 $u_r$ 的对数截断，函数项和梯度项均趋于零，最大值仍为一。这两族函数都是连续的，所以给出了准连续代表能量收敛但非一致收敛的例子。

</div>
