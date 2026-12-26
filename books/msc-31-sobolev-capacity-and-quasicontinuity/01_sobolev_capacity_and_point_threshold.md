# 第一章　把一个集合托到高度一需要多少能量

想在一个很小的球中把函数保持在高度一，最直接的办法是在稍大的球壳里让它快速下降到零。球变小时，函数值的积分代价会减小，但下降越集中，梯度项就越昂贵。点周围能否用任意小的能量实现这个障碍，取决于维数与可积指数。先在开邻域上陈述障碍，便能处理尚未挑选点值代表的 Sobolev 函数，再把关于单点的计算用于任意多个集合的覆盖。

## 1.1 开邻域上的能量下确界

固定 $n\ge1$、$1<p<\infty$，对 $u\in W^{1,p}(\mathbb R^n)$ 记

$$
\mathcal E_p(u)=\int_{\mathbb R^n}(|u|^p+|\nabla u|^p)\,dx=\|u\|_{1,p}^p.
$$

对任意集合 $E\subseteq\mathbb R^n$，定义 **Sobolev 容量**

$$
\operatorname{Cap}_p(E)=\inf\{\mathcal E_p(u):u\in W^{1,p}(\mathbb R^n),\ \exists\ U\text{ 开},\ E\subseteq U,\ u\ge1\text{ 几乎处处于 }U\}.
$$

取无穷为无候选时的下确界。条件中的几乎处处始终指 Lebesgue 测度，因而对同一个 $W^{1,p}$ 等价类的代表独立。对开集 $E$，障碍可直接取 $u\ge1$ 几乎处处于 $E$，因为 $E$ 本身就是开邻域。对任意 $E$，每个候选在某个 $U\supseteq E$ 上满足 $\int_U|u|^p\,dx\ge |U|$，故

$$
\operatorname{Cap}_p(E)\ge |E|^*,
$$

其中 $|E|^*$ 是 Lebesgue 外测度。容量为零的集合一定 Lebesgue 零测。

以下计算用到两个基本 Sobolev 事实。截取到大球再用光滑卷积逼近表明 $C_c^\infty(\mathbb R^n)$ 在 $W^{1,p}$ 中稠密。截断时取在 $B_R$ 内恒一的光滑截函数，梯度有 $O(R^{-1})$ 界，乘积法则与尾部积分给出截断收敛。对截断后的函数，卷积同时逼近函数和弱导数，因为 $L^p$ 中平移连续。另一个事实是 $W^{1,p}$ 可闭嵌入 $L^p(\mathbb R^n;\mathbb R^{n+1})$，其像由弱导数的测试恒等式刻画，故是闭子空间。由 $1<p<\infty$ 时 $L^p$ 的反身性，$W^{1,p}$ 中有界序列存在弱收敛子列，其范数对弱极限下半连续。

## 1.2 合并障碍与可数次可加

**引理 1.1（绝对值和最大值）。** 对实值 $u,v\in W^{1,p}$，$|u|$ 和 $\max\{u,v\}$ 都属于 $W^{1,p}$，且

$$
\mathcal E_p(|u|)\le\mathcal E_p(u),\qquad
\mathcal E_p(\max\{u,v\})\le\mathcal E_p(u)+\mathcal E_p(v).
$$

**证明。** 对具有有界导数且 $\eta(0)=0$ 的光滑函数 $\eta$，用光滑序列逼近 $u$，可得 $\nabla\eta(u)=\eta'(u)\nabla u$。具体说，$\eta(u_j)\to\eta(u)$ 于 $L^p$ 由 Lipschitz 界给出。沿几乎处处收敛的子列，$\eta'(u_j)\nabla u_j\to\eta'(u)\nabla u$ 于 $L^p$，将差分拆成导数一致有界乘以 $\nabla u_j-\nabla u$ 与 $[\eta'(u_j)-\eta'(u)]\nabla u$ 两项，分别由强收敛及支配收敛控制。弱导数的测试恒等式可传到极限。

令 $\eta_\varepsilon(t)=\sqrt{t^2+\varepsilon^2}-\varepsilon$，则 $0\le\eta_\varepsilon(t)\le|t|$ 且 $|\eta_\varepsilon'(t)|\le1$。令 $\varepsilon\downarrow0$，由支配收敛在函数和梯度上分别得到 $|u|$ 和 $\operatorname{sgn}(u)\nabla u$，其中 $\operatorname{sgn}(0)=0$。这证明第一个能量界。再用恒等式 $\max\{u,v\}=(u+v+|u-v|)/2$，得到最大值在 $u>v$ 处的梯度为 $\nabla u$，在 $u<v$ 处为 $\nabla v$，在 $u=v$ 处为 $(\nabla u+\nabla v)/2$，这些公式都按几乎处处理解。最大值的 $p$ 次绝对值由 $|u|^p+|v|^p$ 控制，而梯度的 $p$ 次方由 $|\nabla u|^p+|\nabla v|^p$ 控制，等值处使用凸性即可。$\square$

**定理 1.2（容量是外测度，且可由开集逼近）。** $\operatorname{Cap}_p(\varnothing)=0$，容量单调且可数次可加，并满足

$$
\operatorname{Cap}_p(E)=\inf_{U\supseteq E,\,U\ \text{开}}\operatorname{Cap}_p(U).
$$

**证明。** 空集可取零函数，单调性由障碍包含关系给出。对可数次可加性，若 $\sum_j\operatorname{Cap}_p(E_j)=\infty$，不等式自动成立。否则给定 $\varepsilon>0$，对 $E_j$ 选开邻域 $U_j$ 与可行函数 $u_j$，使 $\mathcal E_p(u_j)\le\operatorname{Cap}_p(E_j)+\varepsilon2^{-j}$。引理 1.1 允许取 $u_j\ge0$。有限最大值 $v_N=\max_{1\le j\le N}u_j$ 的能量至多为 $\sum_j\mathcal E_p(u_j)$，因此在 $W^{1,p}$ 中有界。$v_N$ 非降且 $v_N^p\le\sum_j|u_j|^p\in L^1$，故其逐点极限 $v$ 几乎处处有限，且 $v_N\to v$ 于 $L^p$。弱收敛子列的函数极限只能是 $v$，所以 $v\in W^{1,p}$，且 $\mathcal E_p(v)\le\sum_j\mathcal E_p(u_j)$。

在每个 $U_j$ 上 $v\ge u_j\ge1$ 几乎处处。去掉可数并的例外零集，得 $v\ge1$ 几乎处处于开集 $\bigcup_j U_j$。于是它对 $\bigcup_j E_j$ 可行。令 $\varepsilon\downarrow0$ 得可数次可加性。最后对外逼近恒等式，单调性给出一侧。反向任取 $E$ 的可行函数和对应开邻域 $U$，同一函数对 $U$ 可行，因此 $\operatorname{Cap}_p(U)\le\mathcal E_p(u)$。对 $u$ 取下确界便得到等式。$\square$

## 1.3 单点的临界指数

**定理 1.3（点容量阈值）。** 在 $1<p<\infty$ 的范围内，若 $p\le n$，则每个单点容量为零。若 $p>n$，则存在 $c_{n,p}>0$，使每个单点的容量至少为 $c_{n,p}$。

**证明。** 平移不改变能量，故只需处理 $\{0\}$。若 $p<n$，取一个在 $B_1$ 内恒一、支撑在 $B_2$ 中的光滑截函数 $\varphi$。$\varphi(x/r)$ 对原点可行，其函数项为 $r^n\|\varphi\|_p^p$，梯度项为 $r^{n-p}\|\nabla\varphi\|_p^p$，都随 $r\downarrow0$ 趋零。

若 $p=n$，条件 $p>1$ 保证 $n\ge2$。在 $0<r<1$ 时用径向函数

$$
u_r(x)=\begin{cases}
1,& |x|\le r,\\
\log(1/|x|)/\log(1/r),&r<|x|<1,\\
0,&|x|\ge1.
\end{cases}
$$

它在分界球面连续，分段光滑，按球壳分块积分时边界项互相抵消，因此其弱梯度是各块的经典梯度。由极坐标，若 $\sigma_{n-1}$ 是单位球面的面积，

$$
\int |\nabla u_r|^n\,dx
=\frac{\sigma_{n-1}}{[\log(1/r)]^n}\int_r^1\frac{dt}{t}
=\sigma_{n-1}[\log(1/r)]^{1-n}\longrightarrow0.
$$

又 $|u_r|\le1$、支撑在闭单位球内，且在原点以外逐点趋零，所以其 $L^n$ 项也趋零。

若 $p>n$，先对 $v\in C_c^\infty(\mathbb R^n)$ 沿从原点出发的射线积分，对每个单位方向 $\omega$ 及 $1/2\le t\le1$，有 $|v(0)|\le|v(t\omega)|+\int_0^1|\nabla v(s\omega)|\,ds$。把第一项在环壳 $1/2\le|x|\le1$ 上平均，并把第二项按角度平均，得到

$$
|v(0)|\le C_n\left(\int_{B_1}|v(x)|\,dx+\int_{B_1}|\nabla v(x)|\,|x|^{1-n}\,dx\right)
\le C_{n,p}\|v\|_{1,p}.
$$

最后的不等式是 Hölder，不等式中权重的 $L^{p'}(B_1)$ 积分有限，因为 $(n-1)p'<n$ 等价于 $p>n$，其中 $p'=p/(p-1)$。在 $n=1$ 时对两条射线平均，权重恒为一。平移此估计并对所有基点取上确界，得 $\|v\|_\infty\le C_{n,p}\|v\|_{1,p}$。利用光滑逼近，任意 $u\in W^{1,p}$ 的近似列因这个估计在一致范数下 Cauchy，极限为连续函数且几乎处处等于 $u$。若 $u$ 对原点可行，这个连续代表在原点取值至少为 $1$，否则在原点附近小于 $1$ 的开球具有正测度，与障碍矛盾。于是 $\mathcal E_p(u)\ge C_{n,p}^{-p}$。取下确界完成证明。$\square$

## 习题

<div data-mb-exercise="sobcap-01-ball-bounds">

**1.1　球的体积项与梯度项。** 对开球 $B_R$ 构造径向截函数，在 $|x|\le R$ 取 $1$、在 $|x|\ge2R$ 取 $0$、其间线性下降。证明 $\omega_n R^n\le\operatorname{Cap}_p(B_R)\le 2^n\omega_n(R^n+R^{n-p})$，其中 $\omega_n=|B_1|$。

</div>

<div data-mb-exercise="sobcap-01-planar-log-cutoff">

**1.2　平面对数截断的精确梯度项。** 取 $p=n=2$、$r=e^{-m}$（$m>0$），对定理 1.3 的截函数求梯度的平方积分，且证明函数的平方积分不超过 $\pi e^{-2m}+\pi/(2m^2)$。

</div>

<div data-mb-exercise="sobcap-01-dense-countable-set">

**1.3　稠密点集与其闭包。** 在 $n\ge2$、$1<p\le n$ 时，设 $E=\mathbb Q^n\cap[0,1]^n$，分别求 $E$ 的容量及其闭包容量的正下界。这说明取闭包会怎样改变容量？

</div>

<div data-mb-exercise="sobcap-01-max-min">

**1.4　同一对障碍同时控制并与交。** 证明 $\mathcal E_p(\max\{u,v\})+\mathcal E_p(\min\{u,v\})\le\mathcal E_p(u)+\mathcal E_p(v)$。用此式证明任意 $E,F$ 的容量满足 $\operatorname{Cap}_p(E\cup F)+\operatorname{Cap}_p(E\cap F)\le\operatorname{Cap}_p(E)+\operatorname{Cap}_p(F)$。

</div>

<div data-mb-exercise="sobcap-01-line-point">

**1.5　实线上一个点的二次容量。** 当 $n=1$、$p=2$，先在两条半轴分别积分 $(v^2)'$，证明 $\mathcal E_2(v)\ge2|v(0)|^2$ 对光滑紧支撑 $v$ 成立，并延拓到 $W^{1,2}$ 的连续代表。再用 $u_r(x)=\exp(-\max\{|x|-r,0\})$ 计算 $\operatorname{Cap}_2(\{0\})$。

</div>
