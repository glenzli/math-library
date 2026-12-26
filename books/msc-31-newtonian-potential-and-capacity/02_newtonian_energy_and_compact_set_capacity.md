# 第二章　单位电荷怎样在紧集上取得最低能量

半径相同的均匀实球和均匀球壳在球外给出完全相同的位势。现在允许电荷在闭球内自由分配，并把两点之间的相互作用算进总能量。哪里会聚集电荷？同样的问题可以问任意紧集，包括细线和只含可数个点的闭集。要回答它，先得保证能量最小者存在，再从最小者的位势判断电荷如何分配。

## 2.1 近距离相互作用与容量

沿用[第一章](01_newtonian_kernel_and_spherical_means.md)的 $d\ge 3$、$\Phi$、$c_d$ 和 $U_\mu$。对两个有限非负紧支 Borel 测度 $\mu,\nu$，定义互能和自能

$$
I(\mu,\nu)=\iint \Phi(x-y)\,d\mu(x)\,d\nu(y),\qquad I(\mu)=I(\mu,\mu).
$$

它们取值于 $[0,+\infty]$。对称性和 $I(\mu,\nu)=\int U_\mu\,d\nu$ 均由 Tonelli 定理得到。若 $\mu$ 在一点有质量 $m>0$，则对角线上该点对的积测度为 $m^2$，使 $I(\mu)=+\infty$。零测度自能为零。

对紧集 $K\subset\mathbb R^d$，令 $\mathcal P(K)$ 为在 $K$ 上质量为一的 Borel 概率测度族，视为全空间中支撑在 $K$ 上的测度。定义

$$
w(K)=\inf_{\mu\in\mathcal P(K)} I(\mu),\qquad \operatorname{Cap}(K)=1/w(K),
$$

约定 $\inf\varnothing=+\infty$ 和 $1/(+\infty)=0$，故空集容量为零。若 $K$ 的直径 $D>0$，对 $x,y\in K$ 有 $\Phi(x-y)\ge c_dD^{2-d}$，从而 $w(K)\ge c_dD^{2-d}>0$。非空零直径紧集是单点，自能无穷大。由此容量总是有限，正容量等价于存在支撑在 $K$ 上的有限能量概率测度。若 $K\subset L$，则 $\mathcal P(K)\subseteq\mathcal P(L)$，故 $\operatorname{Cap}(K)\le\operatorname{Cap}(L)$。

## 2.2 为什么取极限时能量只会降低

设 $K$ 非空紧。弱收敛 $\mu_j\to\mu$ 指对所有实值 $f\in C(K)$ 有 $\int f\,d\mu_j\to\int f\,d\mu$。证明最小者存在，需要在这个意义下取极限，并控制对角线上可能发散的能量。

**引理 2.1（概率测度的子列与能量下半连续）。** $\mathcal P(K)$ 中任意序列都有弱收敛的子列，极限仍在 $\mathcal P(K)$。若 $\mu_j\to\mu$ 弱，则 $I(\mu)\le\liminf_j I(\mu_j)$。

**证明。** 取内部包含 $K$ 的半开大立方体，逐层把每个立方体等分为 $2^d$ 个半开的子立方体。每层只有有限个小格 $Q$。逐层选择子列并取对角子列，使每个格的质量趋于某个 $p_Q\in[0,1]$。每个父格的极限质量等于子格质量之和，根格的质量为一。若 $p_Q>0$，格 $Q$ 必与 $K$ 相交。

为构造极限测度，从区间 $[0,1)$ 开始，递归把表示父格的半开区间依各子格的质量 $p_Q$ 分割为半开子区间。长度零的区间为空。对每个 $t\in[0,1)$，逐层有一条通过正质量格的嵌套路线。给每个与 $K$ 相交的格指定一个点 $x_Q\in K\cap Q$。第 $n$ 层读取路线上的 $x_Q$，得到一个简单函数 $X_n(t)$。对每个 $t$，所选点从第 $n$ 层起都落在同一个直径趋零的格中，故 $X_n(t)$ 收敛到某个 $X(t)\in K$。极限可测，把 $[0,1)$ 上的 Lebesgue 概率测度经 $X$ 推前，得到 $\mu\in\mathcal P(K)$。

对 $f\in C(K)$，记 $\epsilon_n$ 为 $f$ 在距离不超过第 $n$ 层格直径的点之间的最大振幅，故 $\epsilon_n\to0$。在第 $n$ 层，$\int f\,d\mu_j$ 与 $\sum_Q\mu_j(Q)f(x_Q)$ 相差至多 $\epsilon_n$。不交 $K$ 的格省去。$\int f\,d\mu$ 与 $\sum_Q p_Q f(x_Q)$ 也相差至多 $\epsilon_n$，因为 $X(t)$ 落在路线格的闭包内。对固定 $n$ 先沿已选子列取 $j\to\infty$，再令 $n\to\infty$，得到所需弱收敛。

接着令 $k_m(x,y)=\min(\Phi(x-y),m)$，其中 $m$ 是正整数。它将对角线赋值为 $m$ 后在 $K\times K$ 上连续。以 $g_j(x)=\int k_m(x,y)\,d\mu_j(y)$、$g(x)=\int k_m(x,y)\,d\mu(y)$ 表示其内层积分。弱收敛给出各固定 $x$ 的 $g_j(x)\to g(x)$。$k_m$ 一致连续，且各测度质量都为一，所以 $g_j$ 和 $g$ 有共同的连续模。对 $K$ 取有限细网，先在网点用逐点收敛，再用共同连续模控制邻点，就得到一致收敛。因此

$$
\int g_j\,d\mu_j\longrightarrow \int g\,d\mu,
$$

因为将 $g_j$ 换成 $g$ 的误差由 $\sup_K|g_j-g|$ 控制，而 $g$ 连续。每个截断能量的极限至多 $\liminf_j I(\mu_j)$。固定 $\mu$ 时令 $m\to\infty$，用单调收敛得到所求下半连续性。$\square$

若 $w(K)<+\infty$，对一列自能趋向 $w(K)$ 的概率测度用这个引理，其子列极限能量至多 $w(K)$，而定义保证不会更小。要判断这个最小者是否唯一，需要比较两个分布之差的能量。

## 2.3 把有号差分的能量写成平方

两份有限能量电荷的差是有号测度。尝试直接展开它的自能，须先保证互能有限。为此，将核表示为高斯核的正权叠加。令 $\alpha=(d-2)/2>0$，写 $\Gamma(\alpha)=\int_0^\infty u^{\alpha-1}e^{-u}\,du$。换元 $u=s|x-y|^2$，得到

$$
\Phi(x-y)=\frac{c_d}{\Gamma(\alpha)}\int_0^\infty s^{\alpha-1}e^{-s|x-y|^2}\,ds.
$$

在 $x=y$ 时，积分和左端同时为 $+\infty$。配方后对 $z\in\mathbb R^d$ 积分，得到

$$
e^{-s|x-y|^2}=\left(\frac{4s}{\pi}\right)^{d/2}
\int_{\mathbb R^d}e^{-2s|x-z|^2}e^{-2s|y-z|^2}\,dz.
$$

这里使用 $\int_{\mathbb R}e^{-u^2}\,du=\sqrt\pi$，将一维积分的平方改写为二维极坐标积分即可得到。记 $G_\mu(s,z)=\int e^{-2s|z-x|^2}\,d\mu(x)$。在 $(0,\infty)\times\mathbb R^d$ 上用正权测度

$$
d\lambda(s,z)=\frac{c_d}{\Gamma(\alpha)}s^{\alpha-1}\left(\frac{4s}{\pi}\right)^{d/2}\,ds\,dz.
$$

**引理 2.2（严格正定的能量）。** 设 $\mu,\nu$ 为有限、非负、紧支 Borel 测度，且 $I(\mu),I(\nu)<+\infty$。则 $I(\mu,\nu)\le\sqrt{I(\mu)I(\nu)}$。差分能量

$$
I(\mu-\nu):=I(\mu)+I(\nu)-2I(\mu,\nu)
$$

非负，且等于零当且仅当 $\mu=\nu$。

**证明。** 对非负测度，Tonelli 定理与两个高斯公式给出 $I(\mu,\nu)=\int G_\mu G_\nu\,d\lambda$。取相同的两个测度可见 $G_\mu,G_\nu\in L^2(\lambda)$。由 Cauchy–Schwarz 不等式知互能有限。差分能量于是有意义，且恰为 $\int|G_\mu-G_\nu|^2\,d\lambda$。这也等于有号差分的双重积分，因为 $|\mu-\nu|\le\mu+\nu$ 且 $I(\mu+\nu)<+\infty$。

若平方积分为零，则对几乎所有 $s>0$，$G_\mu(s,\cdot)-G_\nu(s,\cdot)$ 几乎处处为零。对固定的 $s$ 这两个函数连续，所以对上述 $s$，差值在每个 $z$ 都为零。选这样的 $s_j\to\infty$。写 $\eta=\mu-\nu$，归一化高斯核后得到 $H_{s_j}*\eta=0$，其中 $H_s(z)=(2s/\pi)^{d/2}e^{-2s|z|^2}$ 是积分为一的核。对连续紧支函数 $f$，卷积 $H_s*f$ 一致趋于 $f$：在位移小于 $\delta$ 的部分用 $f$ 的一致连续性，在其余部分用界 $2\sup|f|$ 乘以 $H_s$ 的尾质量，换元 $z\mapsto\sqrt{2s}\,z$ 可见该尾质量趋于零。故

$$
\int f\,d\eta=\lim_{j\to\infty}\int (H_{s_j}*f)\,d\eta
=\lim_{j\to\infty}\int f(z)(H_{s_j}*\eta)(z)\,dz=0.
$$

交换积分的绝对值由 $\sup|f|$ 乘以 $|\eta|(\mathbb R^d)$ 控制。有限紧支测度由这些连续测试函数确定：任何闭子集 $F$ 的指示函数在共同紧支集上都可以用 $\max(1-n\operatorname{dist}(x,F),0)$ 逼近，乘一个在共同紧支集上等于一的连续紧支函数即可用控制收敛确定 $F$ 的质量。闭集生成 Borel 集，因而 $\mu=\nu$。反向由平方恒等式直接得到。$\square$

## 2.4 最小者的位势怎样筛出电荷分布

称 $\mu_*\in\mathcal P(K)$ 为平衡测度，若 $I(\mu_*)=w(K)<+\infty$。对 $K$ 的 Borel 子集 $E$，若任意有限能量概率测度 $\rho\in\mathcal P(K)$ 都满足 $\rho(E)=0$，称 $E$ 在 $K$ 中为容量零集。若 $E$ 本身紧，这等价于前面定义的 $\operatorname{Cap}(E)=0$。确实，任何给 $E$ 正质量的有限能量 $\rho$ 都能限制在 $E$ 上再归一化，成为 $E$ 上的有限能量概率测度。反向只须把 $E$ 上的有限能量概率测度视为 $K$ 上的测度。

**定理 2.3（平衡测度与一阶变分）。** 若紧集 $K$ 的容量为正，则 $K$ 有唯一平衡测度 $\mu_*$。对任意有限能量概率测度 $\nu\in\mathcal P(K)$，

$$
\int U_{\mu_*}\,d\nu\ge w(K).
$$

集合 $\{x\in K:U_{\mu_*}(x)<w(K)\}$ 在 $K$ 中为容量零集，且 $U_{\mu_*}=w(K)$ 在 $\mu_*$ 几乎处处成立。反过来，若有限能量概率测度 $\mu\in\mathcal P(K)$ 对所有有限能量概率测度 $\nu\in\mathcal P(K)$ 都满足 $\int U_\mu\,d\nu\ge I(\mu)$，则 $\mu=\mu_*$。

**证明。** 存在性已由引理 2.1 得到。对有限能量的 $\mu,\nu$ 及 $0\le t\le1$，按引理 2.2 展开有限的能量项，得

$$
I((1-t)\mu+t\nu)
= I(\mu)+2t\bigl(I(\mu,\nu)-I(\mu)\bigr)+t^2I(\mu-\nu).
$$

若 $\mu,\nu$ 同为最小者，取 $t=1/2$，能量变为 $w(K)-I(\mu-\nu)/4$。引理 2.2 排除了 $\mu\ne\nu$。若 $\mu=\mu_*$，混合后的能量至少是 $w(K)$。减去 $I(\mu_*)$、除以 $2t$ 并令 $t\downarrow0$，得到 $I(\mu_*,\nu)\ge w(K)$。这也给出逆向判断：若 $I(\mu,\nu)\ge I(\mu)$，取 $t=1$ 即得 $I(\nu)\ge I(\mu)$，而无穷能量的竞争者满足同一不等式。

令 $E_m=\{x\in K:U_{\mu_*}(x)\le w(K)-1/m\}$，$m\ge 1$。由第一章的下半连续性，每个 $E_m$ 都是紧集。若它允许有限能量概率测度 $\nu$，则 $\int U_{\mu_*}\,d\nu\le w(K)-1/m$，与一阶不等式冲突。因此每个 $E_m$ 都是容量零集，它们的可数并 $\{U_{\mu_*}<w(K)\}\cap K$ 同样是容量零集。特别地，$U_{\mu_*}\ge w(K)$ 在 $\mu_*$ 几乎处处成立。积分恰等于 $I(\mu_*)=w(K)$，迫使 $U_{\mu_*}=w(K)$ 在 $\mu_*$ 几乎处处成立。$\square$

## 2.5 球、球面和点

取 $K=\overline{B(0,R)}$，$R>0$。[第一章球壳公式](01_newtonian_kernel_and_spherical_means.md)表明 $U_{\sigma_R}=c_d R^{2-d}$ 在整个闭球上恒定，包含球面。于是 $I(\sigma_R)=c_dR^{2-d}<+\infty$。对任意在闭球上的概率测度 $\nu$，互能都等于 $I(\sigma_R)$，定理 2.3 给出

$$
\mu_*=\sigma_R,\qquad \operatorname{Cap}(\overline{B(0,R)})=(d-2)\omega_{d-1}R^{d-2}.
$$

在球面 $S(0,R)$ 上也可用同一个候选者和同一个常位势验证，因此球面容量与闭球相同。球面在 $\mathbb R^d$ 中的 Lebesgue 测度为零，它的正容量由有限自能的表面积测度给出。单点同样具有零 Lebesgue 测度，但唯一允许的概率测度是自能无穷的点质量，故容量为零。球面与单点的对照来自近距离相互作用的可积性。

在 $d=3$ 时，$\omega_2=4\pi$，半径 $R$ 的球容量为 $4\pi R$。对比第一章的均匀实球，它的体积测度不等于平衡测度，因而有更高能量。直接将第一章球内公式用径向概率密度 $3r^2/R^3$ 积分，得到 $I(\mu_R)=\frac{6}{5}\frac{1}{4\pi R}$，比球壳的 $\frac{1}{4\pi R}$ 大五分之一。

## 习题

<div data-mb-exercise="newton-02-scaling">

**2.1　平移与缩放。** 对任意紧集 $K\subset\mathbb R^d$、$a\in\mathbb R^d$、$\lambda>0$，证明 $\operatorname{Cap}(a+\lambda K)=\lambda^{d-2}\operatorname{Cap}(K)$。说明正容量时平衡测度怎样移动，并处理 $\lambda=0$ 时集合像的容量。

</div>

<div data-mb-exercise="newton-02-countable-compacts">

**2.2　点可以无限多。** 证明任意可数紧集的容量为零。以 $\{0\}\cup\{e_1/n:n=1,2,\ldots\}$ 为例，说明距离零点任意近的点也无法承担有限能量的概率分布。

</div>

<div data-mb-exercise="newton-02-two-sphere-energy">

**2.3　电荷移动到较外层。** 设 $0<r<R$。求 $K=S(0,r)\cup S(0,R)$ 的容量和平衡测度。对 $0\le t\le 1$，再精确计算 $I(t\sigma_r+(1-t)\sigma_R)-w(K)$。

</div>

<div data-mb-exercise="newton-02-growth-and-critical-segment">

**2.4　小球质量与临界线段。** 设 $\mu\in\mathcal P(K)$，且对每个 $x\in K$、$0<r\le1$ 有 $\mu(B(x,r))\le Cr^s$，其中 $C<\infty$、$s>d-2$。借助积分分层证明 $I(\mu)<\infty$。再对 $d=3$，把单位线段划成 $n$ 个等长小段，用 Cauchy–Schwarz 不等式证明不论怎样在该线段上分配概率，自能都为无穷。均匀线段测度满足 $s=1$ 的增长界，说明严格指数条件的作用。

</div>

<div data-mb-exercise="newton-02-decreasing-compact-sets">

**2.5　逐层缩小的紧集。** 若 $K_1\supseteq K_2\supseteq\cdots$ 为紧集，$K=\bigcap_n K_n$，证明 $\operatorname{Cap}(K_n)\downarrow\operatorname{Cap}(K)$。在极限容量为正的情形，说明平衡测度的全部序列在 $\mathcal P(K_1)$ 中弱收敛。

</div>
