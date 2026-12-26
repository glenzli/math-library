# 第三章　压缩整颗星时，能量往哪边变

把一个平衡星体的所有半径同时缩小一点，引力势能会降低，而压缩会提高物质的内能。哪一项变化更快？静力方程逐层平衡，局部斜率却不能直接回答这个比较。先将平衡式累加，得到连接引力势能与全星压强积分的维里恒等式，再用它消去同形缩放的能量一阶变化。这样可以直接从两个幂次读出这族变分的二阶性质。

## 3.1　边界压力与静态标量维里恒等式

沿用[第一章](01_spherical_mass_and_hydrostatic_equilibrium.md)的球形星体及 SI 单位。用 $\mathrm dm=m'(r)\,\mathrm dr$ 表示质量元，用 $\mathrm dV=4\pi r^2\,\mathrm dr$ 表示体积元。球的体积记为 $V=4\pi R^3/3$，压强的体积积分记为 $\Pi=\int_0^R P\,\mathrm dV$，其单位为焦耳。

设引力势 $\Phi$ 如第一章取无穷远为零。以 $W=\frac12\int_0^R \Phi\,\mathrm dm$ 记牛顿引力自能。系数 $1/2$ 使相互作用只计每对质量一次。将势写成球壳叠加的形式，

$$
\Phi(r)=-G\,\frac{m(r)}r-G\int_r^R\frac{m'(s)}s\,\mathrm ds
\qquad(0<r\le R).
$$

这个式子可由第一章的 $\Phi$ 公式对 $\int_r^R m(s)/s^2\,\mathrm ds$ 分部积分得到。两项都在 $r=0$ 有限，因为 $m(r)=O(r^3)$、$m'(r)=O(r^2)$。将第二项对质量积分，交换积分次序得

$$
\int_0^R m'(r)\int_r^R\frac{m'(s)}s\,\mathrm ds\,\mathrm dr
=\int_0^R\frac{m'(s)}s\int_0^s m'(r)\,\mathrm dr\,\mathrm ds
=\int_0^R\frac{m(s)}s\,\mathrm dm(s).
$$

被积函数非负且有限可积，因而交换合法。第一项给出同一积分，所以

$$
W=-\int_0^R\frac{Gm(r)}r\,\mathrm dm(r)<0.
\tag{3.1}
$$

其量纲与 $\Pi$ 相同，负号来自零势的选择与吸引作用。这个式子也可以读成由内向外组装各球壳，每次将新的质量元放到已有内部质量的引力势中。

**定理 3.1（静态标量维里恒等式）。** 在第一章模型下，任意满足静力平衡和 $P(R)=P_{\mathrm s}$ 的星体都有

$$
W+3\Pi-3P_{\mathrm s}V=0 .
\tag{3.2}
$$

**证明。** 以 $4\pi r^3$ 乘静力方程 $P'=-Gm\rho/r^2$。右侧恰为 $-(Gm/r)m'(r)$，在半径上积分等于 $W$。左侧分部积分，

$$
\int_0^R 4\pi r^3 P'(r)\,\mathrm dr
=4\pi R^3P_{\mathrm s}-3\int_0^R P(r)\,4\pi r^2\,\mathrm dr.
$$

中心边界项为零，因为 $P$ 有限。两边相等即得 (3.2)。$\square$

**例 3.1（均匀球的两条核算路径）。** 设球的密度 $\bar\rho=3M/(4\pi R^3)$。将 $m(r)=M(r/R)^3$ 和 $\mathrm dm=3Mr^2/R^3\,\mathrm dr$ 代入 (3.1)，得

$$
W=-\frac{3GM^2}{R^6}\int_0^R r^4\,\mathrm dr=-\frac{3GM^2}{5R}.
$$

另一方面，第一章的压强曲线满足 $P-P_{\mathrm s}=A(1-(r/R)^2)$，其中 $A=3GM^2/(8\pi R^4)$。所以

$$
\Pi-P_{\mathrm s}V
=4\pi R^3A\left(\frac13-\frac15\right)
=\frac{GM^2}{5R}.
$$

两条计算各自给出可核对的量，代入 (3.2) 恰相消。外压对 $\Pi$ 的贡献是 $P_{\mathrm s}V$，正好对应分部积分的表面项。

有必要区分全局等式和逐层平衡。为看出差别，在固定 $\bar\rho$ 及 $P_{\mathrm s}=0$ 的均匀球上设 $x=r/R$、$0<|\varepsilon|<1$，把静力压力替换为

$$
\widetilde P(r)=A(1-x^2)\bigl[1+\varepsilon(x^2-3/7)\bigr].
$$

它在内部为正，在表面为零。因为

$$
\int_0^1 x^2(1-x^2)(x^2-3/7)\,\mathrm dx
=\frac{2}{35}-\frac37\cdot\frac{2}{15}=0,
$$

$\Pi$ 与 $W$ 都保持原值，故 (3.2) 仍然成立。然而压力函数已改变，违反第一章命题 1.1 中给定密度和表面压力时的唯一性，所以这个剖面并不逐层平衡。加权积分的相消可以掩盖局部力的不平衡。

## 3.2　让每个质量壳乘上同一个尺度

现在取一颗实际满足静力方程的零外压星体。对 $\lambda>0$，让原来位于 $r$ 的质量壳移到 $\lambda r$，各壳质量保持不变。这种试探变分称为**同形缩放**。尺度因子无量纲，星面移至 $\lambda R$，密度变为

$$
\rho_\lambda(\lambda r)=\lambda^{-3}\rho(r).
$$

根据 (3.1)，在各壳上 $m_\lambda(\lambda r)=m(r)$，质量元也不变，故引力能为 $W_\lambda=\lambda^{-1}W$。

内能需要独立的物质假设。取常数绝热指数 $\gamma>1$，在每个质量壳上假定 $P/\rho^\gamma$ 在缩放中保持恒定。它允许不同壳的常数不同，因而这里的 $\gamma$ 无需等于第二章静态剖面的幂律指数。按单位质量内能 $e$ 的绝热关系 $\mathrm de=-P\,\mathrm d(1/\rho)=P\,\mathrm d\rho/\rho^2$，在一条这样的质量壳曲线上积分，可取 $e=P/((\gamma-1)\rho)$，忽略沿这条曲线不变的加法常数。在星体内部 $\rho>0$；表面的单点值不进入质量积分。这样得到原有内能 $U=\Pi/(\gamma-1)>0$，且

$$
U_\lambda=\lambda^{-s}U,\qquad s=3(\gamma-1)>0.
$$

例如压缩到 $\lambda=1/2$，每个质量壳密度变为八倍，同壳的 $e$ 乘 $8^{\gamma-1}$。这正是 $U_\lambda/U$ 的缩放因子。关于按质量壳进行的绝热变分及其在动力学中的附加条件，可参见 [普林斯顿 AST 403 讲义《Dynamical Stability of Spherical Stars》，式 (d.1)–(d.5)](https://www.astro.princeton.edu/~gk/A403/dynstab.pdf)。

## 3.3　临界指数 $4/3$ 来自两个幂次

**定理 3.2（同形缩放的能量判据）。** 在上面的零外压与常绝热指数假设下，同形缩放族的内能与引力势能之和为

$$
E(\lambda)=U\lambda^{-s}+W\lambda^{-1}.
\tag{3.3}
$$

在 $\lambda=1$ 处有 $E'(1)=0$，且 $E''(1)=(3\gamma-4)|W|$。若 $\gamma>4/3$，$\lambda=1$ 是该族唯一的全局最小点。若 $1<\gamma<4/3$，它是唯一的全局最大点。若 $\gamma=4/3$，$E$ 在该族上恒定。

**证明。** 能量缩放已经分别算出。用 $W=-3\Pi$ 和 $sU=3\Pi$，得 $W=-sU$。所以

$$
E'(\lambda)=sU\lambda^{-s-1}(\lambda^{s-1}-1),\qquad
E''(1)=s(s-1)U=(3\gamma-4)|W|.
$$

当 $s>1$，括号在 $0<\lambda<1$ 为负，在 $\lambda>1$ 为正，故在 $1$ 取严格全局最小。当 $0<s<1$，括号在两个区间的符号反转，故在 $1$ 取严格全局最大。若 $s=1$，(3.3) 变成 $(U+W)/\lambda=0$。$\square$

**例 3.2（同一个剖面的一次放大试验）。** 取[第二章](02_polytropes_and_lane_emden.md)的 $n=1$ 星，假定它沿原来的 $P=K\rho^2$ 响应缩放，故 $\gamma=2$、$s=3$。原态 $W=-3U$。在 $\lambda=2$ 处，

$$
E(2)=U/8-3U/2=-11U/8,\qquad E(1)=-2U .
$$

引力能变得较不负所增加的能量，多于内能降低所释放的能量，净增加 $5U/8$。当 $\gamma$ 降至 $4/3$，两个能量项缩放为同一幂次，且由原态平衡恰好抵消。这解释了为何临界值出现在这个指数。

能量计算只试验由一个参数决定的位移 $r\mapsto\lambda r$。允许各层独立位移时，能量沿其他方向的变化需要另算。尤其对于非均匀剖面，把缩放后的压力和引力代回径向加速度，一般会让每层具有不同的相对加速度。习题 3.5 会直接检验这个差别。

## 习题

<div data-mb-exercise="index-one-gravitational-energy">

**3.1　求 $n=1$ 星的引力能。** 对第二章的 $n=1$ 解，直接积分 $\Pi$，再用 (3.2) 把 $W$ 表示成 $GM^2/R$ 的倍数。

</div>

<div data-mb-exercise="finite-homologous-energy-changes">

**3.2　压至一半与胀至两倍。** 在零外压模型中取 $\gamma=5/3$。分别求 $\lambda=1/2$ 和 $\lambda=2$ 时的 $E(\lambda)-E(1)$，并比较两者。

</div>

<div data-mb-exercise="soft-adiabatic-scaling-limits">

**3.3　较软响应的两个端点。** 若 $\gamma=6/5$，求 $E(1)/U$、$E''(1)/U$ 和 $E(\lambda)$ 在 $\lambda\downarrow0$ 与 $\lambda\to\infty$ 时的极限。对于足够大的 $\lambda$，能量从哪一侧趋向该极限？

</div>

<div data-mb-exercise="constant-exterior-pressure-variation">

**3.4　固定外压的体积功。** 令平衡态外压为常数 $P_{\mathrm s}>0$，在缩放时用加上外压功的函数 $\mathcal E(\lambda)=U\lambda^{-s}+W\lambda^{-1}+P_{\mathrm s}V\lambda^3$。用 (3.2) 求 $\mathcal E'(1)$ 和 $\mathcal E''(1)$，并判断 $\gamma=4/3$ 时的局部曲率。

</div>

<div data-mb-exercise="homologous-acceleration-mismatch">

**3.5　各壳能否按一个尺度一起加速？** 对零外压星体在某一缩放态，设 $P_\lambda(\lambda r)=\lambda^{-3\gamma}P(r)$，$\rho_\lambda(\lambda r)=\lambda^{-3}\rho(r)$。将压力梯度与引力代入牛顿径向加速度，算出在 $\lambda r$ 处的值。若 $\gamma\ne4/3$ 且 $\lambda\ne1$，说明要让该值等于所有质量壳共用的 $\lambda'' r$，原来的密度须满足什么条件。

</div>

[查看习题解答](SOLUTIONS.md#第三章)
