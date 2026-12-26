# 第一章　怎样给一族曲线计量

在一条加权线段上，给经过高权重区域的长度增加一点密度，可能比在低权重区域做同样的事昂贵得多。如果每条从一端到另一端的曲线都必须积到至少一单位密度，怎样分配密度才最省代价？度量空间中仍有弧长，因此这类约束可以跟随曲线追踪。先把约束与体积代价写清楚，再去看哪些曲线族可以用任意低的代价满足，以及这种性质怎样随空间变换保留。

## 1.1 每条曲线的约束与全空间的代价

设 $(X,d)$ 为度量空间，$\mu$ 是在有界集上有限的 Borel 测度。本册的曲线是按弧长参数化的非恒定可求长曲线 $\gamma:[0,\ell_\gamma]\to X$。具体说，限制到任意子区间 $[s,t]$ 的度量长度为 $t-s$，因而 $\gamma$ 是 $1$-Lipschitz 的。对非负 Borel 函数 $\rho:X\to[0,\infty]$，定义

$$
\int_\gamma\rho\,ds=\int_0^{\ell_\gamma}\rho(\gamma(t))\,dt.
$$

这里沿参数积分，因此曲线重走同一段时仍按每次走过计量。对曲线族 $\Gamma$，若 $\int_\gamma\rho\,ds\ge1$ 对每条 $\gamma\in\Gamma$ 成立，称 $\rho$ 对 $\Gamma$ **可行**。给定 $1\le p<\infty$，定义曲线族的 **$p$-模**为

$$
\operatorname{Mod}_{p,\mu}(\Gamma)=\inf_{\rho\ \text{对 }\Gamma\text{ 可行}}\int_X\rho^p\,d\mu.
$$

允许模为无穷。空族无曲线约束，所以模为零。$\mu$ 衡量密度的体积代价，弧长由 $d$ 决定。例如在 $[0,2]$ 取 Lebesgue 测度，常数 $\rho=1/2$ 对两端的连接曲线可行，因为它们的长度至少为 $2$。对 $p=2$，这给出的代价是 $1/2$，稍后会证明它恰为下确界。

## 1.2 零模族的无限积分判据

**定理 1.1（模的可数运算）。** $\operatorname{Mod}_{p,\mu}$ 对曲线族包含关系单调，并满足可数次可加性，即

$$
\operatorname{Mod}_{p,\mu}\left(\bigcup_{j\ge1}\Gamma_j\right)
\le \sum_{j\ge1}\operatorname{Mod}_{p,\mu}(\Gamma_j).
$$

**证明。** 若 $\Gamma_1\subseteq\Gamma_2$，对 $\Gamma_2$ 可行的密度也对 $\Gamma_1$ 可行，给出单调性。证明不等式时可设右边有限。给定 $\varepsilon>0$，对各族选能量至多比其模多 $\varepsilon2^{-j}$ 的可行密度 $\rho_j$，令 $\rho=(\sum_j\rho_j^p)^{1/p}$。它逐点支配每个 $\rho_j$，故对并集可行。由单调收敛，$\int_X\rho^p\,d\mu=\sum_j\int_X\rho_j^p\,d\mu$，所以并集的模至多是右边加 $\varepsilon$。令 $\varepsilon$ 趋零即得结论。$\square$

**定理 1.2（零模判据）。** $\operatorname{Mod}_{p,\mu}(\Gamma)=0$ 当且仅当存在非负 Borel 函数 $R$，满足 $\int_X R^p\,d\mu<\infty$，且对每条 $\gamma\in\Gamma$ 都有 $\int_\gamma R\,ds=\infty$。

**证明。** 若模为零，取可行密度 $\rho_j$ 使 $\|\rho_j\|_{L^p(\mu)}\le2^{-j}$。令 $R=\sum_j\rho_j$。对部分和用 Minkowski 不等式，再由单调收敛知 $R\in L^p(\mu)$。对每条 $\gamma\in\Gamma$，$\int_\gamma R\,ds=\sum_j\int_\gamma\rho_j\,ds=\infty$。反过来，$R/k$ 对 $\Gamma$ 可行而其代价为 $k^{-p}\int R^p\,d\mu\to0$。$\square$

例如 $N$ 若为 Borel 零测集，在 $N$ 上取值 $\infty$、在其外取 $0$ 的密度，体积代价为零。因此在 $N$ 中花费正弧长的曲线组成零模族。仅在一个时刻经过 $N$ 对这种密度的曲线积分没有贡献。后文说性质对 **$p$-几乎每条曲线** 成立，指所有失败曲线组成零模族。

## 1.3 加权线段的精确值

设 $a<b$，$X=[a,b]$ 取通常距离，$d\mu=w(x)\,dx$，其中 $w$ Borel、逐点正且有限、在该区间可积。令 $\Gamma_{a,b}$ 为连接两端的全部曲线。首先，对任何非负 Borel 密度 $\rho$ 和任意这样的 $\gamma$，有

$$
\int_\gamma\rho\,ds\ge\int_a^b\rho(x)\,dx.
$$

确实，连续的 $\gamma$ 遍历 $[a,b]$ 中所有点。对任意 Borel 集 $E\subseteq[a,b]$，$\gamma(\gamma^{-1}(E))=E$。因 $\gamma$ 是从实区间到实区间的 $1$-Lipschitz 映射，像的 Lebesgue 外测度不超过原集的外测度，这可由开区间覆盖和直径不等式看出。因此 $|E|\le |\gamma^{-1}(E)|$。先对简单密度再取单调极限，得所示积分不等式。直线遍历 $t\mapsto a+t$ 恰好取得等号。

**定理 1.3（加权区间公式）。** 若 $1<p<\infty$，记 $I=\int_a^b w^{-1/(p-1)}\,dx$，则

$$
\operatorname{Mod}_{p,\mu}(\Gamma_{a,b})=I^{1-p},
$$

其中 $I=\infty$ 时右端为零。若 $I<\infty$，$w^{-1/(p-1)}/I$ 达到下确界。

**证明。** 对可行 $\rho$，直线遍历给出 $\int_a^b\rho\,dx\ge1$。若 $I<\infty$，Hölder 不等式给出

$$
1\le\int_a^b (\rho w^{1/p})w^{-1/p}\,dx
\le\left(\int_a^b\rho^p w\,dx\right)^{1/p} I^{(p-1)/p}.
$$

取 $\rho=I^{-1}w^{-1/(p-1)}$ 时其 Lebesgue 积分为一，故由前面的曲线比较可行。能量等于 $I^{1-p}$，所以达到下界。若 $I=\infty$，令 $E_j=\{w^{-1/(p-1)}\le j\}$，$I_j=\int_{E_j} w^{-1/(p-1)}\,dx$。$I_j$ 有限且递增到无穷。对 $I_j>0$ 取密度 $I_j^{-1}\mathbf 1_{E_j}w^{-1/(p-1)}$，仍有 Lebesgue 积分为一，其能量 $I_j^{1-p}\to0$。$\square$

例如 $w\equiv1$ 时模为 $(b-a)^{1-p}$，故前一节的二模值确为 $1/2$。如果 $w(x)=x$（$0<x\le1$，可取 $w(0)=1$）且 $p=2$，则 $I=\int_0^1 x^{-1}\,dx=\infty$。即使所有曲线都要从一端走到另一端，此时该曲线族仍为零模。

## 1.4 度量和测度改变时的比较

设 $F:(X,d,\mu)\to(Y,d',\nu)$ 是双射，且

$$
L^{-1}d(x,x')\le d'(F(x),F(x'))\le Ld(x,x'),\qquad
a\mu\le F^*\nu\le b\mu,
$$

其中 $L\ge1$、$0<a\le b<\infty$，而 $(F^*\nu)(E)=\nu(F(E))$。$F\Gamma$ 表示像曲线经弧长重参数化后组成的族。

**定理 1.4（双 Lipschitz 下的模）。** 对 $1\le p<\infty$，

$$
a L^{-p}\operatorname{Mod}_{p,\mu}(\Gamma)\le\operatorname{Mod}_{p,\nu}(F\Gamma)
\le b L^p\operatorname{Mod}_{p,\mu}(\Gamma).
$$

**证明。** 对按弧长参数化的 $\gamma$，设 $s(t)$ 为 $F\circ\gamma$ 在 $[0,t]$ 上的长度。用分割定义弧长，在任意 $t_1<t_2$ 上比较各段距离再取上确界，可得 $L^{-1}(t_2-t_1)\le s(t_2)-s(t_1)\le L(t_2-t_1)$。因此 $s$ 绝对连续且严格递增，$F\circ\gamma\circ s^{-1}$ 按弧长参数化。若 $\rho$ 对原族可行，令 $\sigma=L\rho\circ F^{-1}$。由单调绝对连续变量替换，

$$
\int_{F\gamma}\sigma\,ds=\int_0^{\ell_\gamma}\sigma(F\gamma(t))s'(t)\,dt
\ge\int_0^{\ell_\gamma}\rho(\gamma(t))\,dt\ge1.
$$

因此 $\sigma$ 对像族可行，且 $\int_Y\sigma^p\,d\nu\le b L^p\int_X\rho^p\,d\mu$。对 $\rho$ 取下确界得上界。将上界应用于 $F^{-1}$，其拉回测度 $(F^{-1})^*\mu\le a^{-1}\nu$，便得下界。$\square$

若只是精确相似缩放，度量变为 $c d$、测度变为 $c^Q\mu$，其中 $c>0$、$Q\in\mathbb R$，则可行密度按 $\sigma=\rho/c$ 一一对应，因弧长精确乘 $c$。由此模精确乘 $c^{Q-p}$。$p=Q$ 时这种相似缩放保持模。

## 习题

<div data-mb-exercise="modulus-01-weighted-power">

**1.1　幂权何时使模消失。** 在 $[0,1]$ 取 $w(x)=x^\alpha$（$x>0$）、$w(0)=1$，其中 $\alpha>-1$。对 $1<p<\infty$ 求连接两端曲线的模，给出零模阈值，再算 $p=3,\alpha=1$ 时的最优密度和模。

</div>

<div data-mb-exercise="modulus-01-countable-null-curves">

**1.2　可数条零面积直线。** 在单位正方形取二维 Lebesgue 测度。证明那些在某条有理横坐标的竖直线上停留正弧长的曲线组成零模族，给出一个共同的无限积分密度。仅穿越这条线一次时，该密度在这一次穿越处贡献多少积分？

</div>

<div data-mb-exercise="modulus-01-subcurves">

**1.3　包含指定子曲线的全部曲线。** 给曲线族 $\Gamma$，令 $\Gamma^*$ 为含有某条 $\Gamma$ 中曲线作为弧长子曲线的全体曲线，允许取整个曲线作为子曲线。证明 $\operatorname{Mod}_{p,\mu}(\Gamma^*)=\operatorname{Mod}_{p,\mu}(\Gamma)$。

</div>

<div data-mb-exercise="modulus-01-scale">

**1.4　长度乘四，测度乘六十四。** 将 $d$ 换成 $4d$，将 $\mu$ 换成 $64\mu$，对原曲线重新按弧长参数化。分别给出 $p=2$ 和 $p=3$ 的模倍率。若原来的二模为 $5$，求新的二模。

</div>

<div data-mb-exercise="modulus-01-comparison">

**1.5　双 Lipschitz 路径的能量界。** 若 $F$ 的双 Lipschitz 常数至多 $2$，且 $2\mu\le F^*\nu\le3\mu$，原曲线族的二模为 $4$，求定理 1.4 给出的像族二模范围。证明该映射及其逆都保持零模族。

</div>
