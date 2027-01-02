# 第四十九章　固定加权曲率下，热流为什么使 Fisher 信息衰减，并推出对数 Sobolev 不等式

前一章导出加权 Bochner 恒等式与第一特征值下界，第四十六、四十七章研究 Ricci 流沿程的几何熵。本章固定度量及权重，考察概率密度的加权热流。相对熵的时间导数为 Fisher 信息的负值，而 Fisher 信息的时间导数由加权曲率控制。由此导出对数 Sobolev 不等式及热半群的超收缩估计，并在 Gaussian 模型中验证常数的最优性。

## 49.1 热密度的归一与熵导数

沿用上一章紧致、连通、无边界的 $(M,g)$ 和归一概率测度 $d\mu=e^{-f}dV_g/\int_M e^{-f}dV_g$，$L=\Delta-\langle\nabla f,\nabla\cdot\rangle$。设 $\rho_t=P_t\rho_0>0$ 为热方程

$$
 \partial_t\rho_t=L\rho_t,\qquad \int_M\rho_0\,d\mu=1
 \tag{49.1}
$$

采用紧流形上光滑椭圆热方程的标准存在唯一性定理及最大值原理：若 $\rho_0$ 光滑严格正，则其最小值和最大值分别为解在任意时刻的下界与上界。对 (49.1) 积分，由 $\int Lu\,d\mu=0$ 可知总质量恒为一。定义相对概率熵和 Fisher 信息

在有限时间区间上，光滑初值和严格正的统一下界保证 $\rho_t$、$\log\rho_t$ 及后续积分中的时间与空间导数均可直接使用链式法则、微分积分交换及分部积分。

$$
 \mathcal E(t)=\int_M\rho_t\log\rho_t\,d\mu,\qquad
 I(t)=\int_M\rho_t|\nabla\log\rho_t|^2\,d\mu .
 \tag{49.2}
$$

由 Jensen 不等式，$\mathcal E\ge0$，且等号成立当且仅当 $\rho=1$。对第一式微分并应用 (48.2)，得到

$$
 \boxed{\mathcal E'(t)=\int(1+\log\rho)L\rho\,d\mu
       =-\int\frac{|\nabla\rho|^2}{\rho}\,d\mu=-I(t).}
 \tag{49.3}
$$

式 (49.3) 表明相对熵沿热流单调非增。本章采用相对于固定 $\mu$ 的相对熵约定，与有时采用负号的热力学熵约定不同。

## 49.2 Fisher 信息的 Bochner 下降恒等式

令 $h=\log\rho$，由链式法则 $L(e^h)=e^h(Lh+\Gamma(h))$ 得

$$
 \partial_t h=Lh+\Gamma(h).
 \tag{49.4}
$$

**定理 49.1。** 对上述热流，

$$
 \boxed{ I'=-2\int_M\rho\,\Gamma_2(h)\,d\mu
   =-2\int_M\rho\bigl(|\nabla^2h|^2+
                    \operatorname{Ric}_f(\nabla h,\nabla h)\bigr)\,d\mu.}
 \tag{49.5}
$$

**证明。** 对 $I=\int\rho\Gamma(h)$ 微分，得

$$
 I'=\int L\rho\,\Gamma(h)\,d\mu
      +2\int\rho\,\Gamma(h,Lh+\Gamma(h))\,d\mu .
$$

由 $\nabla\rho=\rho\nabla h$ 及 (48.2)，第一项等于 $-\int\rho\Gamma(h,\Gamma(h))\,d\mu$。合并各项得 $I'=2\int\rho\Gamma(h,Lh)\,d\mu+\int\rho\Gamma(h,\Gamma(h))\,d\mu$。利用 $\Gamma_2(h)=\tfrac12 L\Gamma(h)-\Gamma(h,Lh)$，有

$$
 2\int\rho\Gamma(h,Lh)\,d\mu
    =\int\rho L\Gamma(h)\,d\mu-2\int\rho\Gamma_2(h)\,d\mu .
$$

右侧第一项由 (48.2) 等于 $-\int\rho\Gamma(h,\Gamma(h))\,d\mu$，与剩余混合项相消，得到第一等式；第二等式来自 (48.5)。证毕。

若 $\operatorname{Ric}_f\ge Kg$ 且 $K>0$，则 $I'\le-2KI$，由 Grönwall 估计，

$$
 \boxed{I(t)\le I(0)e^{-2Kt}.}
 \tag{49.6}
$$

正的曲率下界因而给出 Fisher 信息的指数衰减率。

## 49.3 将信息衰减积分，得到对数 Sobolev 不等式

**定理 49.2。** 若 $\operatorname{Ric}_f\ge Kg$，$K>0$，则任何实值光滑函数 $u$ 满足

$$
 \boxed{\operatorname{Ent}_\mu(u^2):=
    \int u^2\log\frac{u^2}{\int u^2\,d\mu}\,d\mu
         \le\frac2K\int|\nabla u|^2\,d\mu.}
 \tag{49.7}
$$

零函数两侧取零，$u$ 的零点采用 $0\log0=0$。

**证明。** 对严格正的光滑概率密度 $\rho_0$ 应用 (49.1)。根据上一章的谱隙，$P_t$ 在零均值函数上于 $L^2(\mu)$ 指数衰减，故 $\rho_t\to1$ 于 $L^2$。最大值原理保证 $\rho_t$ 的值域包含于同一正紧区间，$s\log s$ 在该区间上为 Lipschitz 函数，故 $\mathcal E(t)\to0$。积分 (49.3)，利用 (49.6)，得到

具体而言，$P_t(\rho_0-1)=\rho_t-1$，且 $\|\rho_t-1\|_{L^2(\mu)}\le e^{-Kt}\|\rho_0-1\|_{L^2(\mu)}$，因为第四十八章的谱隙至少为 $K$。由概率归一与 Cauchy–Schwarz 不等式，$L^2$ 收敛推出 $L^1$ 收敛，因而 Lipschitz 性足以给出熵的收敛。

$$
 \mathcal E(0)=\int_0^\infty I(t)\,dt\le\frac{I(0)}{2K}.
 \tag{49.8}
$$

若 $u$ 严格正，取 $\rho_0=u^2/\int u^2\,d\mu$，求 $I(0)=4\int|\nabla u|^2\,d\mu/\int u^2\,d\mu$，即得 (49.7)。对一般非零光滑 $u$，取 $u_\varepsilon=(u^2+\varepsilon)^{1/2}$，有 $|\nabla u_\varepsilon|^2=u^2|\nabla u|^2/(u^2+\varepsilon)\le|\nabla u|^2$。应用已证不等式，令 $\varepsilon\downarrow0$，因紧致性与 $s\log s$ 在零处连续，左侧趋 (49.7) 的熵，右侧始终不超过目标右端。证毕。

再将 (49.8) 应用于任意时刻的概率密度得 $I(t)\ge2K\mathcal E(t)$，结合 (49.3) 得

$$
 \mathcal E(t)\le\mathcal E(0)e^{-2Kt}.
 \tag{49.9}
$$

Fisher 信息与相对熵的指数衰减率均为 $2K$。信息衰减来自 Bochner 公式，熵衰减则进一步使用对数 Sobolev 不等式。

## 49.4 随时间增长的可积指数

取严格正光滑初值 $v_0$（无需概率归一），令 $v_t=P_t v_0$。仍假定 $\operatorname{Ric}_f\ge Kg$、$K>0$。给定 $p_0>1$，定义 $p(t)=1+(p_0-1)e^{2Kt}$，令 $A(t)=\int v_t^{p(t)}\,d\mu$。对 $\log\|v_t\|_{p(t)}=p(t)^{-1}\log A(t)$ 微分，由热方程和 (48.2) 得

$$
 \frac d{dt}\log\|v_t\|_p=
  \frac{p'}{p^2 A}\operatorname{Ent}_\mu(v_t^p)
       -\frac{p-1}{A}\int v_t^{p-2}|\nabla v_t|^2\,d\mu.
 \tag{49.10}
$$

由 $A'=p'\int v^p\log v\,d\mu+p\int v^{p-1}Lv\,d\mu$ 及因子 $1/p$ 的导数得到第一项；对第二个积分作分部积分即得梯度平方项。再对 $u=v^{p/2}$ 应用 (49.7)，

$$
 \operatorname{Ent}_\mu(v^p)\le
          \frac{p^2}{2K}\int v^{p-2}|\nabla v|^2\,d\mu .
$$

因 $p'=2K(p-1)$，(49.10) 的右侧非正，故

$$
 \boxed{\|P_t v_0\|_{1+(p_0-1)e^{2Kt}}\le\|v_0\|_{p_0}.}
 \tag{49.11}
$$

该性质称为热半群的超收缩性。对任意光滑初值，利用热算子的保序性及 $|P_tv_0|\le P_t|v_0|$，再以 $\sqrt{v_0^2+\varepsilon}$ 逼近正初值，即可推广该估计。公式的适用条件仍为 $p_0>1$，不包含任意 $L^1$ 数据瞬时进入 $L^\infty$ 的结论。

具体地，在紧流形上 $\sqrt{v_0^2+\varepsilon}$ 一致趋于 $|v_0|$，最大值原理给出热半群的上确界范数压缩性；因此可在固定 $t$ 的相应有限指数范数下取极限。

## 49.5 Gaussian 模型核对常数

紧致性是上述热流极限与谱证明的重要条件。另一方面，$\mathbb R^n$ 上取 Euclidean 度量、$f=K|x|^2/2$，$\operatorname{Ric}_f=Kg$，概率测度为
$d\mu=(K/(2\pi))^{n/2}e^{-K|x|^2/2}\,dx$。Ornstein–Uhlenbeck 算子 $L=\Delta-Kx\cdot\nabla$ 的显式热半群为

$$
 P_t v(x)=\int v(e^{-Kt}x+\sqrt{1-e^{-2Kt}}\,y)\,d\mu(y).
 \tag{49.12}
$$

对具有有界导数的光滑有界函数可直接检验热方程。令 $a=e^{-Kt},b=\sqrt{1-a^2}$，对 $t>0$ 微分给
$\partial_tP_tv=a'\int x\cdot\nabla v(ax+by)\,d\mu+b'\int y\cdot\nabla v(ax+by)\,d\mu$。
Gaussian 分部积分使后一积分为 $(b/K)\int\Delta v(ax+by)\,d\mu$。由 $a'=-Ka$、$b'b=Ka^2$，所求导数等于 $LP_tv$。由于两个独立、协方差为 $K^{-1}I$ 的中心 Gaussian 向量的线性组合 $a x+b y$ 仍具有相同协方差，平衡测度保持不变。对于具有正的统一下界、有限统一上界且至三阶导数有界的光滑概率密度，Gaussian 衰减保证熵和信息的分部积分合法；(49.12) 及控制收敛定理给出热流极限一。因此 (49.8) 对该非紧模型的此类密度亦成立。

对这些概率密度，(49.12) 保持正的统一上下界，空间导数可在积分号内求取；在有限时段内出现的时间导数至多带多项式增长因子。Gaussian 权使分部积分的截断边界项消失。对每个固定 $x$，(49.12) 由有界收敛趋于 $\int \rho_0\,d\mu=1$，再在 $x$ 上用有界收敛即得 $\mathcal E(t)\to0$。

取 $q\in\mathbb R^n$，令 $\rho(x)=\exp(q\cdot x-|q|^2/(2K))$。Gaussian 矩母函数给

$$
 \int\rho\,d\mu=1,\quad \int\rho x\,d\mu=q/K,\quad
 \mathcal E(\rho)=|q|^2/(2K),\quad I(\rho)=|q|^2.
$$

该密度虽无全局上下界，所有上述积分有限。直接代入 (49.12) 得同一形式、参数 $e^{-Kt}q$ 的密度。它及其导数由指数线性项乘 Gaussian 衰减，相关分部积分绝对收敛。因而信息衰减与熵不等式都恰取等；也可将指数函数在 Gaussian 权重下作光滑截断逼近等号。所以常数 $1/(2K)$（概率密度形式）及等价的 $2/K$（函数形式）不能对包含此 Gaussian 模型的曲率类统一改善。它不违背上一章紧流形的严格谱隙结论，因该模型非紧致。

## 习题

<div data-mb-exercise="ch49-ex01">

**练习 49.1。** 初始 $I(0)=8$，曲率下界 $K=2$。求时刻 $t=1$ 的 Fisher 信息上界以及该时刻以后相对熵总下降量的上界。

</div>

<div data-mb-exercise="ch49-ex02">

**练习 49.2。** 设 $u=1+\varepsilon v>0$，$\int v\,d\mu=0$，将 (49.7) 展开到二阶，推出 Poincaré 常数 $1/K$。

</div>

<div data-mb-exercise="ch49-ex03">

**练习 49.3。** $K=1,p_0=2$ 时，根据 (49.11) 确定获得 $L^2$ 至 $L^9$ 估计所需的时间，并解释 $p_0=1$ 不在相应指数提升范围内的原因。

</div>

<div data-mb-exercise="ch49-ex04">

**练习 49.4。** 对一维方差为 $1/K$ 的中心 Gaussian，令 $u(x)=e^{ax/2}$，计算其平方积分、熵及梯度平方积分，验证 (49.7) 取等。

</div>

<div data-mb-exercise="ch49-ex05">

**练习 49.5。** 在 Gaussian 模型中取初始密度 $\rho_0=\exp(q\cdot x-|q|^2/(2K))$，用 (49.12) 求 $\rho_t$、其熵及 Fisher 信息，检验 (49.3)、(49.6)。

</div>

[查看本章题解](SOLUTIONS.md#第四十九章)
