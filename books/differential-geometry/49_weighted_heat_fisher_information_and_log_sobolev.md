# 第四十九章　固定加权曲率下，热流为什么使 Fisher 信息衰减，并推出对数 Sobolev 不等式

前一章给出加权 Bochner 恒等式与第一特征值下界，第四十六、四十七章则研究随 Ricci 流变化的几何熵。本章固定度量及权重，让概率密度沿加权热流扩散。概率熵的一阶导数是 Fisher 信息的负值，而 Fisher 信息的导数由同一加权曲率控制。这能够推出对数 Sobolev 不等式与热流提升可积性的明确速率。最后在 Gaussian 模型中核对常数。

## 49.1 热密度的归一与熵导数

沿用上一章紧致、连通、无边界的 $(M,g)$ 和归一概率测度 $d\mu$，$L=\Delta-\langle\nabla f,\nabla\cdot\rangle$。设 $\rho_t=P_t\rho_0>0$ 为热方程

$$
 \partial_t\rho_t=L\rho_t,\qquad \int_M\rho_0\,d\mu=1
 \tag{49.1}
$$

的解。使用紧流形光滑椭圆热方程的标准存在唯一性和最大值原理：若 $\rho_0$ 光滑严格正，其正最小值和有限最大值分别给所有时刻的下界与上界。积分 (49.1)，由 $\int Lu\,d\mu=0$ 知质量始终为一。定义相对概率熵和 Fisher 信息

$$
 \mathcal E(t)=\int_M\rho_t\log\rho_t\,d\mu,\qquad
 I(t)=\int_M\rho_t|\nabla\log\rho_t|^2\,d\mu .
 \tag{49.2}
$$

Jensen 不等式给 $\mathcal E\ge0$，等号恰在 $\rho=1$。第一式微分后，应用 (48.2)，得到

$$
 \boxed{\mathcal E'(t)=\int(1+\log\rho)L\rho\,d\mu
       =-\int\frac{|\nabla\rho|^2}{\rho}\,d\mu=-I(t).}
 \tag{49.3}
$$

熵随热流精确下降。这里采用相对于固定 $\mu$ 的相对熵的符号，与有时采用负号的热力学熵记号不同。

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

因 $\nabla\rho=\rho\nabla h$，第一项由 (48.2) 等于 $-\int\rho\Gamma(h,\Gamma(h))\,d\mu$。合并后，$I'=2\int\rho\Gamma(h,Lh)\,d\mu+\int\rho\Gamma(h,\Gamma(h))\,d\mu$。利用 $\Gamma_2(h)=\tfrac12 L\Gamma(h)-\Gamma(h,Lh)$，有

$$
 2\int\rho\Gamma(h,Lh)\,d\mu
    =\int\rho L\Gamma(h)\,d\mu-2\int\rho\Gamma_2(h)\,d\mu .
$$

右侧第一项再由 (48.2) 等于 $-\int\rho\Gamma(h,\Gamma(h))\,d\mu$，正好抵消尚余混合项。于是第一等式成立；第二等式由 (48.5) 立即得到。证毕。

若 $\operatorname{Ric}_f\ge Kg$ 且 $K>0$，则 $I'\le-2KI$，由 Grönwall 估计，

$$
 \boxed{I(t)\le I(0)e^{-2Kt}.}
 \tag{49.6}
$$

这里曲率下界控制信息的相对衰减率，不只是刻画某个熵的极值。

## 49.3 将信息衰减积分，得到对数 Sobolev 不等式

**定理 49.2。** 若 $\operatorname{Ric}_f\ge Kg$，$K>0$，则任何光滑函数 $u$ 满足

$$
 \boxed{\operatorname{Ent}_\mu(u^2):=
    \int u^2\log\frac{u^2}{\int u^2\,d\mu}\,d\mu
         \le\frac2K\int|\nabla u|^2\,d\mu.}
 \tag{49.7}
$$

零函数两侧取零，$u$ 的零点采用 $0\log0=0$。

**证明。** 先对严格正光滑概率密度 $\rho_0$ 应用 (49.1)。上一章谱隙使 $P_t$ 在零均值函数上于 $L^2(\mu)$ 指数衰减，所以 $\rho_t\to1$ 于 $L^2$。最大值原理给 $\rho_t$ 一致处在正紧区间，$s\log s$ 在该区间上 Lipschitz，故 $\mathcal E(t)\to0$。积分 (49.3)，利用 (49.6)，得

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

尽管 Fisher 信息衰减和熵衰减常数同为 $2K$，两者证明逻辑不同：前者直接来自 Bochner，后者使用由它积分而来的函数不等式。

## 49.4 随时间增长的可积指数

取严格正光滑初值 $v_0$（无需概率归一），令 $v_t=P_t v_0$。给定 $p_0>1$，定义 $p(t)=1+(p_0-1)e^{2Kt}$，令 $A(t)=\int v_t^{p(t)}\,d\mu$。对 $\log\|v_t\|_{p(t)}=p(t)^{-1}\log A(t)$ 微分，由热方程和 (48.2) 得

$$
 \frac d{dt}\log\|v_t\|_p=
  \frac{p'}{p^2 A}\operatorname{Ent}_\mu(v_t^p)
       -\frac{p-1}{A}\int v_t^{p-2}|\nabla v_t|^2\,d\mu.
 \tag{49.10}
$$

确实 $A'=p'\int v^p\log v\,d\mu+p\int v^{p-1}Lv\,d\mu$；与因子 $1/p$ 的导数合并便得到第一个熵项。对第二个积分分部积分得梯度平方项。再对 $u=v^{p/2}$ 用 (49.7)，

$$
 \operatorname{Ent}_\mu(v^p)\le
          \frac{p^2}{2K}\int v^{p-2}|\nabla v|^2\,d\mu .
$$

因 $p'=2K(p-1)$，(49.10) 的右侧非正，故

$$
 \boxed{\|P_t v_0\|_{1+(p_0-1)e^{2Kt}}\le\|v_0\|_{p_0}.}
 \tag{49.11}
$$

这称为热流的超收缩性质。对任意光滑初值，由热算子保序且 $|P_tv_0|\le P_t|v_0|$，用 $\sqrt{v_0^2+\varepsilon}$ 逼近正初值即可延拓。这里仍要求 $p_0>1$，不能把公式夸大为任意 $L^1$ 数据瞬间进入 $L^\infty$。

## 49.5 Gaussian 模型核对常数

紧致性是上述热流极限与谱证明的重要条件。另一方面，$\mathbb R^n$ 上取 Euclidean 度量、$f=K|x|^2/2$，$\operatorname{Ric}_f=Kg$，概率测度为
$d\mu=(K/(2\pi))^{n/2}e^{-K|x|^2/2}\,dx$。Ornstein–Uhlenbeck 算子 $L=\Delta-Kx\cdot\nabla$ 的显式热半群为

$$
 P_t v(x)=\int v(e^{-Kt}x+\sqrt{1-e^{-2Kt}}\,y)\,d\mu(y).
 \tag{49.12}
$$

对具有有界导数的光滑有界函数可直接检验热方程。令 $a=e^{-Kt},b=\sqrt{1-a^2}$，对 $t>0$ 微分给
$\partial_tP_tv=a'\int x\cdot\nabla v(ax+by)\,d\mu+b'\int y\cdot\nabla v(ax+by)\,d\mu$。
Gaussian 分部积分使后一积分为 $(b/K)\int\Delta v(ax+by)\,d\mu$。因 $a'=-Ka$、$b'b=Ka^2$，恰得到 $LP_tv$。平衡测度保持，因为两独立协方差为 $K^{-1}I$ 的中心 Gaussian 向量作线性组合 $a x+b y$ 仍有同协方差。对上下正有界、导数有界的光滑概率密度，Gaussian 衰减使此前关于熵和信息的分部积分仍合法，(49.12) 及控制收敛给热极限一；于是 (49.8) 在这个非紧模型的该类密度下亦成立。

取 $q\in\mathbb R^n$，令 $\rho(x)=\exp(q\cdot x-|q|^2/(2K))$。Gaussian 矩母函数给

$$
 \int\rho\,d\mu=1,\quad \int\rho x\,d\mu=q/K,\quad
 \mathcal E(\rho)=|q|^2/(2K),\quad I(\rho)=|q|^2.
$$

该密度虽无全局上下界，所有上述积分有限。直接代入 (49.12) 得同一形式、参数 $e^{-Kt}q$ 的密度。它及其导数由指数线性项乘 Gaussian 衰减，相关分部积分绝对收敛。因而信息衰减与熵不等式都恰取等；也可将指数函数在 Gaussian 权重下作光滑截断逼近等号。所以常数 $1/(2K)$（概率密度形式）及等价的 $2/K$（函数形式）不能对包含此 Gaussian 模型的曲率类统一改善。它不违背上一章紧流形的严格谱隙结论，因该模型非紧致。

## 习题

<div data-mb-exercise="ch49-ex01">

**练习 49.1。** 初始 $I(0)=8$，曲率下界 $K=2$。求在 $t=1$ 的 Fisher 信息上界及从时刻一起所有余下熵降的上界。

</div>

<div data-mb-exercise="ch49-ex02">

**练习 49.2。** 设 $u=1+\varepsilon v>0$，$\int v\,d\mu=0$，将 (49.7) 展开到二阶，推出 Poincaré 常数 $1/K$。

</div>

<div data-mb-exercise="ch49-ex03">

**练习 49.3。** $K=1,p_0=2$ 时根据 (49.11) 求 $L^2$ 到 $L^9$ 的估计所需时间。为何公式不包含 $p_0=1$ 的指数提升？

</div>

<div data-mb-exercise="ch49-ex04">

**练习 49.4。** 对一维方差 $1/K$ 的中心 Gaussian，令 $u(x)=e^{ax/2}$，求其平方积分、熵和梯度平方积分，核对 (49.7) 取等。

</div>

<div data-mb-exercise="ch49-ex05">

**练习 49.5。** 在 Gaussian 模型中取初始密度 $\rho_0=\exp(q\cdot x-|q|^2/(2K))$，用 (49.12) 求 $\rho_t$、其熵及 Fisher 信息，检验 (49.3)、(49.6)。

</div>

[查看本章题解](SOLUTIONS.md#第四十九章)
