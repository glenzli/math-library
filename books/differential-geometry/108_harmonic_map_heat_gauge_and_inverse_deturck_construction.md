# 第一百零八章　怎样将任意 Ricci 流主动放进同一套严格抛物规范

第八十八章已经证明：给定 Ricci–DeTurck 流，可以通过微分同胚拉回得到普通 Ricci 流。这条单向关系用于构造短时存在，但还不能证明两个普通 Ricci 流具有同一初值时必然相等，因为它们未必事先使用相同的动态坐标。本章引入两个空间之间的调和映射热流，利用它从任意给定的普通 Ricci 流主动构造一组规范化坐标，补全此前缺少的方向。

## 108.1 映射的二阶微分需要两套联络

设 $(M,g)$、$(N,\bar g)$ 是光滑黎曼流形，$\phi:M\to N$ 为光滑映射。对 $d\phi$ 定义协变二阶微分
$$
 (\nabla d\phi)(X,Y)
      =\bar\nabla^\phi_X(d\phi(Y))-d\phi(\nabla^g_XY).
$$
这里 $\bar\nabla^\phi$ 是目标联络拉回到 $\phi^*TN$ 的联络：它沿源流形的曲线微分目标切向量。第二项消除源坐标的变化，两项合起来对于 $X,Y$ 呈张量性。对源度量取迹，
$$
 \mathcal T_{g,\bar g}(\phi)=\operatorname{tr}_g(\nabla d\phi)
$$
为称作张力场的沿映射向量，不是定义在固定目标点的普通函数或向量。沿源坐标 $x^i$ 和目标坐标 $y^\alpha$，令 $\phi^\alpha=y^\alpha\circ\phi$，则
$$
 \boxed{\mathcal T^\alpha_{g,\bar g}(\phi)
  =g^{ij}\left(\partial_{ij}\phi^\alpha
         -\Gamma(g)^k_{ij}\partial_k\phi^\alpha
         +\Gamma(\bar g)^\alpha_{\beta\gamma}(\phi)
                          \partial_i\phi^\beta\partial_j\phi^\gamma\right).}
 \tag{108.1}
$$
前两个项是源 Laplace 的坐标表达式，最后一项反映目标本身可能不是平直空间。

若源 $M$ 紧闭，对能量 $\mathcal E(\phi)=\tfrac12\int_M|d\phi|^2\,dV_g$ 取变分，源、目标的度量在变分参数中都保持固定。令 $V$ 为沿 $\phi$ 的变分速度，固定源中的正交标架求导，利用目标联络无挠得
$$
 \delta\mathcal E
 =\int_M\sum_i\langle\bar\nabla^\phi_{e_i} V,d\phi(e_i)\rangle\,dV_g
 =-\int_M\langle V,\mathcal T_{g,\bar g}(\phi)\rangle\,dV_g .
 \tag{108.2}
$$
最后一步是度量相容的分部积分，紧闭性用于消去边界项。因此在固定度量下，$\mathcal T=0$ 是能量驻定方程，而 $\partial_t\phi=\mathcal T$ 是相应的梯度下降方向。但下文主要使用此方程的坐标结构；源度量将随 Ricci 流变化，因此不能将固定能量的耗散公式不加修正搬过来。

## 108.2 相同流形之间的恒等映射读出联络差

取 $N=M$，目标度量 $\bar g$ 固定，源度量 $g$ 与之可以不同。设 $\phi=\mathrm{id}$ 为底层流形的恒等映射，则在相同坐标标签中 $\partial_i\phi^\alpha=\delta^\alpha_i$、$\partial_{ij}\phi^\alpha=0$。因此
$$
 \boxed{
 \mathcal T_{g,\bar g}(\mathrm{id})^\alpha
       =g^{ij}(\Gamma(\bar g)^\alpha_{ij}-\Gamma(g)^\alpha_{ij})
       =-W(g)^\alpha ,
 }
 \tag{108.3}
$$
其中 $W(g)$ 正是第八十八章 (88.4) 定义的 DeTurck 向量场。这说明它不仅是给 Ricci 方程补齐主符号所需的表达式，还可以解释为两套度量之间恒等映射的负张力。

另一个性质来自张力场定义的自然性：若 $F:(M,g)\to(M,\widetilde g)$ 是等距微分同胚，$\psi:(M,\widetilde g)\to(N,\bar g)$ 为映射，则
$$
 \mathcal T_{g,\bar g}(\psi\circ F)
                  =\mathcal T_{\widetilde g,\bar g}(\psi)\circ F .
 \tag{108.4}
$$
证明只需将 $g$ 下的正交标架通过 $dF$ 送至 $\widetilde g$ 下的正交标架，并利用等距映射将源 Levi-Civita 联络正确搬运，两个二阶微分式因链式法则对应；取迹即得。无需 $\psi$ 为等距映射或微分同胚。

## 108.3 让给定 Ricci 流主动寻找坐标

现设 $M$ 非空紧闭连通，$g(t)$ 是从 $g_0$ 开始给定的光滑 Ricci 流；固定背景 $\bar g$（例如可选为 $g_0$）。考虑到固定目标 $(M,\bar g)$ 的映射热流
$$
 \partial_t\phi_t=\mathcal T_{g(t),\bar g}(\phi_t),\qquad
 \phi_0=\mathrm{id}.
 \tag{108.5}
$$
这个方程在任何局部坐标中的最高阶部分为 $g^{ij}(t)\partial_{ij}\phi^\alpha$；两组 Christoffel 系数项只含映射的一阶导数及光滑给定的源数据。由于源度量在一个紧短时范围光滑正定，得到对映射各分量共同的严格抛物主部。

可以把未知映射放进一个固定向量丛的坐标中来应用第105章明确使用的标准拟线性抛物短时存在定理。具体取目标度量 $\bar g$ 的指数映射，在身份映射的邻域令 $\phi_t(x)=\exp_x^{\bar g} Z(x,t)$，其中 $Z$ 是 $TM$ 的小光滑截面，初值 $Z=0$。紧性保证在统一小的纤维邻域内，$D_Z\exp_x^{\bar g}$ 可逆。将该表达式代入 (108.1)，最高阶导数为 $D_Z\exp_x^{\bar g}\,g^{ij}(t)\partial_{ij}Z$，时间导数为同一个纤维微分乘 $\partial_t Z$；左乘其逆，主矩阵仍为 $g^{ij}(t)$，其余项至多包含 $Z$ 的一阶导数和固定光滑数据。所以该抛物初值定理适用，给 (108.5) 的短时光滑解。这里调用的是经典短时存在输入，而不是通过映射能量本身直接得出解的存在。

还要保证 $\phi_t$ 是微分同胚。由于 $\phi_t$ 从恒等映射光滑开始，在紧的 $M$ 上随 $t\downarrow0$ 它一致 $C^1$ 接近恒等映射。可以直接排除不单射的可能：取有限组嵌套坐标球，较小的坐标凸球覆盖全部 $M$，较大的球仍在同一坐标图中。紧性给一个 $\delta>0$，使任意一对距离（用固定背景度量测量）小于 $\delta$ 的点同落在某较小球内。足够短时间内，较小球的像落在相应较大坐标图，且在较小凸球中的 $\phi_t$ 的坐标导数与单位矩阵的算子范数差小于 $1/2$。沿两坐标点的直线段积分导数，得到不同的两个近点的像坐标差至少为原差的一半，所以不相等。另一方面，若两点距离至少 $\delta$，当 $\sup_x d_{\bar g}(\phi_t(x),x)<\delta/3$ 时三角不等式也排除两像相同。

因此 $\phi_t$ 单射，其微分又处处满秩，故局部为微分同胚。像在连通 $M$ 中开且因紧性闭，因而为全体 $M$。这证明在一个统一的短时间段，$\phi_t$ 及其逆映射构成光滑的微分同胚族。

## 108.4 推送普通 Ricci 流，得到严格抛物修正流

定义
$$
 \widetilde g_t=(\phi_t^{-1})^*g(t),\qquad
 Y_t=(\partial_t\phi_t)\circ\phi_t^{-1}.
$$
于是 $\phi_t:(M,g(t))\to(M,\widetilde g_t)$ 是等距微分同胚。将 (108.4) 用于 $\psi=\mathrm{id}:(M,\widetilde g_t)\to(M,\bar g)$，并使用 (108.3) 与 (108.5)，得到
$$
 \partial_t\phi_t=(-W(\widetilde g_t))\circ\phi_t,\qquad
 Y_t=-W(\widetilde g_t).
 \tag{108.6}
$$
又 $g(t)=\phi_t^*\widetilde g_t$，故按时间依赖拉回公式，
$$
 -2\operatorname{Ric}_{g(t)}
   =\partial_t g(t)=
           \phi_t^*(\partial_t\widetilde g_t+\mathcal L_{Y_t}\widetilde g_t).
$$
将张量关系通过可逆的拉回移至目标空间，并代入 (108.6)，得到
$$
 \boxed{\partial_t\widetilde g_t
       =-2\operatorname{Ric}_{\widetilde g_t}
                            +\mathcal L_{W(\widetilde g_t)}\widetilde g_t.}
 \tag{108.7}
$$
它正好是第八十八章的带正 Lie 项的 Ricci–DeTurck 方程，而且 $\widetilde g(0)=g_0$。这里的普通流 $g(t)$ 已给定，我们没有借此方程重新构造普通流；目标是将任何给定普通流，在足够短时间内，主动放进同一固定背景定义的严格抛物规范。下一章将证明修正方程的唯一性，再由 (108.6) 的普通微分方程消除映射的选择。

## 习题

<div data-mb-exercise="ch108-ex01">

**练习 108.1。** 对任意定度量映射 $\phi:(M,g)\to(N,\bar g)$，写出局部的张力场公式，并独立利用拉回连接与目标度量相容性验证 (108.2)。

</div>

<div data-mb-exercise="ch108-ex02">

**练习 108.2。** 若源度量 $g=e^{2u}\bar g$，用第二十四章的共形联络差公式计算恒等映射的张力场。解释为什么在二维共形方向下它为零，而高维中一般不为零。

</div>

<div data-mb-exercise="ch108-ex03">

**练习 108.3。** 若 $\phi:(M,g)\to(N,\bar g)$ 是等距微分同胚，证明其张力场恒零；再说明 (108.4) 的结论为何不需要 $\psi$ 为等距映射。

</div>

<div data-mb-exercise="ch108-ex04">

**练习 108.4。** 在固定标准平坦圆周 $\mathbb R/2\pi\mathbb Z$ 上，源和目标都取标准度量，初始映射 $\phi_0(x)=x+\epsilon\sin x$（$0<\epsilon<1$）。直接求调和映射热流，并验证它在每个非负时刻都是微分同胚。该例说明短时可逆性怎样可以在特殊模型上直接延长。

</div>

<div data-mb-exercise="ch108-ex05">

**练习 108.5。** 给定普通 Ricci 流 $g(t)$，假设 $\phi_t$ 为 (108.5) 的微分同胚解。若定义 $\widetilde g=(\phi_t^{-1})^*g(t)$，不使用坐标公式再次核对 (108.6)、(108.7) 中两个 Lie 项的符号，解释为何推送度量的定义中要出现逆映射。

</div>

[查看本章题解](SOLUTIONS.md#第一百零八章)
