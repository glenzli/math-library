# 第一百零八章　怎样将任意 Ricci 流主动放进同一套严格抛物规范

第八十八章已通过微分同胚的拉回，将 Ricci–DeTurck 流还原为普通 Ricci 流。该单向构造提供短时存在，但尚不能使所有同初值的普通流处于相同规范。本章利用调和映射热流，从给定普通 Ricci 流构造由固定背景度量确定的微分同胚，将其主动变换为 Ricci–DeTurck 流。

## 108.1 映射的二阶微分需要两套联络

设 $(M,g)$、$(N,\bar g)$ 是光滑黎曼流形，$\phi:M\to N$ 为光滑映射。对 $d\phi$ 定义协变二阶微分
$$
 (\nabla d\phi)(X,Y)
      =\bar\nabla^\phi_X(d\phi(Y))-d\phi(\nabla^g_XY).
$$
这里 $\bar\nabla^\phi$ 是目标联络拉回到 $\phi^*TN$ 的联络：它沿源流形的曲线微分目标切向量。第二项消除源坐标的变化，两项合起来对于 $X,Y$ 呈张量性。对源度量取迹，

例如对于任意标量函数 $a$，在第二输入 $aY$ 上，两项都产生 $(Xa)d\phi(Y)$，相减后消失；第一输入的 $aX$ 张量性由两个联络对导数方向的线性性直接得到。故取迹不依赖源坐标的选取。
$$
 \mathcal T_{g,\bar g}(\phi)=\operatorname{tr}_g(\nabla d\phi)
$$
所得向量称为张力场，是拉回切丛的截面，而非固定目标点上的普通向量。沿源坐标 $x^i$ 与目标坐标 $y^\alpha$，令 $\phi^\alpha=y^\alpha\circ\phi$，则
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
最后一步由度量相容性及闭流形上的分部积分得到。固定源、目标度量时，$\mathcal T=0$ 为映射能量驻点条件，$\partial_t\phi=\mathcal T$ 为其负梯度流。以下源度量随 Ricci 流变化，因此固定度量下的能量耗散公式须作相应修正。

若源度量随 Ricci 流演化且映射满足 $\partial_t\phi=\mathcal T$，目标度量仍固定，则实际能量导数为
$$
 \frac d{dt}\mathcal E_{g(t)}(\phi_t)
 =-\int_M|\mathcal T|_{\bar g}^2dV_g
 +\int_M P^{ij}\langle d\phi(\partial_i),d\phi(\partial_j)\rangle_{\bar g}\,dV_g
 -\tfrac12\int_M R|d\phi|^2dV_g.
$$
后两项分别来自逆度量与体积元的时间导数；因此一般不能仅凭张力热流断言该时变能量单调。这里 $P=\operatorname{Ric}_g$，$P^{ij}$ 为抬起两指标的分量。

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
其中 $W(g)$ 即第八十八章 (88.4) 定义的 DeTurck 向量场。因此该主符号修正向量场也可解释为同一底层流形上两套度量之间恒等映射的负张力场。

另一个性质来自张力场定义的自然性：若 $F:(M,g)\to(M,\widetilde g)$ 是等距微分同胚，$\psi:(M,\widetilde g)\to(N,\bar g)$ 为映射，则
$$
 \mathcal T_{g,\bar g}(\psi\circ F)
                  =\mathcal T_{\widetilde g,\bar g}(\psi)\circ F .
 \tag{108.4}
$$
将 $g$ 的正交标架经等距映射微分 $dF$ 送至 $\widetilde g$ 的正交标架，并保持源 Levi-Civita 联络。在链式法则下，二阶协变微分相应对应，取迹即得 (108.4)。其中 $\psi$ 无须为等距映射或微分同胚。

更明确地，等距映射保持源连接：$\nabla^{\widetilde g}_{dF X}dF Y=dF(\nabla^g_XY)$。因此 $(\nabla d(\psi\circ F))(X,Y)=(\nabla d\psi)(dF X,dF Y)$，在右端采用沿相应复合映射的目标拉回联络。对正交基取迹即得自然性，无须目标映射等距。

## 108.3 让给定 Ricci 流主动寻找坐标

现设 $M$ 非空紧闭连通，$g(t)$ 是从 $g_0$ 开始给定的光滑 Ricci 流；固定背景 $\bar g$（例如可选为 $g_0$）。考虑到固定目标 $(M,\bar g)$ 的映射热流
$$
 \partial_t\phi_t=\mathcal T_{g(t),\bar g}(\phi_t),\qquad
 \phi_0=\mathrm{id}.
 \tag{108.5}
$$
这个方程在任何局部坐标中的最高阶部分为 $g^{ij}(t)\partial_{ij}\phi^\alpha$；两组 Christoffel 系数项只含映射的一阶导数及光滑给定的源数据。由于源度量在一个紧短时范围光滑正定，得到对映射各分量共同的严格抛物主部。

可以把未知映射放进一个固定向量丛的坐标中来应用第105章明确使用的标准拟线性抛物短时存在定理。具体取目标度量 $\bar g$ 的指数映射，在身份映射的邻域令 $\phi_t(x)=\exp_x^{\bar g} Z(x,t)$，其中 $Z$ 是 $TM$ 的小光滑截面，初值 $Z=0$。紧性保证在统一小的纤维邻域内，$D_Z\exp_x^{\bar g}$ 可逆。将该表达式代入 (108.1)，最高阶导数为 $D_Z\exp_x^{\bar g}\,g^{ij}(t)\partial_{ij}Z$，时间导数为同一个纤维微分乘 $\partial_t Z$；左乘其逆，主矩阵仍为 $g^{ij}(t)$，其余项至多包含 $Z$ 的一阶导数和固定光滑数据。所以该抛物初值定理适用，给 (108.5) 的短时光滑解。这里调用的是经典短时存在输入，而不是通过映射能量本身直接得出解的存在。

局部表示中的 $Z$ 是同一固定向量丛的截面。各局部丛坐标之间的线性纤维转换平滑依赖底点，因此转换时只有最高二阶项同乘变换矩阵，其余由空间导数作用于固定转换数据产生至多一阶项。可按闭流形上向量丛值拟线性抛物系统的短时存在定理统一处理，不假设 $TM$ 具有一套全局平凡化。解由光滑零初值开始，缩短时间可确保始终位于所选纤维小邻域。

还要保证 $\phi_t$ 是微分同胚。由于 $\phi_t$ 从恒等映射光滑开始，在紧的 $M$ 上随 $t\downarrow0$ 它一致 $C^1$ 接近恒等映射。可以直接排除不单射的可能：取有限组嵌套坐标球，较小的坐标凸球覆盖全部 $M$，较大的球仍在同一坐标图中。紧性给一个 $\delta>0$，使任意一对距离（用固定背景度量测量）小于 $\delta$ 的点同落在某较小球内。足够短时间内，较小球的像落在相应较大坐标图，且在较小凸球中的 $\phi_t$ 的坐标导数与单位矩阵的算子范数差小于 $1/2$。沿两坐标点的直线段积分导数，得到不同的两个近点的像坐标差至少为原差的一半，所以不相等。另一方面，若两点距离至少 $\delta$，当 $\sup_x d_{\bar g}(\phi_t(x),x)<\delta/3$ 时三角不等式也排除两像相同。

近点的共同坐标小球来自有限开覆盖的 Lebesgue 数。较小凸球闭包与较大图域补集有正距离，因一致 $C^0$ 接近恒等映射可保证较小球的像留在同一坐标图中。对坐标向量 $a,b$，积分 $\phi_t(b)-\phi_t(a)-(b-a)=\int_0^1(D\phi_t(a+q(b-a))-I)(b-a)dq$，其范数小于 $|b-a|/2$，严格推出单射性。

由此 $\phi_t$ 单射且微分处处满秩，故为局部微分同胚。其像在连通流形 $M$ 中既开又因紧性而闭，故为全体 $M$。因此在统一的短时间区间内，$\phi_t$ 及其逆构成光滑的微分同胚族。

逆映射的时间光滑性也可由带参数逆函数定理说明：映射 $(x,t)\mapsto(\phi_t(x),t)$ 的微分是块三角形矩阵，空间对角块为 $D\phi_t$，时间对角块为一，故在短时间域内局部可逆且逆映射光滑。各时刻全局单射、满射使这些局部逆拼接为 $(y,t)\mapsto(\phi_t^{-1}(y),t)$。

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
式 (108.7) 为第八十八章的带正 Lie 项 Ricci–DeTurck 方程，且 $\widetilde g(0)=g_0$。此处普通 Ricci 流 $g(t)$ 已给定，构造的目的在于将它置于同一固定背景所确定的严格抛物规范中，而非再次证明普通流的存在。下一章将研究修正方程的唯一性，并利用 (108.6) 的常微分方程恢复原流。

这一构造也检验了规范转换的逆向一致性：若上述给定修正流 $\widetilde g_t$ 及其生成向量场 $-W(\widetilde g_t)$ 已确定，则 $\phi_t$ 满足同一个时间依赖向量场的常微分方程且 $\phi_0=\mathrm{id}$。在短时间内该ODE解唯一；但两支原 Ricci 流若得到不同的修正流，尚不能仅凭这一ODE断言其原流相同。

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
