# 第一百零九章　Ricci–DeTurck 方程的差能量估计与 Ricci 流唯一性

第108章构造了将任意给定 Ricci 流变换为同一背景度量所确定的 Ricci–DeTurck 流的短时规范。本章先在固定背景下建立修正系统的差能量估计，证明其光滑解的唯一性；再由相应的映射常微分方程的唯一性，恢复原 Ricci 流的唯一性。

## 109.1 固定背景联络下的线性差方程

设 $M$ 非空紧闭连通，固定背景 $\bar g$，其 Levi-Civita 联络记为 $\bar\nabla$。由 (88.7)，Ricci–DeTurck 方程在固定背景连接下可写成
$$
 \partial_t h=h^{ab}\bar\nabla_a\bar\nabla_b h
                                      +\mathcal B(x,h,\bar\nabla h).
 \tag{109.1}
$$
其中 $\mathcal B$ 是由固定背景几何、未知正定度量、逆度量和一阶导数组成的光滑张量函数。将 (88.7) 的普通二阶偏导改写为背景二阶协变导数时，产生的附加项仅涉及背景 Christoffel 系数、其导数及未知度量的零阶和一阶导数，故不改变最高阶主部。

式 (109.1) 的主系数 $h^{ab}$ 作用于二阶导数指标，在对称二阶协变张量的各分量上具有相同的标量主符号：对任一非零协向量 $\xi$，$h^{ab}\xi_a\xi_b>0$。取任一给定光滑正定度量解在紧时空域上的最小和最大特征值，可得到统一椭圆界。

设 $h_1,h_2$ 是同一背景规范下、同一光滑初值的两个光滑正定修正流，定义差张量 $u=h_1-h_2$。相减得
$$
 \partial_tu=h_1^{ab}\bar\nabla_a\bar\nabla_bu
  +(h_1^{ab}-h_2^{ab})\bar\nabla_a\bar\nabla_bh_2
  +\mathcal B(x,h_1,\bar\nabla h_1)-\mathcal B(x,h_2,\bar\nabla h_2).
 \tag{109.2}
$$
固定任意二者共同存在的紧时间段。$h_1,h_2$ 都与背景度量一致双边可比，其导数有界；两个逆度量的差满足精确恒等式
$$
 h_1^{-1}-h_2^{-1}=-h_1^{-1}u h_2^{-1}.
$$
因此第二项是以有界系数线性作用于 $u$ 的零阶项。对最后两项，沿度量线段 $h_\theta=h_2+\theta u$ 及相应的一阶导数应用微积分基本定理。正定矩阵构成凸锥，线段上的矩阵满足与端点相同的双边正定界，因而 $\mathcal B$ 的相关偏导在所涉及的紧集上有界。由此

具体地，有 $\bar\nabla h_\theta=\bar\nabla h_2+\theta\bar\nabla u$，并且
$$
 \mathcal B(x,h_1,\bar\nabla h_1)-\mathcal B(x,h_2,\bar\nabla h_2)
 =\int_0^1\left[D_h\mathcal B(x,h_\theta,\bar\nabla h_\theta)u
 +D_{\bar\nabla h}\mathcal B(x,h_\theta,\bar\nabla h_\theta)\bar\nabla u\right]d\theta.
$$
这两个偏导分别是作用于相应张量纤维的线性映射；固定背景系数以及两支光滑解保证积分系数有界。
$$
 \partial_tu=h_1^{ab}\bar\nabla_a\bar\nabla_bu
                         +L_1(x,t)(\bar\nabla u)+L_0(x,t)(u),
 \tag{109.3}
$$
其中 $L_1,L_0$ 是有界系数的逐点线性映射。所得线性差方程的系数依赖于两支给定光滑解，并不需要对其他未知解预设统一导数界。

## 109.2 差能量不等式与修正系统唯一性

用固定的背景度量测量 $u$，令
$$
 E(t)=\int_M|u|_{\bar g}^2dV_{\bar g},
 \qquad D(t)=\int_M|\bar\nabla u|_{\bar g}^2dV_{\bar g}.
$$
背景与时间无关，故 $E'=2\int\langle u,\partial_tu\rangle_{\bar g}dV_{\bar g}$，不出现随 Ricci 流变化的体积或逆度量项。代入 (109.3)，对主部用 $\bar\nabla$ 分部积分：
$$
 \begin{aligned}
 2\int\langle u,h_1^{ab}\bar\nabla_a\bar\nabla_bu\rangle dV_{\bar g}
  ={}&-2\int h_1^{ab}\langle\bar\nabla_a u,\bar\nabla_bu\rangle dV_{\bar g}\\
     &-2\int(\bar\nabla_a h_1^{ab})
                               \langle u,\bar\nabla_bu\rangle dV_{\bar g}.
 \end{aligned}
$$
由 $h_1$ 与背景一致可比，存在 $\lambda>0$，使第一项至多 $-2\lambda D$。第二项和 $L_1$ 项的总绝对值至多 $C\int|u||\bar\nabla u|dV_{\bar g}$。用 Cauchy–Schwarz 和 Young 不等式，
$$
 C\int|u||\bar\nabla u|dV_{\bar g}
       \le\lambda D+\frac{C^2}{4\lambda}E .
$$
$L_0$ 项绝对值至多常数乘 $E$，故
$$
 \boxed{E'\le-\lambda D+C' E\le C'E .}
 \tag{109.4}
$$
各常数在选定的共同紧时间区间上均有限。因 $E(0)=0$，由微分不等式知 $e^{-C't}E(t)$ 非增；又该函数非负，故恒为零。由 $u$ 的连续性及背景体积测度对非空开集为正，逐时刻得到 $u=0$ 处处成立。因此给定背景的 Ricci–DeTurck 方程在光滑正定度量解类中具有唯一性。

不预设初值相同也有定量估计：将完整的 (109.4) 乘以 $e^{-C't}$ 后从 $0$ 积分到 $t$，得到
$$
 e^{-C't}E(t)+\lambda\int_0^t e^{-C's}D(s)\,ds\le E(0).
$$
故零初值不仅使差张量的能量恒为零，还使其空间梯度的时空耗散积分为零。这里利用了紧致无边界性消除积分分部的边界项。

## 109.3 反向规范映射与普通 Ricci 流唯一性

设同一紧致无边界流形上的两支光滑 Ricci 流 $g_1(t),g_2(t)$ 有同一初始度量 $g_0$。固定同一个参考度量 $\bar g$，分别按照第108章构造调和映射热流 $\phi_1,\phi_2$，初值取恒等映射；缩短公共时间区间后，两映射均为光滑微分同胚。定义推前度量
$$
 \widetilde g_i=(\phi_i^{-1})^*g_i.
$$
由 (108.7)，它们是同一背景下的两个 DeTurck 解，初值同为 $g_0$。第 109.2 节的唯一性给
$$
 \widetilde g_1(t)=\widetilde g_2(t)=\widetilde g(t).
$$
推前度量相同尚不足以直接推出原度量相同，因为所用映射可能不同。由 (108.6)，两映射分别满足
$$
 \partial_t\phi_i=-W(\widetilde g(t))\circ\phi_i,\qquad
 \phi_i(0)=\mathrm{id}.
$$
此时方程右端为同一个已知的光滑时间依赖向量场。因此由逐点常微分方程的唯一性得到 $\phi_1=\phi_2$。于是

在公共区间的每一个时刻，生成场 $Y_t=-W(\widetilde g(t))$ 由同一背景和同一推前度量唯一确定。常微分方程 $\dot y=Y_t(y)$ 的局部唯一性可沿每条积分曲线延续；对同一参数点，两映射的像点初值均为该点，故无须另行假设两组调和映射热流具有相同的非线性抛物系数。
$$
 g_1=\phi_1^*\widetilde g=\phi_2^*\widetilde g=g_2
$$
在这一短时间段成立。

要延至两个普通流的全部公共光滑时间，固定任意一个共同区间 $[0,T_0]$。令 $T'$ 为二者在此前所有时刻相等的时间集的上确界。如果 $T'<T_0$，则由连续性在 $T'$ 仍相等。把 $T'$ 作为新的初始时刻重新应用上述规范构造与短时唯一性，再次得到二者在稍晚的公共时间段相等，与上确界定义矛盾。因此
$$
 \boxed{g_1(t)=g_2(t)\text{ 对一切共同已有光滑时刻成立}.}
 \tag{109.5}
$$
由此得到紧致无边界流形上光滑 Ricci 流初值问题的唯一性。短时存在性在第105章通过严格抛物系统的短时存在定理与拉回构造获得；本章使用反向规范构造，将修正系统的唯一性传递至原几何流。

## 109.4 等距对称性保持与归一化流唯一性

若 $\psi$ 是初始度量的等距微分同胚，$\psi^*g_0=g_0$，并且 $g(t)$ 是从 $g_0$ 出发的普通 Ricci 流，由 Ricci 张量在时间不变微分同胚下的自然性，$\psi^*g(t)$ 也是从 $g_0$ 出发的 Ricci 流。故 (109.5) 给 $\psi^*g(t)=g(t)$ 在流光滑的全部时刻成立。这是初始等距群在演化中的保持，而非断言每个时刻的等距群恰好只有初始群中的元素。

这里的包含关系为 $\operatorname{Isom}(M,g_0)\subseteq\operatorname{Isom}(M,g(t))$，作为同一流形上的微分同胚群的子群关系理解。同样，对于任意固定正时刻 $s$，从该时刻重启正向唯一性可得 $\operatorname{Isom}(M,g(s))\subseteq\operatorname{Isom}(M,g(t))$（$t\ge s$ 为已有光滑时刻）；反向包含并非本证明的结论。

若 $g_0$ 为 Einstein 度量，第86章给出的显式缩放解 $g(t)=(1-2\lambda t)g_0$（倍率为正）由上述唯一性定理即为从 $g_0$ 出发的任意光滑 Ricci 流在公共存在区间内的解。特别地，Ricci 平坦初值的唯一光滑解为静止度量。

最后，对固定体积的归一化 Ricci 流也能由时间换元得到唯一性。设 $h(s)$ 为归一化流，$\partial_s h=-2\operatorname{Ric}_h+\frac2n r_h h$，取
$$
 c(s)=\exp\left(-\frac2n\int_0^s r_h(\sigma)d\sigma\right)>0,
 \qquad t(s)=\int_0^s c(\sigma)d\sigma,\qquad
 g(t(s))=c(s)h(s).
$$
直接对新时间求导得 $\partial_t g=-2\operatorname{Ric}_g$（$c'/c=-2r_h/n$ 恰消掉归一化项）。由于 $h$ 体积恒为 $V_0$，$\operatorname{Vol}_{g(t)}=c(s)^{n/2}V_0$，故反向时间变换由普通流的体积唯一决定：

在固定 $s$ 时，$c(s)$ 在空间上为常数，因此协变 Ricci 张量满足 $\operatorname{Ric}_{c(s)h(s)}=\operatorname{Ric}_{h(s)}$。这里的时间重参数化是严格递增的；同时 $c(0)=1$、$t(0)=0$，所以普通 Ricci 流与归一化流具有相同初始度量。
$$
 \frac{ds}{dt}=\frac1c=\left(\frac{V_0}{\operatorname{Vol}_{g(t)}}\right)^{2/n}.
$$
两支归一化流具有相同初值时，先将其转化为同一普通 Ricci 流，再由体积所确定的时间变换和尺度恢复原归一化流，故在公共光滑区间内相同。若转换后普通流存在区间的长度不同，先在公共短区间上完成比较，再按上文的短时重启论证推广至全部公共归一化时间。

## 习题

<div data-mb-exercise="ch109-ex01">

**练习 109.1。** 验证矩阵恒等式 $h_1^{-1}-h_2^{-1}=-h_1^{-1}(h_1-h_2)h_2^{-1}$。结合二者与背景度量的双边可比性，证明逆度量差的范数有 $\|h_1^{-1}-h_2^{-1}\|\le C\|u\|$ 的逐点界。

</div>

<div data-mb-exercise="ch109-ex02">

**练习 109.2。** 在 (109.3) 的固定背景差方程中，若初值允许不相等，仍由 (109.4) 给出同一紧时间范围内的 $L^2$ 差估计。说明其中常数依赖两支已知光滑解的系数界，而不只是初值的 $L^2$ 差。

</div>

<div data-mb-exercise="ch109-ex03">

**练习 109.3。** 设在一个固定流形上 $\widetilde g$ 已给定，两个映射 $\phi_1,\phi_2$ 都满足 $\partial_t\phi_i=-W(\widetilde g)\circ\phi_i$ 且初值相同。通过每个点的常微分方程说明为何它们相等；此步与修正 Ricci 流严格抛物性有何区别？

</div>

<div data-mb-exercise="ch109-ex04">

**练习 109.4。** 若从同一紧闭初始度量 $g_0$ 有两个时间不变的等距对称性 $\psi_1,\psi_2$，用 (109.5) 说明它们及其任意复合在后续共同光滑时间均仍是等距映射。为何不能由此推出没有新的等距映射出现？

</div>

<div data-mb-exercise="ch109-ex05">

**练习 109.5。** 给定归一化流 $h(s)$，详细计算 $g(t(s))=c(s)h(s)$ 的普通时间微分并消掉归一化项。若初始度量为 Einstein，核对反向变换后的 $g$ 就是第86章的显式缩放解。

</div>

[查看本章题解](SOLUTIONS.md#第一百零九章)
