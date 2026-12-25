# 第一百零九章　从严格抛物方程的差能量回到原几何流的唯一性

上一章让任何给定的普通 Ricci 流在短时内进入同一背景度量定义的 DeTurck 规范。要完成唯一性，只需证明修正系统的同一初值只有一个解，并验证坐标映射自身的选择也无法产生不同的普通 Ricci 流。这里不需要计算完整曲率的一般差分方程：固定规范提供了共享的正定主部，两个解的差能量可以直接控制。

## 109.1 将修正系统写成固定背景连接上的方程

设 $M$ 非空紧闭连通，固定背景 $\bar g$，其 Levi-Civita 联络记为 $\bar\nabla$。由 (88.7)，Ricci–DeTurck 方程在固定背景连接下可写成
$$
 \partial_t h=h^{ab}\bar\nabla_a\bar\nabla_b h
                                      +\mathcal B(x,h,\bar\nabla h).
 \tag{109.1}
$$
其中 $\mathcal B$ 是由固定背景及未知正定度量、逆度量和一阶导数组成的光滑张量函数。为了将 (88.7) 改写成这种关系，只需注意固定背景的二阶协变导数与普通二阶偏导相差背景 Christoffel 系数乘一阶导数、背景系数的一阶导数乘零阶函数及其他零阶项。因此没有在改写中引入新的未知二阶导数。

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
因此第二项可以看成有界系数线性作用于 $u$。对最后两项，沿正定度量的线段 $h_\theta=h_2+\theta u$ 及其一阶导数作单变量积分展开。正定矩阵的集合为凸锥，且这条线段具有与端点公用的正定上下界，所以 $\mathcal B$ 的相关偏导在整个紧的系数范围内有界。由此
$$
 \partial_tu=h_1^{ab}\bar\nabla_a\bar\nabla_bu
                         +L_1(x,t)(\bar\nabla u)+L_0(x,t)(u),
 \tag{109.3}
$$
其中 $L_1,L_0$ 都是系数有界的逐点线性映射。这是一个在已知两个解上得到的线性差方程，不要求事先给任意未知的第三解统一导数估计。

## 109.2 差能量的主项严格耗散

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
所有常数在所选紧共同光滑时间段内可取有限值。因 $E(0)=0$，对 $e^{-C't}E(t)$ 求导得它非增，但本来非负，故始终为零。由 $u$ 光滑且测度正，对每个时刻可推出 $u=0$ 处处。这就严格证明了给定背景的 Ricci–DeTurck 方程在光滑解类的唯一性，而不必从一般拟线性抛物方程的存在定理另外借用系统唯一性结论。

## 109.3 规范中的映射也由同一向量场唯一决定

现在设两个紧闭全局光滑 Ricci 流 $g_1(t),g_2(t)$ 有同一初始度量 $g_0$。固定同一个参考度量 $\bar g$，对二者分别按第108章求调和映射热流 $\phi_1,\phi_2$，初值恒等映射；在一个共同的正短时间段内，二者均为光滑微分同胚。定义推送度量
$$
 \widetilde g_i=(\phi_i^{-1})^*g_i.
$$
由 (108.7)，它们是同一背景下的两个 DeTurck 解，初值同为 $g_0$。第 109.2 节的唯一性给
$$
 \widetilde g_1(t)=\widetilde g_2(t)=\widetilde g(t).
$$
然而这还不能立刻推出原度量相等，因为两组选取的映射可能不同。由 (108.6)，它们还满足
$$
 \partial_t\phi_i=-W(\widetilde g(t))\circ\phi_i,\qquad
 \phi_i(0)=\mathrm{id}.
$$
重要的是右侧现在为同一个已知光滑时间依赖向量场，而不再是两个二阶映射方程。因此由每个参数点上普通微分方程的唯一性，$\phi_1=\phi_2$。于是
$$
 g_1=\phi_1^*\widetilde g=\phi_2^*\widetilde g=g_2
$$
在这一短时间段成立。

要延至两个普通流的全部公共光滑时间，固定任意一个共同区间 $[0,T_0]$。令 $T'$ 为二者在此前所有时刻相等的时间集的上确界。如果 $T'<T_0$，则由连续性在 $T'$ 仍相等。把 $T'$ 作为新的初始时刻重新应用上述规范构造与短时唯一性，再次得到二者在稍晚的公共时间段相等，与上确界定义矛盾。因此
$$
 \boxed{g_1(t)=g_2(t)\text{ 对一切共同已有光滑时刻成立}.}
 \tag{109.5}
$$
这是紧闭流形上相同初值的 Ricci 流唯一性证明。初值的短时存在在第105章作为标准严格抛物存在输入与拉回共同得到；本章则补齐了反向规范构造和唯一性。

## 109.4 几何后果：初始的对称性不会由唯一演化打破

若 $\psi$ 是初始度量的等距微分同胚，$\psi^*g_0=g_0$，并且 $g(t)$ 是从 $g_0$ 出发的普通 Ricci 流，由 Ricci 张量在时间不变微分同胚下的自然性，$\psi^*g(t)$ 也是从 $g_0$ 出发的 Ricci 流。故 (109.5) 给 $\psi^*g(t)=g(t)$ 在流光滑的全部时刻成立。这是初始等距群在演化中的保持，而非断言每个时刻的等距群恰好只有初始群中的元素。

类似地，若 $g_0$ 为 Einstein 度量，第86章已给出显式缩放解 $g(t)=(1-2\lambda t)g_0$（只在倍率为正的范围内）；现在可以说从该初值出发的任何光滑 Ricci 流都必须在共同存在区间内与此缩放解相同，而不是仅仅存在这样一条特殊解。若 $g_0$ Ricci 平坦，则唯一的光滑解为静止度量。

最后，对固定体积的归一化 Ricci 流也能由时间换元得到唯一性。设 $h(s)$ 为归一化流，$\partial_s h=-2\operatorname{Ric}_h+\frac2n r_h h$，取
$$
 c(s)=\exp\left(-\frac2n\int_0^s r_h(\sigma)d\sigma\right)>0,
 \qquad t(s)=\int_0^s c(\sigma)d\sigma,\qquad
 g(t(s))=c(s)h(s).
$$
直接对新时间求导得 $\partial_t g=-2\operatorname{Ric}_g$（$c'/c=-2r_h/n$ 恰消掉归一化项）。由于 $h$ 体积恒为 $V_0$，$\operatorname{Vol}_{g(t)}=c(s)^{n/2}V_0$，故反向时间变换由普通流的体积唯一决定：
$$
 \frac{ds}{dt}=\frac1c=\left(\frac{V_0}{\operatorname{Vol}_{g(t)}}\right)^{2/n}.
$$
相同初始度量的两个归一化流先转成同一普通 Ricci 流，再用唯一的时间重标与尺度因子转回来，于是在公共光滑区间也相同。即便两个归一化区间转换后普通时间长度不同，也可先在共同短区间比较，然后将相等关系按上述短时重启方法延长到任意公共归一化时间。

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
