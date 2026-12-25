# 第三十三章　只差一点点电阻，为什么热零频项会差一个偏振

在两块金属板之间的热涨落问题里，一个很小的阻尼对非零频率的反射通常只改一点。然而，热求和包含一个频率恰为零的项，而它判断的不是阻尼系数本身小不小，而是 $\xi^2\varepsilon(i\xi)$ 在 $\xi\downarrow0$ 时留下多少。这一章把两个低频模型直接放进上一章的界面系数，算出零频压力何时只剩一份、何时近似翻倍，并说明所谓高温领项和金属的穿透长度是两个需要分别检查的尺度。

## 33.1　两个模型只在取零频的顺序上分叉

继续取 $\hbar=c=k_B=1$，中间介质为真空，两外侧为相同非磁金属半空间。记 $\omega_p>0$ 为等离子角频率，$\gamma>0$ 为弛豫率。讨论两个给定的虚频模型
$$
 \varepsilon_{\mathrm D}(i\xi)=1+\frac{\omega_p^2}{\xi(\xi+\gamma)},
 \qquad
 \varepsilon_{\mathrm P}(i\xi)=1+\frac{\omega_p^2}{\xi^2}.
 \tag{33.1}
$$
$\mathrm D$ 为有耗 Drude 型，$\mathrm P$ 为无耗等离子体型。对 $\xi>0$，让 $\gamma\downarrow0$ 就从前者得到后者；对恰为零的热频率，须按各模型分别从正侧取极限。固定 $k>0$，两模型都有 $\varepsilon(i\xi)\to\infty$，但
$$
 \lim_{\xi\downarrow0}\xi^2\varepsilon_{\mathrm D}(i\xi)=0,\qquad
 \lim_{\xi\downarrow0}\xi^2\varepsilon_{\mathrm P}(i\xi)=\omega_p^2 .
$$
真空间隙的衰减数趋于 $k$。Drude 金属的 $\kappa_j$ 也趋于 $k$，而等离子体金属的极限是 $\sqrt{k^2+\omega_p^2}$。将这些量代入 (32.2)，两模型的 TM 零频反射均为 $1$；TE 零频反射分别是
$$
 r^{\mathrm{TE}}_{\mathrm D}(0,k)=0,\qquad
 r^{\mathrm{TE}}_{\mathrm P}(0,k)
  =\frac{k-\sqrt{k^2+\omega_p^2}}{k+\sqrt{k^2+\omega_p^2}} .
 \tag{33.2}
$$
$k=0$ 单点如何定义不影响连续平板的横向积分。不同的零频反射来自两种模型静态磁场在材料中的穿透极限不同，不是把整个有限温度的谱都乘一个常数。关于有耗介电响应的热修正，参见 [Boström 和 Sernelius](https://doi.org/10.1103/PhysRevLett.84.4757)；本章不以理想模型比较裁定具体材料的实验外推。

## 33.2　一个普适的 TM 项，加上一个有穿透长度的 TE 项

两金属相同，所以 (32.4) 的零频往返乘子总是各反射的平方。由 $q_{\mathrm{TM}}=1$ 和半权重，
$$
 P_0^{\mathrm{TM}}
    =-\frac{T}{2\pi}\int_0^\infty \frac{k^2}{e^{2kd}-1}\,dk
    =-\frac{T\,\zeta(3)}{8\pi d^3}.
 \tag{33.3}
$$
最后一步展开 $1/(e^x-1)=\sum_{m\ge1}e^{-mx}$，对 $x^2$ 积分给 $2\zeta(3)$。它就是 Drude 型的全部零频压力；对等离子体型还要加上 TE 项。

**定理 33.1（等离子体型零频的两种穿透极限）。** 令 $\alpha=\omega_p d$。在等离子体模型，
$$
 P_{0,\mathrm P}^{\mathrm{TE}}
   =-\frac{T\omega_p^3}{2\pi}
     \int_0^\infty
       \frac{s^2\,ds}{e^{2\alpha s+4\operatorname{arsinh}s}-1}.
 \tag{33.4}
$$
当 $\alpha\to\infty$，它与 (33.3) 渐近相等；当 $\alpha\downarrow0$，
$$
  P_{0,\mathrm P}^{\mathrm{TE}}\sim -\frac{T\omega_p^3}{24\pi}.
 \tag{33.5}
$$

**证明。** 令 $s=k/\omega_p$、$u=\operatorname{arsinh}s$，则 $\sqrt{1+s^2}\pm s=e^{\pm u}$。因此 $r_{\mathrm P}^{\mathrm{TE}}=-e^{-2u}$，往返乘子为 $e^{-4u}$，将其带入 (32.4) 的半权重零频项得到 (33.4)。

对大 $\alpha$ 改用 $x=2kd$，剩下的无量纲积分为 $\int_0^\infty x^2/[e^{x+4\operatorname{arsinh}(x/(2\alpha))}-1]\,dx$。逐点趋于 $x^2/(e^x-1)$，后者同时支配，故极限为 $2\zeta(3)$，一致得到 (33.3)。

对小 $\alpha$，(33.4) 的积分由 $\alpha=0$ 时的被积式支配：$s\downarrow0$ 时为 $O(s)$，$s\to\infty$ 时为 $O(s^{-2})$。令 $s=\sinh u$ 后，极限值化为
$$
 \int_0^\infty\frac{\sinh^2u\cosh u}{e^{4u}-1}\,du
  =\frac18\sum_{m\ge1}
       \left(\frac1{4m-3}+\frac1{4m+3}-\frac1{4m-1}-\frac1{4m+1}\right)
  =\frac1{12}.
$$
第一步用 $\sinh^2u\cosh u=(\cosh3u-\cosh u)/4$，展开指数级数后逐项积分（原展开的每项非负）；第二步将第一项与第四项配对、第二项与第三项配对，分别望远镜式剩下 $1$ 和 $-1/3$。代回给 (33.5)。$\square$

因此只在 $\omega_p d$ 足够大时，等离子体型的零频项才近似是 Drude 型的两倍。小 $\omega_p d$ 下，TE 零频项被穿透削弱，与保留的 $d^{-3}$ TM 项尺度不同；(33.5) 不是完整短距离 Casimir 压力的渐近式。

## 33.3　高温临界来自时间频率，不来自穿透长度

以 $L=2\pi Td$ 表示热尺度。如果 $L\ge1$，(32.4) 的非零部分仍服从上一章习题的统一尾界：
$$
 |P-P_0|\le C\,T d^{-3}(1+L^2)e^{-2L}.
 \tag{33.6}
$$
只需真空间隙的 $\kappa=\sqrt{k^2+\xi_n^2}$ 和 $|q|\le1$；它不要求金属的静态介电常数有限。故若 $L\gg1$、且 $\alpha\gg1$，总压力也会接近各自的零频领项，出现标量份数近似翻倍。但 $L$ 和 $\alpha$ 是独立的两个无量纲量：在固定 $T,\omega_p$ 下将 $d$ 减小，往往会同时离开高温、大间距的零项主导区。在这种操作中不能用 (33.5) 背书整条测量曲线。

在固定 $T,d,\omega_p>0$ 时，对 Drude 型先执行有限温度求和再令 $\gamma\downarrow0$，所有 $n\ge1$ 的项逐点趋于等离子体型，且可用 (32.4) 与非零最低热频率的指数界交换极限。Drude 的 TE 零项却始终为零，故
$$
 \lim_{\gamma\downarrow0}P_{\mathrm D}
    =P_{\mathrm P}-P_{0,\mathrm P}^{\mathrm{TE}} .
 \tag{33.7}
$$
由于右边被减去的项为负，先保留任意正阻尼再取极限，得到的压力比先取无耗模型更不负。这个不交换是指定模型与固定正温度的数学结论；它没有声称在再取 $T\to0$、换成空间非局域响应或真实材料条件后仍保持同一个公式。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　哪个极限先做，决定哪种 TE 零模。** 根据 (33.1) 求 $\lim_{\gamma\downarrow0}\lim_{\xi\downarrow0}\xi^2\varepsilon_{\mathrm D}$ 与逆序极限，并从 (32.2) 得到两种 TE 结果。TM 为什么在两者中都不变？

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　一份偏振的经典压力。** 从 (33.3) 的积分重算单个 TM 零频压力，并说明在 $L\gg1,\alpha\gg1$ 时，等离子体型与 Drude 型总压力的领先比为何接近二。若只有 $L\gg1$，这项判断还缺什么条件？

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　穿透很深时，如何精确得到 $1/12$。** 对 (33.4) 在 $\alpha=0$ 的积分，写出双曲函数化简及指数级数的逐项积分，独立计算两个望远镜和。说明何时可以在积分内令 $\alpha=0$。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　只有一个零频项破坏了无耗极限。** 给出 $n\ge1$ 的一个可求和且与 $\gamma$ 无关的压力上界，再解释 (33.7) 的符号和其中缺失的是哪个偏振的哪一个频率。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　大间距的穿透校正能否视作稍增板距。** 记 $h(x)=1/(e^x-1)$。用大 $\alpha$ 无量纲积分与支配收敛证明
$$
 P_{0,\mathrm P}^{\mathrm{TE}}
 =-\frac{T\zeta(3)}{8\pi d^3}
   \bigl[1-6/\alpha+o(1/\alpha)\bigr].
$$
和只在该首阶把 $d$ 换成 $d+2/\omega_p$ 的结果比较。证明中要给 $\alpha[h(x+4\operatorname{arsinh}(x/(2\alpha)))-h(x)]$ 一个统一的可积控制（乘上积分权 $x^2$ 后）。

</div>

[查看习题解答](SOLUTIONS.md#第三十三章)
