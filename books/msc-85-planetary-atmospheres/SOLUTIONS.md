# 习题解答

## 第一章　静力气柱与质量坐标

<div data-mb-solution="planetary-column-finite-upper-pressure-proof" data-mb-for="planetary-column-finite-upper-pressure">

**练习 1.1 解。** $H=s^2/g_0=2$，所以 $p(z_t)=12\mathrm e^{-z_t/2}=4$。有限柱的质量为 $(12-4)/2=4$。若从 $z_t$ 继续延伸至无穷远，终端气压趋于零，新增质量等于 $p(z_t)/g_0=2$，故无限柱共有单位面积质量 $6$。

</div>

<div data-mb-solution="planetary-spherical-pressure-floor-proof" data-mb-for="planetary-spherical-pressure-floor">

**练习 1.2 解。** 在 $r=4$ 处，指数为 $-(2\log9)(1/2-1/4)=-(\log9)/2$，所以 $p(4)=18/3=6$。无穷远指数为 $-(2\log9)/2=-\log9$，故 $p_\infty=2$。若要求 $p(4)=3$，该处相对于基准处的因子仍是 $1/3$，所以应取 $p(r_0)=9$。

</div>

<div data-mb-solution="planetary-variable-gravity-column-weight-proof" data-mb-for="planetary-variable-gravity-column-weight">

**练习 1.3 解。** 势差等于 $\int_0^z(1+u)\,du=z+z^2/2$，于是 $p(z)=\rho(z)=\exp(-z-z^2/2)$，且 $\Delta p=1-\mathrm e^{-3/2}$。由静力方程积分，
$$
\Delta p=\int_0^1(1+z)\rho(z)\,dz .
$$
在开区间上 $1<1+z<2$，同时 $\rho>0$，故 $X<\Delta p<2X$。由底部重力换算得到 $\Delta p/1$，它高估柱质量。由顶部重力换算得到 $\Delta p/2$，它低估柱质量。

</div>

<div data-mb-solution="planetary-nonisothermal-vacuum-top-proof" data-mb-for="planetary-nonisothermal-vacuum-top">

**练习 1.4 解。** 方程为 $p'=-g_0 p/[s_0^2(1-z/L)]$。令 $\alpha=g_0L/s_0^2>0$，积分给
$$
p(z)=p_0(1-z/L)^\alpha,\qquad
\rho(z)=(p_0/s_0^2)(1-z/L)^{\alpha-1}.
$$
在 $z\uparrow L$ 时，气压趋零。密度当 $\alpha>1$ 时趋零，当 $\alpha=1$ 时趋于 $p_0/s_0^2$，当 $0<\alpha<1$ 时发散。不过 $\alpha-1>-1$，密度始终可积。积分 $p'=-g_0\rho$ 并取上端极限，得柱质量 $p_0/g_0$。此处 $s^2=s_0^2(1-z/L)$ 随位置改变，而且趋于零，命题 1.1 所用的全柱恒定正温度条件已改变。

</div>

<div data-mb-solution="planetary-log-potential-finite-mass-threshold-proof" data-mb-for="planetary-log-potential-finite-mass-threshold">

**练习 1.5 解。** 令 $p_0=p(r_0)>0$，指数公式给 $p=p_0(r/r_0)^{-\alpha}$，以及 $\rho=(p_0/s^2)(r/r_0)^{-\alpha}$。球形质量积分为
$$
\frac{4\pi p_0r_0^3}{s^2}\int_1^\infty t^{2-\alpha}\,dt .
$$
此积分当且仅当 $2-\alpha<-1$ 收敛，即 $\alpha>3$。收敛时值为 $4\pi p_0r_0^3/[s^2(\alpha-3)]$。$\alpha=2$ 时气压仍按 $r^{-2}$ 降至零，质量的径向积分却含有常正的被积函数，因而发散。

</div>

## 第二章　多组分的扩散平衡

<div data-mb-solution="planetary-diffusive-abundance-crossing-proof" data-mb-for="planetary-diffusive-abundance-crossing">

**练习 2.1 解。** 各尺度高度为 $H_1=2$、$H_2=2/3$，且 $n_1=\mathrm e^{-z/2}$、$n_2=4\mathrm e^{-3z/2}$。令比值 $n_2/n_1=4\mathrm e^{-z}$ 为一，得 $z=\log4$。在那里两种数密度都是 $1/2$，故 $p=2(1/2+1/2)=2$，$\rho=1(1/2)+3(1/2)=2$。

</div>

<div data-mb-solution="planetary-diffusive-mean-mass-curvature-proof" data-mb-for="planetary-diffusive-mean-mass-curvature">

**练习 2.2 解。** $\bar m=(1+2+4)/3=7/3$，而质量平方的平均为 $(1+4+16)/3=7$。于是方差为 $7-49/9=14/9$。代入 $\bar m'=-(g_0/\vartheta)\operatorname{Var}(m)$、$H_{\mathrm{loc}}=\vartheta/(g_0\bar m)$ 和 $(\log p)''=(g_0/\vartheta)^2\operatorname{Var}(m)$，依次得到 $-14/9$、$3/7$、$14/9$。

</div>

<div data-mb-solution="planetary-diffusive-total-pressure-inverse-proof" data-mb-for="planetary-diffusive-total-pressure-inverse">

**练习 2.3 解。** 设所求基准数密度为 $a,b$，则 $p=a\mathrm e^{-z}+b\mathrm e^{-2z}$。两个数据给 $a+b=5$、$a/2+b/4=3/2$。第二式乘以四再减第一式，得 $a=1$，从而 $b=4$。这两式线性独立，故解唯一。在 $z=2\log2$ 时 $p=1/4+4/16=1/2$。

</div>

<div data-mb-solution="planetary-diffusive-column-composition-proof" data-mb-for="planetary-diffusive-column-composition">

**练习 2.4 解。** 各组分的数密度分别为 $\mathrm e^{-z}$ 和 $\mathrm e^{-2z}$，从 $0$ 到无穷远积分，得单位面积粒子数分别为 $1$ 与 $1/2$。轻组分的整柱数分数是 $1/(1+1/2)=2/3$。从积分分别乘以粒子质量，得整柱单位面积质量 $1+2(1/2)=2$。底部总压为 $\vartheta(n_1(0)+n_2(0))=2$，恰为 $g_0$ 乘以该柱质量。

</div>

<div data-mb-solution="planetary-diffusive-finite-potential-ratio-proof" data-mb-for="planetary-diffusive-finite-potential-ratio">

**练习 2.5 解。** 势差为 $1-1/r$，所以 $n_2/n_1=\exp[-2(1-1/r)]\to\mathrm e^{-2}$。两组分相对底部的衰减因子分别趋向 $\mathrm e^{-1}$、$\mathrm e^{-3}$。基准数密度相同且 $\vartheta$ 共同，故总压之比趋向 $(\mathrm e^{-1}+\mathrm e^{-3})/2$。若 $\Phi(z)=z$，从 $z=0$ 出发的势差无界，数密度比变为 $\mathrm e^{-2z}\to0$。

</div>

## 第三章　外逸边界上的 Jeans 通量

<div data-mb-solution="planetary-jeans-radial-tangential-integral-proof" data-mb-for="planetary-jeans-radial-tangential-integral">

**练习 3.1 解。** 圆柱坐标中 $d^3\mathbf v=v_\perp\,dv_\perp\,dv_r\,d\phi$，而 $v_r^2+v_\perp^2\ge v_e^2$ 成为 $x+y\ge\lambda$，其中 $x>0$、$y\ge0$。由 $v_r\,dv_r=s_b^2dx$、$v_\perp\,dv_\perp=s_b^2dy$ 和方位角积分，通量为
$$
\frac{n_b s_b}{\sqrt{2\pi}}
\left(\int_0^\lambda\!\int_{\lambda-x}^\infty
      \mathrm e^{-x-y}\,dy\,dx
+\int_\lambda^\infty\!\int_0^\infty
      \mathrm e^{-x-y}\,dy\,dx\right).
$$
第一份区域的内积分是对所有 $x$ 都相同的 $\mathrm e^{-\lambda}$，故它给 $\lambda\mathrm e^{-\lambda}$。第二份区域给 $\mathrm e^{-\lambda}$。和起来与命题 3.2 相同。

</div>

<div data-mb-solution="planetary-jeans-radial-speed-cutoff-proof" data-mb-for="planetary-jeans-radial-speed-cutoff">

**练习 3.2 解。** 切向两个高斯分量沿整个切平面积分为一，剩下的径向积分是
$$
\frac{n_b}{\sqrt{2\pi}s_b}\int_{v_e}^\infty
   v_r\mathrm e^{-v_r^2/(2s_b^2)}\,dv_r
=\frac{n_b s_b}{\sqrt{2\pi}}\mathrm e^{-\lambda}.
$$
它仅为正确值的 $1/(1+\lambda)$，当 $\lambda=2$ 时是三分之一。例如 $v_r=v_e/2$ 且 $v_\perp=v_e$，轨道向外并且总速率为 $\sqrt{5}\,v_e/2>v_e$，但径向门槛会排除它。

</div>

<div data-mb-solution="planetary-jeans-two-particle-masses-proof" data-mb-for="planetary-jeans-two-particle-masses">

**练习 3.3 解。** 因 $s_b^2=\vartheta_b/m$，加倍质量会使 $s_b$ 除以 $\sqrt2$，也使 $\lambda=\mu/(r_b s_b^2)$ 加倍。对应通量之比为
$$
\frac{J_2}{J_1}
=\frac1{\sqrt2}\frac{1+2\lambda_1}{1+\lambda_1}\mathrm e^{-\lambda_1}.
$$
在 $\lambda_1=1$ 时，这个比值为 $3/(2\sqrt2\,\mathrm e)$。

</div>

<div data-mb-solution="planetary-jeans-anisotropic-outward-flux-proof" data-mb-for="planetary-jeans-anisotropic-outward-flux">

**练习 3.4 解。** 对固定速率，球面平均角度因子为 $\frac12\int_{-1}^1 3u^2\,du=1$，所以一切只依赖速率的积分保持相同。通量对出射方向的权重却是 $u$，故取比值得
$$
\frac{\int_0^1 u(3u^2)\,du}{\int_0^1 u\,du}
=\frac{3/4}{1/2}=\frac32 .
$$
由于外逸的速率下限没有随方向改变，速率积分在比值中相消。

</div>

<div data-mb-solution="planetary-jeans-spherical-loss-rate-proof" data-mb-for="planetary-jeans-spherical-loss-rate">

**练习 3.5 解。** 每个单位面积的出射通量相同，所以总数率为 $\dot N_{\mathrm{esc}}=4\pi r_b^2 J$。每个粒子的质量是 $m$，总质量率为 $\dot M_{\mathrm{esc}}=m\dot N_{\mathrm{esc}}$。给定数据为 $\lambda=2$、$J=6\mathrm e^{-2}/\sqrt{2\pi}$、面积为 $16\pi$，故
$$
\dot N_{\mathrm{esc}}=\frac{96\pi\mathrm e^{-2}}{\sqrt{2\pi}},
\qquad
\dot M_{\mathrm{esc}}=\frac{288\pi\mathrm e^{-2}}{\sqrt{2\pi}} .
$$
使用 SI 量值时，总数率以每秒粒子个数计，质量率以千克每秒计。

</div>
