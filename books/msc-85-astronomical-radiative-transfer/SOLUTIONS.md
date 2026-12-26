# 习题解答

## 第一章

<div data-mb-solution="variable-opacity-optical-depth-answer" data-mb-for="variable-opacity-optical-depth">

**1.1　高度和光学深度怎样换算。** 直接从高度 $z$ 积到 $L$，得

$$
\tau(z)=\alpha_0\left((L-z)+\frac{L^2-z^2}{2L}\right),\qquad
\tau_b=\frac32\alpha_0 L .
$$

对于向上且 $\mu=1/2$ 的光线，每走一米竖直高度要经过两米路径。总吸收光学深度为 $\tau_b/\mu=3\alpha_0 L$。

</div>

<div data-mb-solution="two-layer-traversal-order-answer" data-mb-for="two-layer-traversal-order">

**1.2　两个发光层可以交换次序吗？** 令 $E_i=e^{-T_i/\mu}$。先通过第二层时，离开该层的强度为 $B E_2+S_2(1-E_2)$。再过第一层，顶部强度成为

$$
I_{2\to1}=BE_2E_1+S_2(1-E_2)E_1+S_1(1-E_1).
$$

交换次序，得到 $I_{1\to2}=BE_1E_2+S_1(1-E_1)E_2+S_2(1-E_2)$。因此

$$
I_{2\to1}-I_{1\to2}=(S_1-S_2)(1-E_1)(1-E_2).
$$

两层厚度都为正，故在本题中仅当源函数相同，两个次序才给出相同的强度。

</div>

<div data-mb-solution="linear-source-in-finite-slab-answer" data-mb-for="linear-source-in-finite-slab">

**1.3　源函数沿深度线性变化。** 仿射函数 $a+b\tau+\mu b$ 满足 $\mu I'=I-S$。两解之差满足齐次方程，所以应用底部入射条件后得

$$
I(\tau,\mu)=a+b\tau+\mu b+
\big(B-a-b\tau_b-\mu b\big)e^{-(\tau_b-\tau)/\mu}.
$$

在顶部，$I(0,\mu)=a+\mu b+(B-a-b\tau_b-\mu b)e^{-\tau_b/\mu}$。由于 $\mu>0$ 且区间长度为正，指数项只有在其系数为零时才不会产生非零二阶导数。因此全层仿射的条件为 $B=a+b\tau_b+\mu b$。

</div>

<div data-mb-solution="outflow-boundary-overprescription-answer" data-mb-for="outflow-boundary-overprescription">

**1.4　什么时候两个端面的强度可以相同？** 由 (1.3)，令顶部出射等于底部入射的条件为

$$
B=S_0+(B-S_0)e^{-\tau_b/\mu},
\qquad (B-S_0)(1-e^{-\tau_b/\mu})=0.
$$

因 $\tau_b/\mu>0$，第二个括号严格为正，故必须 $B=S_0$。若这一条件成立，$I(\tau,\mu)\equiv S_0$ 满足方程和两端给定的强度。

</div>

<div data-mb-solution="thin-layer-no-uniform-grazing-limit-answer" data-mb-for="thin-layer-no-uniform-grazing-limit">

**1.5　薄层近似能用到掠射方向吗？** 令 $a=\tau_b/\mu$。由 $1-e^{-a}=\int_0^a e^{-s}\,\mathrm ds$，有

$$
0\le a-(1-e^{-a})=\int_0^a(1-e^{-s})\,\mathrm ds\le a^2/2.
$$

所以 $I(0,\mu)=B+(S_0-B)\tau_b/\mu+R$，并且在 $\mu\ge\mu_0$ 上，

$$
|R|\le\frac{|S_0-B|}{2}\left(\frac{\tau_b}{\mu_0}\right)^2.
$$

当 $0<\tau_b\le1$ 且取 $\mu=\tau_b$ 时，近似结果是 $S_0$，精确值为 $S_0+(B-S_0)e^{-1}$。两者相差的绝对值为 $|B-S_0|e^{-1}$，所以这个近似在所有正方向上没有一致趋零的误差。

</div>

## 第二章

<div data-mb-solution="strict-angular-moment-cauchy-schwarz-answer" data-mb-for="strict-angular-moment-cauchy-schwarz">

**2.1　什么时候 $H^2<JK$？** 用测度 $\mathrm dm=\tfrac12 I(\mu)\,\mathrm d\mu$。如果 $H^2=JK$，且 $J=\int1\,\mathrm dm>0$，Cauchy–Schwarz 的等号条件要求 $\mu$ 在 $\mathrm dm$ 意义下几乎处处等于某个常数。于是这个测度的质量只能在一个点上。然而 $\mathrm dm$ 有关于 Lebesgue 测度的密度，单点质量为零。这与 $J>0$ 矛盾。若 $J=0$，则 $I=0$ 几乎处处，三个矩都为零，等号成立。

</div>

<div data-mb-solution="legendre-perturbation-angular-moments-answer" data-mb-for="legendre-perturbation-angular-moments">

**2.2　一个手算的角分布扰动。** 由于 $-1/2\le(3\mu^2-1)/2\le1$，有 $I\ge1-|\varepsilon|\ge1/2$。对两个偶次幂用 $\tfrac12\int_{-1}^1\mu^2\,\mathrm d\mu=1/3$、$\tfrac12\int_{-1}^1\mu^4\,\mathrm d\mu=1/5$，得

$$
J=1,\qquad H=0,\qquad
K=\frac13+\frac{\varepsilon}{2}\left(\frac35-\frac13\right)
=\frac13+\frac{2\varepsilon}{15}.
$$

其中 $H=0$ 因为 $I$ 是偶函数。

</div>

<div data-mb-solution="inverse-two-stream-positivity-answer" data-mb-for="inverse-two-stream-positivity">

**2.3　由两个矩恢复两流。** $H_2/\mu_\ast=3/2$，故 $I_+=7/2$、$I_-=1/2$，且 $K_2=\mu_\ast^2J_2=2/3$。若 $H_2=2$，则恢复的 $I_-=2-2\sqrt3<0$。两个矩的反解唯一，所以不存在具有这两个矩的非负两流强度。

</div>

<div data-mb-solution="two-stream-fourth-moment-quadrature-answer" data-mb-for="two-stream-fourth-moment-quadrature">

**2.4　四次角矩的偏差。** 连续平均为

$$
\frac12\int_{-1}^1\mu^4\,\mathrm d\mu=\frac15 .
$$

两点等权平均为 $\tfrac12((1/\sqrt3)^4+(-1/\sqrt3)^4)=1/9$。因此后者减前者是 $-4/45$。两点求积与连续平均在二次幂相同，并不保证四次幂也相同。

</div>

<div data-mb-solution="two-stream-linear-source-balance-answer" data-mb-for="two-stream-linear-source-balance">

**2.5　为线性源选择入射数据。** 令 $I_\pm=2+\tau\pm1/2$，则两者导数都为 $1$。代入 (2.3)，两个差值 $I_\pm-S$ 分别为 $\pm1/2$，正好等于左边。边值也分别满足，所以按第一章的方向唯一性，这就是所求解。于是

$$
J_2=2+\tau,\qquad H_2=\frac14 .
$$

因为 $J_2=S$，层内没有净辐射加热，且 $H_2$ 的确为常数。

</div>

## 第三章

<div data-mb-solution="finite-grey-slab-inward-flux-answer" data-mb-for="finite-grey-slab-inward-flux">

**3.1　顶部照得更强。** 本题 $\Delta=-3$、$D=3$。代入 (3.3)，得到

$$
H_2=-\frac14,\qquad
J_2=\frac92-\tau,\qquad
I_+=4-\tau,\qquad I_-=5-\tau.
$$

在 $0\le\tau\le2$ 两个强度均非负。净向上通量为 $F=4\pi H_2=-\pi$，即净通量朝下。可用边界值 $I_-(0)=5$、$I_+(2)=2$ 再核对方向约定。

</div>

<div data-mb-solution="finite-grey-slab-thickness-limits-answer" data-mb-for="finite-grey-slab-thickness-limits">

**3.2　改变板层厚度。** 写 $\Delta=b_{\mathrm b}-b_{\mathrm t}\ne0$。由 (3.3)，

$$
\lim_{\tau_b\downarrow0}H_2
=\frac{\mu_\ast\Delta}{2},\qquad
\lim_{\tau_b\to\infty}\tau_bH_2=\mu_\ast^2\Delta .
$$

在厚层时，$H_2=(\mu_\ast^2\Delta/\tau_b)(1+2\mu_\ast/\tau_b)^{-1}$，所以主项是 $\mu_\ast^2\Delta/\tau_b$，方向由 $\Delta$ 的符号决定。

</div>

<div data-mb-solution="grey-surface-constant-temperature-depth-answer" data-mb-for="grey-surface-constant-temperature-depth">

**3.3　在什么深度达到有效温度？** 将两流模型的 (3.4) 取 $\tau=0$，得到 $\Theta(0)/\Theta_{\mathrm{eff}}=(\sqrt3/4)^{1/4}$。令两者相等，则 $\tfrac34(\tau+1/\sqrt3)=1$，所以 $\tau=4/3-1/\sqrt3$。

另一近似给 $\Theta^4/\Theta_{\mathrm{eff}}^4=\tfrac34(\tau+2/3)$，顶部比值为 $(1/2)^{1/4}$，达到有效温度的深度为 $2/3$。在有限板层中，只有当所求深度落在 $[0,\tau_b]$ 内时，板层里才有达到该温度的位置。

</div>

<div data-mb-solution="half-space-angular-boundary-ratios-answer" data-mb-for="half-space-angular-boundary-ratios">

**3.4　一个向外半球的不同角分布。** 对 $r=0,1,2$，有

$$
\frac12\int_0^1 C\mu^{p+r}\,\mathrm d\mu=\frac{C}{2(p+r+1)} .
$$

因此 $J/H=(p+2)/(p+1)$，$K/J=(p+1)/(p+3)$。令后者等于 $1/3$，有 $3(p+1)=p+3$，故 $p=0$。此时出射半球强度为常数，且 $J/H=2$。

</div>

<div data-mb-solution="constant-source-grey-equilibrium-condition-answer" data-mb-for="constant-source-grey-equilibrium-condition">

**3.5　均匀的温度何时能达到平衡？** 若 $S=J_2$ 恒定，则 $\mu_\ast^2 J_2'=H_2$ 给出 $H_2=0$。用 $I_\pm=J_2\pm H_2/\mu_\ast$ 便知两个方向强度都等于这个常数。两侧入射值因此相同。反过来，若 $b_{\mathrm t}=b_{\mathrm b}=b$，则 (3.3) 给出 $H_2=0$、$S=J_2=I_+=I_-=b$，净通量为零。由 (3.1) 相应温度也是空间常数。

</div>
