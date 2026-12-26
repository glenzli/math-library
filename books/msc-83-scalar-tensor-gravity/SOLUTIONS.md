# 习题解答

## 第一章

<div data-mb-solution="field-dependent-scalar-kinetic-variation-answer" data-mb-for="field-dependent-scalar-kinetic-variation">

**1.1　动能系数也参与变分。** 函数导数为 $F'=2\xi\phi$、$Z'=2\lambda\phi$、$V'=m^2\phi$。代入 (1.2) 并除以 $2$，得到

$$
\xi\phi R+\lambda\phi X+(1+\lambda\phi^2)\Box_g\phi-m^2\phi=0 .
$$

其中 $\lambda\phi X$ 是 $Z'$ 的净贡献。求变分时，直接改变 $Z$ 产生一项，分部积分时导数作用于 $Z$ 又产生另一项，合并才得到这个符号和系数。

</div>

<div data-mb-solution="pure-trace-inverse-metric-variation-answer" data-mb-for="pure-trace-inverse-metric-variation">

**1.2　给逆度量一个纯迹变分。** 四维有 $h=4f$。因为 $\nabla g=0$，$\nabla_\nu h^{\nu\mu}=\nabla^\mu f$，所以

$$
W^\mu=3\nabla^\mu f,\qquad
\delta R=f R+3\Box_g f .
$$

体积的一阶变化为 $-\tfrac12 h\,\mathrm d\mathrm{vol}_g=-2f\,\mathrm d\mathrm{vol}_g$。

</div>

<div data-mb-solution="trace-eliminates-curvature-in-scalar-equation-answer" data-mb-for="trace-eliminates-curvature-in-scalar-equation">

**1.3　用迹消去显式曲率。** 将两式组合，含 $R$ 的两项 $FF'R$ 和 $-F' FR$ 相消。再用 $\Box_gF=F'\Box_g\phi+F''X$，得到

$$
(2FZ+3(F')^2)\Box_g\phi
+(FZ'+F'Z+3F'F'')X
+4F'V-2FV'=0 .
$$

因此 $\Box_g\phi$ 的系数为 $2FZ+3(F')^2$，$X$ 的系数是该函数对 $\phi$ 的导数的一半。势能贡献为 $4F'V-2FV'$。整个消元只用乘法与加法，所以原方程的每个解都满足此式，包括 $F=0$ 的位置。

</div>

<div data-mb-solution="metric-dirichlet-variation-boundary-example-answer" data-mb-for="metric-dirichlet-variation-boundary-example">

**1.4　固定边界度量，散度还能贡献吗？** $p(0)=p(1)=0$，故在每一个坐标面上 $f=0$、$h^{\mu\nu}=0$。初始 $R=0$，由习题 1.2 计算 $\delta R=3\Box_\eta f$，体积变分所乘的初始曲率为零。这里

$$
\int_U\Box_\eta f\,\mathrm d^4x
=(-1+1+1+1)
 \left(\int_0^1 p''(s)\,\mathrm ds\right)
 \left(\int_0^1p(s)\,\mathrm ds\right)^3 .
$$

因为 $\int_0^1 p''=-2$、$\int_0^1p=1/6$，此值为 $-1/54$。所以 $\delta S_U=3(-1/54)=-1/18$。边界上度量的一阶变化虽为零，联络所含的法向导数仍有贡献。

</div>

<div data-mb-solution="linear-coupling-flat-check-answer" data-mb-for="linear-coupling-flat-check">

**1.5　只由非最小耦合留下的检验。** 平直背景上 $R=G_{\mu\nu}=0$，所以 $\mathcal P=R=0$ 对两个场都成立。度量方程的左边为

$$
\mathcal M_{\mu\nu}=\eta_{\mu\nu}\Box_\eta F-\partial_\mu\partial_\nu F .
$$

$\phi=x^1$ 时 $F=1+x^1$ 是仿射函数，二阶导数都为零，故两条方程都满足。$\phi=(x^1)^2$ 时 $\Box_\eta F=2$、$\partial_t^2F=0$，故 $\mathcal M_{00}=-2$。此时只满足标量方程。

</div>

## 第二章

<div data-mb-solution="conformal-curvature-time-and-space-sign-answer" data-mb-for="conformal-curvature-time-and-space-sign">

**2.1　空间缩放和时间缩放的号差。** 在两个情形中 $R_\eta=0$，而 $u$ 为线性函数，$\Box_\eta u=0$。若 $u=kx^1$，则 $(\nabla u)^2=k^2$；若 $u=kt$，则 $(\nabla u)^2=-k^2$。代入 (2.1) 得

$$
R_{e^{2kx^1}\eta}=-6k^2e^{-2kx^1},\qquad
R_{e^{2kt}\eta}=6k^2e^{-2kt}.
$$

</div>

<div data-mb-solution="exponential-couplings-in-einstein-form-answer" data-mb-for="exponential-couplings-in-einstein-form">

**2.2　三个指数耦合。** 有 $F'/F=a$、$Z/F=z_0$，所以

$$
K=z_0+\tfrac32 a^2,\qquad W(\phi)=V_0 e^{(b-2a)\phi}.
$$

当 $2z_0+3a^2>0$ 时，$\chi'=\sqrt{2z_0+3a^2}$。由 $\chi(0)=0$，得 $\chi=\sqrt{2z_0+3a^2}\,\phi$，故

$$
W(\phi(\chi))=V_0\exp\left(\frac{(b-2a)\chi}{\sqrt{2z_0+3a^2}}\right).
$$

</div>

<div data-mb-solution="kinetic-zero-for-squared-coupling-answer" data-mb-for="kinetic-zero-for-squared-coupling">

**2.3　共形度量存在，规范动能却退化。** 因 $F'/F=2\phi/(1+\phi^2)$，

$$
K(\phi)=\frac{6\phi^2}{(1+\phi^2)^2}.
$$

它仅在 $\phi=0$ 为零。对 $\phi>0$，有 $\sqrt{2K}=2\sqrt3\,\phi/(1+\phi^2)$，故可取 $\chi=\sqrt3\log(1+\phi^2)$。若 $\chi$ 是跨过零点的光滑坐标且 $\chi'(0)\ne0$，则以它表示的系数在该点仍为 $K(0)/\chi'(0)^2=0$，无法成为正的规范常系数。

</div>

<div data-mb-solution="nonzero-conformal-boundary-integral-answer" data-mb-for="nonzero-conformal-boundary-integral">

**2.4　共形散度项的积分可以非零。** 这里 $\sigma=t^2$，$\widetilde\Box\sigma=-2$，$\mathrm d\mathrm{vol}_{\widetilde g}=\mathrm d^4x$。所以原作用量减去 Einstein 形式的体积分等于 $6(-2)=-12$。也可直接核对两个体积分：$K=6$、$\widetilde X=-4t^2$，故 Einstein 形式的体积分为 $\int_0^1 24t^2\,\mathrm dt=8$。而 (2.3) 给 $R_g=F(-12+24t^2)$，代回原作用量得到 $-4$。紧支改变场和度量时，散度所用的数据在边界附近仍是原值，所以差值的变分为零。

</div>

<div data-mb-solution="negative-kinetic-under-real-reparametrization-answer" data-mb-for="negative-kinetic-under-real-reparametrization">

**2.5　正的曲率系数与负的动能系数。** 因 $F'/F=a$、$Z/F=-2a^2$，有

$$
K=-2a^2+\tfrac32a^2=-\tfrac12 a^2<0 .
$$

对可逆重参数化，$\partial_\mu\phi=(\mathrm d\phi/\mathrm d\chi)\partial_\mu\chi$，故新系数为 $K(\mathrm d\phi/\mathrm d\chi)^2=-a^2/(2(\chi')^2)$，仍严格为负。

</div>

## 第三章

<div data-mb-solution="constant-scalar-exponential-criterion-answer" data-mb-for="constant-scalar-exponential-criterion">

**3.1　指数势怎样匹配曲率系数。** $W(\phi)=V_0e^{(b-4a)\phi}$。因为 $V_0\ne0$ 且指数总为正，$W'(\phi_0)=0$ 当且仅当 $b=4a$。这一条件下任意 $\phi_0$ 都通过标量兼容检查，相应度量仍须满足 (3.1)，其中

$$
\Lambda=\frac{V(\phi_0)}{F(\phi_0)}
=V_0e^{(b-2a)\phi_0}=V_0e^{2a\phi_0}.
$$

</div>

<div data-mb-solution="zero-coupling-constant-curvature-condition-answer" data-mb-for="zero-coupling-constant-curvature-condition">

**3.2　曲率系数取零时还剩什么。** 当 $\phi=0$，有 $F_0=V_0=0$，所以度量方程自动成立。$F'_0=1$、$V'_0=a$，故标量方程要求 $R=2a$。若 $a=0$，可取 $g=\eta$、$\phi=0$。它满足 $R=0$，也满足已化为零的度量方程。

</div>

<div data-mb-solution="constant-brans-dicke-with-shifted-potential-answer" data-mb-for="constant-brans-dicke-with-shifted-potential">

**3.3　Brans–Dicke 模型里的平直常标量解。** 因 $F=\phi>0$，

$$
W(\phi)=\tfrac12m^2(1-b/\phi)^2,\qquad
W'(\phi)=\frac{m^2b(\phi-b)}{\phi^3}.
$$

故唯一的常标量候选为 $\phi_0=b$。此时 $V(b)=0$，按定理 3.1，度量只需满足 $R_{\mu\nu}=0$，故平直度量 $\eta$ 与 $\phi=b$ 给出一对解。结果与 $\omega$ 无关，因为常标量时含导数的动能变分项消失。

</div>

<div data-mb-solution="degenerate-brans-dicke-conformally-flat-solution-answer" data-mb-for="degenerate-brans-dicke-conformally-flat-solution">

**3.4　退化模型可以给出非平直的原度量。** 有 $\phi>0$ 且 $\phi g=\eta$，而 $\eta$ 满足 $\widetilde G_{\mu\nu}=0$。对 $V=0$ 应用命题 3.2，得到这是一对解。为算原曲率，用 (2.1) 取 $u=-a x^1$、基底为 $\eta$。此时 $\Box_\eta u=0$、$(\nabla u)^2=a^2$，故

$$
R_g=-6a^2e^{2a x^1}\ne0 .
$$

所以原度量并非平直度量，尽管曲率系数归一化之后的度量是平直的。

</div>

<div data-mb-solution="degenerate-kinetic-constant-potential-obstruction-answer" data-mb-for="degenerate-kinetic-constant-potential-obstruction">

**3.5　同样的动能退化，换一个势能。** 由 $\omega=-3/2$，(3.3) 左边为零，右边因 $V'=0$ 而等于 $-4V_0\ne0$。故没有解。换到 Einstein 形式时 $K=0$，所以标量变分只给 $W'=0$。而 $W=V_0/\phi^2$，$W'=-2V_0/\phi^3$ 在 $\phi>0$ 上处处非零，得到相同结论。

</div>
