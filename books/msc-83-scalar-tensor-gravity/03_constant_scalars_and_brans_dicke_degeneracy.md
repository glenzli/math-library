# 第三章　常标量何时成立，动能何时退化

若令标量在时空中处处等于同一个值，所有场值梯度都会消失。此时度量方程可能看起来与 Einstein 方程相同，标量方程却仍然检验这个常值能否取到。另一方面，曲率项的系数保持为正时，第二章算出的标量动能系数仍可能为零。常标量和退化动能是两个不同的约束，可以在 Brans–Dicke 子族中分别算清。

## 3.1　把常标量代回两条方程

沿用[第一章](01_nonminimal_action_and_field_variations.md)的四维作用量及方程。取 $\phi=\phi_0\in\mathcal I$ 为常数，记 $F_0=F(\phi_0)$、$V_0=V(\phi_0)$，撇号的下标 $0$ 同样表示在 $\phi_0$ 求值。

**定理 3.1（非零曲率系数时的常标量判据）。** 若 $F_0\ne0$，则 $(g,\phi_0)$ 满足两条场方程，当且仅当

$$
R_{\mu\nu}=\Lambda g_{\mu\nu},\qquad
\Lambda=\frac{V_0}{F_0},\qquad
\left.\frac{\mathrm d}{\mathrm d\phi}\left(\frac{V}{F^2}\right)\right|_{\phi_0}=0 .
\tag{3.1}
$$

**证明。** 对常标量，$X,\Box_g\phi,\nabla_\mu\nabla_\nu F$ 均为零。度量方程化为 $F_0G_{\mu\nu}+V_0g_{\mu\nu}=0$，标量方程化为 $F'_0 R-2V'_0=0$。对度量方程取迹，得到 $R=4V_0/F_0=4\Lambda$；代回度量方程得 $R_{\mu\nu}=\Lambda g_{\mu\nu}$。再代入标量方程，得到 $F_0V'_0-2V_0F'_0=0$。由于 $F_0\ne0$，这一式恰是 $W'(\phi_0)=0$，其中 $W=V/F^2$，因为

$$
W'=\frac{FV'-2VF'}{F^3}.
$$

反过来，由 (3.1) 有 $R=4\Lambda$，代回就可逐条验证度量与标量方程。$\square$

例如在 $F>0$ 的区间取 $V=\tfrac12 m^2 F^2(\phi-\phi_\star)^2$，其中 $m>0$、$\phi_\star$ 在该区间内。$W=\tfrac12m^2(\phi-\phi_\star)^2$ 的唯一临界点是 $\phi_\star$，且 $V(\phi_\star)=0$。所以 $\phi=\phi_\star$ 与任意 Ricci 平直度量配对都满足两条方程。选平直度量便得到一对具体解。

相比之下，取 $F=e^{2a\phi}$、$V$ 为非零常数且 $a\ne0$，则 $W'=-4a V e^{-4a\phi}$ 处处非零。对任何固定 $\phi_0$，度量方程虽可写成带 $\Lambda$ 的 Einstein 方程，标量条件却排除了全部常标量候选。

## 3.2　曲率系数为零时，留下的是不同的条件

若 $F_0=0$，度量方程只剩 $V_0 g_{\mu\nu}=0$。由度量非退化可知，存在解必须 $V_0=0$。在这个条件下，标量方程仍是 $F'_0R-2V'_0=0$。分情况即可读出：

- 若 $F'_0\ne0$，约束是 $R=2V'_0/F'_0$。这是对一个标量曲率的约束。
- 若 $F'_0=0$ 而 $V'_0\ne0$，标量方程不成立，故无解。
- 若 $F'_0=V'_0=0$，两条方程都恒成立，任意光滑 Lorentz 度量配这个常标量都满足方程。

上述条件也充分，因为代回后已经覆盖两条方程。比如取 $F=\phi^2$、$V=0$，让 $\phi=0$。这时 $F_0=F'_0=V_0=V'_0=0$，联立方程不再限制度量。若在 (1.5) 中先除以 $F$，就会丢掉整组这样的解；[第二章](02_conformal_transformation_and_einstein_action.md)的 Einstein 形式也只在正的 $F$ 区域适用。

## 3.3　Brans–Dicke 子族可以直接算出阈值

取 $\mathcal I=(0,\infty)$，$F(\phi)=\phi$、$Z(\phi)=\omega/\phi$，其中 $\omega\in\mathbb R$ 为常数。这就是本书规范下的 Brans–Dicke 子族，$V$ 是允许加上的势能。最初的无势模型可参见 [Brans 与 Dicke 1961 年原文，式 (6)](https://journals.aps.org/pr/abstract/10.1103/PhysRev.124.925)。

代入 (2.4)，得到

$$
K(\phi)=\frac{\omega+\tfrac32}{\phi^2},\qquad
W(\phi)=\frac{V(\phi)}{\phi^2}.
\tag{3.2}
$$

因此当 $\omega>-3/2$，可取 $\chi=\sqrt{2\omega+3}\log(\phi/\phi_\star)$ 得到正的规范动能。若 $\omega<-3/2$，共形度量 $\widetilde g=\phi g$ 仍然良定义，而标量动能在整个区间为负。仅凭这个系数就可以判断该二次项的局部符号。比如 $\omega=-2$ 时，$K=-1/(2\phi^2)$。

同一个阈值也出现在原变量的方程中。将 $\mathcal P=0$ 乘以 $\phi$，和度量方程的迹相加，所用的两式是

$$
\phi R-\frac{\omega}{\phi}X+2\omega\Box_g\phi-2\phi V'=0,\qquad
-\phi R+3\Box_g\phi+\frac{\omega}{\phi}X+4V=0 .
$$

一加即得

$$
(2\omega+3)\Box_g\phi=2\phi V'-4V.
\tag{3.3}
$$

当 $V=0$ 且 $\omega\ne-3/2$ 时，这要求 $\Box_g\phi=0$。在 $\omega=-3/2$ 时，这条组合方程只剩代数条件，直接除以 $2\omega+3$ 会失去这一情形。

## 3.4　动能恰为零时的一个完整解族

**命题 3.2（退化子族的局部解）。** 取 $\omega=-3/2$、$V(\phi)=\lambda\phi^2$，其中 $\lambda\in\mathbb R$。给定任意光滑正标量 $\phi$，若度量 $\widetilde g$ 满足 $\widetilde G_{\mu\nu}+\lambda\widetilde g_{\mu\nu}=0$，则 $g=\phi^{-1}\widetilde g$ 与 $\phi$ 共同满足原场方程。反过来，任何解在变换为 $(\widetilde g,\phi)$ 后都具有上述形式。

**证明。** 根据 (3.2)，$K$ 恒为零且 $W=\lambda$。所以 (2.5) 的体积分就是 $\int_U(R_{\widetilde g}-2\lambda)\,\mathrm d\mathrm{vol}_{\widetilde g}$，对 $\phi$ 的变分恒为零。对 $\widetilde g$ 的变分由定理 1.2 在常曲率系数和常势能情形给出，即 $\widetilde G_{\mu\nu}+\lambda\widetilde g_{\mu\nu}=0$。由定理 2.2 的双向驻定性，结论成立。$\square$

当 $\lambda=0$，令 $\widetilde g=\eta$，即可用任意正的光滑函数 $\phi$ 构造 $g=\phi^{-1}\eta$。在这一子族中，若以任意光滑实函数 $f$ 作紧支缩放

$$
\phi\longmapsto e^{2f}\phi,\qquad
g\longmapsto e^{-2f}g,
$$

则 $\widetilde g$ 不变，体积分保持原值，(2.5) 的散度积分也因边界附近没有变化而保持原值。这一冗余来自 $K=0$ 且 $W$ 恒定两个条件。当 $K=0$ 而 $W$ 变化时，标量还要满足 $W'(\phi)=0$，见习题 3.5。

## 习题

<div data-mb-exercise="constant-scalar-exponential-criterion">

**3.1　指数势怎样匹配曲率系数。** 取 $F=e^{2a\phi}$、$V=V_0e^{b\phi}$，其中 $V_0\ne0$，$a,b$ 为实常数。求常标量的兼容条件 $W'(\phi_0)=0$ 对参数的要求。满足该条件时，求给定 $\phi_0$ 所要求的 $\Lambda$。

</div>

<div data-mb-exercise="zero-coupling-constant-curvature-condition">

**3.2　曲率系数取零时还剩什么。** 在包含零的场值区间上取 $F(\phi)=\phi$、$V(\phi)=a\phi$、$Z=0$，其中 $a$ 为实常数。求 $\phi=0$ 时度量必须满足的条件，并给出 $a=0$ 时的一个具体解。

</div>

<div data-mb-exercise="constant-brans-dicke-with-shifted-potential">

**3.3　Brans–Dicke 模型里的平直常标量解。** 取任意常数 $\omega$，$V(\phi)=m^2(\phi-b)^2/2$，其中 $m,b>0$，且 $\phi>0$。找出所有可能的常标量值，并验证由它得到一个平直解。

</div>

<div data-mb-exercise="degenerate-brans-dicke-conformally-flat-solution">

**3.4　退化模型可以给出非平直的原度量。** 取 $\omega=-3/2$、$V=0$、$\phi=e^{2a x^1}$，$a\ne0$。令 $g=e^{-2a x^1}\eta$。证明这是一对解，并用第二章的共形公式求 $R_g$。

</div>

<div data-mb-exercise="degenerate-kinetic-constant-potential-obstruction">

**3.5　同样的动能退化，换一个势能。** 取 $\omega=-3/2$、$V=V_0$ 为非零常数，$\phi>0$。先用 (3.3) 判断是否存在解，再用 Einstein 形式的 $W'(\phi)=0$ 复核。

</div>

[查看习题解答](SOLUTIONS.md#第三章)
