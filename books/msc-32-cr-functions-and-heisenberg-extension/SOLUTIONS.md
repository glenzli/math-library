# 习题解答

## 第一章　在实超曲面上找出复切方向

<div data-mb-solution="cr-01-quadratic-model-answer" data-mb-for="cr-01-quadratic-model">

**1.1　两种二次图。** 若 $\phi=2z\bar z$，则 $\phi_{\bar z}=2z$、$\phi_{z\bar z}=2$，故 $\bar L_\phi=\partial_{\bar z}-2iz\partial_t$，括号为 $-4i\partial_t$。若 $\phi=(z^2+\bar z^2)/2$，则 $\phi_{\bar z}=\bar z$，而 $\partial_z\bar z=0$。这时 $\bar L_\phi=\partial_{\bar z}-i\bar z\partial_t$，且括号恒为零。

</div>

<div data-mb-solution="cr-01-coordinate-traces-answer" data-mb-for="cr-01-coordinate-traces">

**1.2　全纯坐标及其共轭的限制。** 由于 $\bar L(z^2)=0$，而 $\bar L(t+i|z|^2)=iz-iz=0$，乘积法则给出 $\bar L(z^2(t+i|z|^2))=0$。对共轭坐标，导数为

$$
\bar L(t-i|z|^2)=-iz-iz=-2iz.
$$

它在 $z\ne0$ 处非零，故第二个限制函数不满足全空间 CR 方程。

</div>

<div data-mb-solution="cr-01-real-bracket-answer" data-mb-for="cr-01-real-bracket">

**1.3　把括号落到一个点上。** 对 $X=\partial_x+2y\partial_t$、$Y=\partial_y-2x\partial_t$，竖直括号系数为 $X(-2x)-Y(2y)=-2-2=-4$，横向系数均为零，故 $[X,Y]=-4\partial_t$。在 $(1,0,0)$ 有 $X=\partial_x$，$Y=\partial_y-2\partial_t$，且 $\theta=dt+2dy$。逐项代入得 $\theta(X)=0$、$\theta(Y)=-2+2=0$、$\theta([X,Y])=-4$。

</div>

<div data-mb-solution="cr-01-quartic-graph-answer" data-mb-for="cr-01-quartic-graph">

**1.4　四次图的退化点。** $\phi=z^2\bar z^2$ 给出 $\phi_{\bar z}=2z^2\bar z=2z|z|^2$，再取 $z$ 导数得 $\phi_{z\bar z}=4|z|^2$。因此

$$
\bar L_\phi=\partial_{\bar z}-2iz|z|^2\partial_t,\qquad
[L_\phi,\bar L_\phi]=-8i|z|^2\partial_t.
$$

在 $z\ne0$ 处括号是非零的竖直向量，可以补出竖直方向。在 $z=0$ 的整条 $t$ 轴上，该一阶括号本身为零。

</div>

<div data-mb-solution="cr-01-remove-harmonic-term-answer" data-mb-for="cr-01-remove-harmonic-term">

**1.5　去掉图上的调和二次项。** 记 $w'=w-iz^2$。因 $\operatorname{Im}(-iz^2)=-\operatorname{Re}z^2$，在原图上有 $\operatorname{Im}w'=\operatorname{Im}w-\operatorname{Re}z^2=|z|^2$。变换的全纯逆是加回 $iz^2$，所以确实把两个超曲面互相对应。又 $\operatorname{Re}(-iz^2)=\operatorname{Im}z^2$，故新实坐标是 $t'=t+\operatorname{Im}z^2$。原来的 $\phi_{z\bar z}=1+0=1$，所以复括号在原图坐标中为 $-2i\partial_t$，而 $\partial_t$ 映为 $\partial_{t'}$。

</div>

## 第二章　把竖直频率送入全纯的上侧延拓

<div data-mb-solution="cr-02-single-mode-answer" data-mb-for="cr-02-single-mode">

**2.1　单个竖直频率。** 有 $\partial_{\bar z}u=-\lambda z u$，$\partial_tu=i\lambda u$，所以 $\bar Lu=(-\lambda z+\lambda z)u=0$。环境全纯函数是 $z^m e^{i\lambda w}$，代入 $w=t+i|z|^2$ 得到 $u$。其横向模长是 $|z|^m e^{-\lambda |z|^2}$，在 $\lambda>0$ 时快速衰减，在 $\lambda<0$ 时沿 $|z|\to\infty$ 指数增长。任取 $z\ne0$，模长对 $t$ 恒定且非零，所以不论 $\lambda$ 的符号，这个单模式都不属于整空间 Schwartz 类。

</div>

<div data-mb-solution="cr-02-positive-frequency-packet-answer" data-mb-for="cr-02-positive-frequency-packet">

**2.2　一个非零的 Schwartz CR 数据。** 可以在积分内取 $\bar L$，因为频率支撑紧，各导数在紧的 $(z,t)$ 域上一致有界。每个单频项都满足 CR 方程，故积分也满足。在 $z=1,t=0$ 的积分是非零非负函数 $\chi(\lambda)e^{-\lambda}$ 的积分，因而 $f$ 非零。

对任意 $x,y,t$ 导数，积分中只多出关于 $x,y,\lambda$ 的多项式因子。再对 $\lambda$ 任意多次分部积分可以乘上 $t$ 的任意次幂而仍受积分控制，边界项因 $\chi$ 的紧支撑消失。被积函数始终带 $e^{-\lambda|z|^2}$，在支撑上 $\lambda\ge1$，所以所有 $z$ 多项式权重都可由 $e^{-|z|^2}$ 控制。由此各个 Schwartz 半范数有限。Fourier 反演表明 $\widehat f(z,\lambda)=\chi(\lambda)z e^{-\lambda|z|^2}$（将 $\chi$ 延零），故 $a_\lambda(z)=z\chi(\lambda)$。所求延拓为

$$
F(z,w)=\frac{z}{2\pi}\int_1^2 \chi(\lambda)e^{i\lambda w}\,d\lambda.
$$

</div>

<div data-mb-solution="cr-02-uniform-boundary-rate-answer" data-mb-for="cr-02-uniform-boundary-rate">

**2.3　量化竖直边界极限。** 将定理中的延拓公式代入 $w=t+i(|z|^2+h)$，与边界的反演公式相减，差值的模至多为

$$
\frac1{2\pi}\int_0^\infty|\widehat f(z,\lambda)|(1-e^{-h\lambda})\,d\lambda
\le\frac{h}{2\pi}\int_0^\infty\lambda|\widehat f(z,\lambda)|\,d\lambda.
$$

最后用了 $1-e^{-r}\le r$ 对 $r\ge0$ 成立。第 2.1 节的估计用 $B=3$ 即足以保证 $\sup_z\int_0^\infty\lambda|\widehat f(z,\lambda)|\,d\lambda<\infty$。故可以取 $C_f=(2\pi)^{-1}$ 乘以这个上确界。

</div>

<div data-mb-solution="cr-02-real-boundary-data-answer" data-mb-for="cr-02-real-boundary-data">

**2.4　实值边界数据的频率对称性。** 由于 $f$ 取实值，对定义积分取共轭得 $\overline{\widehat f(z,\lambda)}=\widehat f(z,-\lambda)$。命题 2.1 已使 $\lambda\le0$ 的频率为零。若 $\lambda>0$，则 $-\lambda<0$，由对称性 $\widehat f(z,\lambda)$ 也为零。全部频率消失，再由逐个 $z$ 的 Fourier 反演得 $f=0$。

</div>

<div data-mb-solution="cr-02-negative-frequency-packet-answer" data-mb-for="cr-02-negative-frequency-packet">

**2.5　只在竖直方向的衰减不够。** 对固定 $z$，$\chi(\lambda)e^{-\lambda |z|^2}$ 是光滑紧支撑函数，逆 Fourier 变换是 $t$ 的 Schwartz 函数，这也可由反复分部积分得到。对每个紧的横向集合可以在积分内微分，而单频项的 $\bar L$ 读数为零，故 $\bar Lu=0$。反演给出 $\widehat u(z,\lambda)=\chi(\lambda)e^{-\lambda |z|^2}$，其支持恰是 $\chi$ 的支持，全部在 $(-2,-1)$ 中。对 $t=0$，非负性给出

$$
u(z,0)=\frac1{2\pi}\int_{-2}^{-1}\chi(\lambda)e^{-\lambda|z|^2}\,d\lambda
\ge\frac{e^{|z|^2}}{2\pi}\int_{-2}^{-1}\chi(\lambda)\,d\lambda.
$$

右边随 $|z|\to\infty$ 指数增长，所以 $u$ 在全空间不属于 Schwartz 类。

</div>
