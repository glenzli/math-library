# 习题解答

以下均使用正文的 $(-+++)$ 度量与带 $4\pi$ 的电荷归一化。视界练习中的 $\kappa$ 以指定的 Killing 向量为准。

## 第一章

<div data-mb-solution="maxwell-flux-from-coordinate-divergence-answer" data-mb-for="maxwell-flux-from-coordinate-divergence">

**1.1** 在 $0<\theta<\pi$ 的补丁中，四个对角分量的积是 $-e^{2\psi}r^4\sin^2\theta$，所以 $\sqrt{|\det g|}=e^\psi r^2\sin\theta$。又 $F_{rt}=\mathcal E e^\psi$，因此

$$
F^{rt}=f(-e^{-2\psi}/f)\mathcal E e^\psi=-e^{-\psi}\mathcal E,\qquad
\sqrt{|\det g|}F^{rt}=-r^2\mathcal E\sin\theta .
$$

这正是 $r$ 散度中被求导的量，两项 $e^\psi$ 互相抵消。故 $\partial_r(r^2\mathcal E)=0$；结合所选球面取向，$r^2\mathcal E$ 就是 (1.3) 的有号电荷。

</div>

<div data-mb-solution="electric-stress-tension-and-curvature-answer" data-mb-for="electric-stress-tension-and-curvature">

**1.2** $F=-\mathcal E e^0\wedge e^1$ 给出 $F_{\alpha\beta}F^{\alpha\beta}=-2\mathcal E^2$。在正交标架中，$F_{0\alpha}F_0{}^\alpha=\mathcal E^2$，$F_{1\alpha}F_1{}^\alpha=-\mathcal E^2$，两个角分量都是零。因此能量密度 $\varepsilon=\mathcal E^2/(8\pi)$，径向压力为 $-\varepsilon$，切向压力为 $\varepsilon$。混合迹是 $-\varepsilon-\varepsilon+\varepsilon+\varepsilon=0$。

Einstein 方程的迹给 $-R=0$，所以 $R^\mu{}_\nu=8\pi T^\mu{}_\nu$。利用 (1.3)，这个混合张量有两个特征值 $-Q^2/r^4$ 和两个 $Q^2/r^4$，故

$$
R_{\mu\nu}R^{\mu\nu}=R^\mu{}_\nu R^\nu{}_\mu=\frac{4Q^4}{r^8}.
$$

</div>

<div data-mb-solution="electrovac-mass-function-and-asymptote-answer" data-mb-for="electrovac-mass-function-and-asymptote">

**1.3** $rf=r-2m$，所以 $1-2m'=(rf)'=1-Q^2/r^2$，得到 $m'=Q^2/(2r^2)$。积分得 $m(r)=M-Q^2/(2r)$，其大半径极限为 $M$。当 $M=3,Q=2,r=4$ 时，$m(4)=3-4/8=5/2$。

</div>

<div data-mb-solution="angular-equation-from-radial-component-answer" data-mb-for="angular-equation-from-radial-component">

**1.4** 由 (1.5)，$r^2G^t{}_t=f-1+rf'$。求导得到 $2f'+rf''=2r(f''/2+f'/r)=2rG^\theta{}_\theta$，最后一步用了 $\psi=0$。如果 $G^t{}_t=-Q^2/r^4$，则 $(r^2G^t{}_t)'=2Q^2/r^3$，再除以 $2r$ 得 $G^\theta{}_\theta=Q^2/r^4$。

</div>

<div data-mb-solution="dyonic-field-geometry-from-flux-answer" data-mb-for="dyonic-field-geometry-from-flux">

**1.5** 磁项在正交标架中是 $\mathcal B e^2\wedge e^3$，其中 $\mathcal B=P/r^2$。因为 $*(e^2\wedge e^3)=e^0\wedge e^1$，有

$$
F=\frac{Q}{r^2}e^\psi dr\wedge dt+P\sin\theta\,d\theta\wedge d\phi,\qquad
*F=Q\sin\theta\,d\theta\wedge d\phi+\frac{P}{r^2}e^\psi dt\wedge dr .
$$

两式的径向项作外微分时有重复的 $dr$，常数乘球面面积形式的角项也闭合，因此 $dF=d*F=0$。球面上 $F$ 的积分除以 $4\pi$ 得磁通量参数 $P$。电、磁项分别作用于 $\{0,1\}$ 与 $\{2,3\}$ 两个分离的块，没有混合应力项。由 $F_{\alpha\beta}F^{\alpha\beta}=2(\mathcal B^2-\mathcal E^2)$ 代回 (1.1)，四个混合分量依次为 $(-1,-1,1,1)(\mathcal E^2+\mathcal B^2)/(8\pi)$。所以第 1.3 节的径向和角方程中 $Q^2$ 都换成 $Q^2+P^2$，同样的积分给 $f=1-2M/r+(Q^2+P^2)/r^2$。

</div>

## 第二章

<div data-mb-solution="ingoing-chart-inverse-and-electrical-contraction-answer" data-mb-for="ingoing-chart-inverse-and-electrical-contraction">

**2.1** 在入射图中 $F_{rv}=Q/r^2$，$F_{vr}=-Q/r^2$。由 $g^{rr}=f,\ g^{vv}=0,\ g^{vr}=g^{rv}=1$，

$$
F^{rv}=g^{rr}g^{vv}F_{rv}+g^{rv}g^{vr}F_{vr}=-Q/r^2,\qquad
F_{\alpha\beta}F^{\alpha\beta}=2F_{rv}F^{rv}=-2Q^2/r^4.
$$

带 $f$ 的项乘上了 $g^{vv}=0$，剩下的交叉项系数为 $1$。在正根 $r_h$ 处，最后两式只含正半径的有限负幂。

</div>

<div data-mb-solution="affine-ingoing-rays-cross-both-roots-answer" data-mb-for="affine-ingoing-rays-cross-both-roots">

**2.2** $g_{rr}=0$，而 $g_{rv}=1$、其他 $g_{r\mu}=0$，这整行的分量都是常数。故

$$
\Gamma^\mu_{rr}=\tfrac12g^{\mu\sigma}(2\partial_rg_{r\sigma}-\partial_\sigma g_{rr})=0.
$$

曲线切向为 $-\partial_r$，范数为零，且 $g(U,-\partial_r)=-1<0$，所以对第 2.1 节所定的时向是未来向。其二阶坐标导数为零，全部测地方程成立。由 $r=r_0-\lambda$，到达外根和内根的参数增量分别为 $r_0-r_+$、$r_0-r_-$，都是有限的。

</div>

<div data-mb-solution="signed-gravities-from-two-horizon-radii-answer" data-mb-for="signed-gravities-from-two-horizon-radii">

**2.3** 从 (2.3) 得 $2M=r_++r_-=7$ 和 $Q^2=r_+r_-=10$，故 $M=7/2,|Q|=\sqrt{10}$。外侧 $\kappa_+=(5-2)/(2\cdot25)=3/50$，内侧 $\kappa_-=(2-5)/(2\cdot4)=-3/8$。对常数倍 $\widetilde K=3K$，有 $\nabla_{\widetilde K}\widetilde K=9\nabla_KK=3\kappa_h\widetilde K$，所以这两个有号值也都乘以三。

</div>

<div data-mb-solution="extremal-tortoise-and-null-crossing-answer" data-mb-for="extremal-tortoise-and-null-crossing">

**2.4** 此时 $1/f=r^2/(r-1)^2=1+2/(r-1)+1/(r-1)^2$，所以一组原函数为 $r+2\log|r-1|-1/(r-1)+C$。重根满足 $f'(1)=0$，因而 $\kappa=0$。入射图在 $r=1$ 的块是 $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$，行列式为 $-1$，其逆是本身。

</div>

<div data-mb-solution="zero-charge-limit-and-disappearing-inner-root-answer" data-mb-for="zero-charge-limit-and-disappearing-inner-root">

**2.5** 有理化得 $r_-=Q^2/(M+\sqrt{M^2-Q^2})$，所以 $r_-/Q^2\to1/(2M)$。与此同时 $r_+\to2M$、$\kappa_+=(r_+-r_-)/(2r_+^2)\to1/(4M)$。当 $Q=0$，直接解 $1-2M/r=0$，定义域 $r>0$ 中仅有 $2M$ 一个根；趋向零的内根已到达该定义域的端点。

</div>

## 第三章

<div data-mb-solution="radial-acceleration-at-turning-point-answer" data-mb-for="radial-acceleration-at-turning-point">

**3.1** 在赤道面，$g_{tt}=-f,\ g_{rr}=f^{-1},\ g_{\phi\phi}=r^2$。由连接定义，$\Gamma^r_{tt}=ff'/2$、$\Gamma^r_{rr}=-f'/(2f)$、$\Gamma^r_{\phi\phi}=-rf$。因此

$$
\ddot r=-\frac{f'}{2f}(E^2-\dot r^{\,2})+\frac{fL^2}{r^3}.
$$

由 (3.1)，$E^2-\dot r^2=L^2f/r^2$，故右边等于 $-L^2(f'/r^2-2f/r^3)/2=-L^2V'/2$。对 $r>\rho_+$ 有 $V'<0$，因此转折点的径向加速度朝向半径增加的一侧。

</div>

<div data-mb-solution="exact-interlacing-for-charged-example-answer" data-mb-for="exact-interlacing-for-charged-example">

**3.2** $r_\pm=3\pm\sqrt5$。二次式为 $r^2-9r+8=(r-1)(r-8)$，故 $\rho_-=1,\rho_+=8$。由于 $2<\sqrt5<3$，得 $0<3-\sqrt5<1<3+\sqrt5<8$。在小根处 $f(1)=1-6+4=-1$；在大根处 $f(8)=1-6/8+4/64=5/16$。式 (3.5) 给 $b_c=32/\sqrt5$。

</div>

<div data-mb-solution="critical-impact-in-two-limits-answer" data-mb-for="critical-impact-in-two-limits">

**3.3** $Q=0$ 时，$\rho_+=3M$，$f(3M)=1/3$，从而 $b_c=3\sqrt3\,M$。$|Q|=M$ 时，$\rho_+=2M$，$f(2M)=1/4$，所以 $b_c=4M$。把仿射参数改成 $\widetilde\lambda=a\lambda+c$（$a>0$），$E,L$ 都除以相同的 $a$，故 $|L|/E$ 不变。

</div>

<div data-mb-solution="exact-factorization-of-critical-radial-potential-answer" data-mb-for="exact-factorization-of-critical-radial-potential">

**3.4** 左侧为 $\omega r^4-r^2+2Mr-Q^2$。令 $C=-Q^2/(\omega\rho^2)$，右侧展开为

$$
\omega\bigl[r^4+(C-3\rho^2)r^2+(2\rho^3-2\rho C)r+\rho^2 C\bigr].
$$

用 $\omega=(M\rho-Q^2)/\rho^4$ 与 $\rho^2=3M\rho-2Q^2$，后三个系数依次化成 $-1,2M,-Q^2$。在 $r=\rho$ 处，括号为 $3\rho^2-Q^2/(\omega\rho^2)$；乘上 $\omega$ 可写成 $(2\rho-3M)/\rho>0$。因此在 $\rho$ 的右邻域，临界入射的速度大小 $\sqrt{E^2-L^2V(r)}=|L|\sqrt{\omega-V(r)}$ 与 $r-\rho$ 成比例。到达极限半径所需的仿射积分于是按 $\int dr/(r-\rho)$ 发散。

</div>

<div data-mb-solution="overcharged-degenerate-circular-root-answer" data-mb-for="overcharged-degenerate-circular-root">

**3.5** $P(r)=r^2-3r+9/4=(r-3/2)^2$，只有双根 $\rho=3/2$。此处 $f(\rho)=1-4/3+1/2=1/6>0$，而 $r^2 f(r)=(r-1)^2+1/8>0$ 在整个 $r>0$ 都成立，所以没有正视界。$V'=-2(r-\rho)^2/r^5\le0$，除 $\rho$ 处外严格为负，故 $V$ 穿过该点时仍严格下降。取 $E^2=L^2V(\rho)>0$ 可以做出恒半径零测地线，但势导数在该点有二阶零点，因而 $V''(\rho)=0$，不存在一侧升高、另一侧下降的非退化势顶。

</div>
