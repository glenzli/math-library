# 习题解答

## 第一章

<div data-mb-solution="mhd-stress-divergence-condition-answer" data-mb-for="mhd-stress-divergence-condition">

**练习 1.1 解。** 因 $(\nabla\cdot(b\otimes b))_i=\sum_j b_j\partial_jb_i+b_i\nabla\cdot b$，而 $(\nabla\times b)\times b=(b\cdot\nabla)b-\nabla(|b|^2/2)$，两表达式的差正是 $b\nabla\cdot b$。对 $b=\sin x_1\,\mathbf e_1$，旋度为零，所以洛伦兹力为零。磁应力张量为对角阵，第一项为 $\tfrac12\sin^2 x_1$，后两项为 $-\tfrac12\sin^2 x_1$，故散度为 $\sin x_1\cos x_1\,\mathbf e_1$。它正等于此例的 $b\nabla\cdot b$。

</div>

<div data-mb-solution="mhd-divergence-heat-mode-answer" data-mb-for="mhd-divergence-heat-mode">

**练习 1.2 解。** 因 $\Delta\cos(kx_1)=-k^2\cos(kx_1)$，直接代入热方程可得
$$
d(t,x)=a\exp(-\eta k^2t)\cos(kx_1).
$$
它符合初值。对任何两个光滑解的差应用命题 1.1 中的能量计算，初始平方积分为零，故两解相等。当 $\eta=0$ 时，因子恒为 $1$，非零初始模被原样保留。理想感应可保持已满足的无散约束，无法消去给定的非零初始偏差。

</div>

<div data-mb-solution="mhd-diffusing-shear-energy-answer" data-mb-for="mhd-diffusing-shear-energy">

**练习 1.3 解。** $b$ 只在 $x_2$ 方向变化，且指向 $\mathbf e_1$，所以 $\nabla\cdot b=0$ 且 $(b\cdot\nabla)b=0$。取 $p=-|b|^2/2$，即令总压力 $P=0$，动量方程的各项均为零。感应方程化为 $b_t=\eta\Delta b$，它对给定的余弦和指数因子成立。仅有磁能，
$$
\mathcal E(t)=\frac12\mathrm e^{-2\eta t}\int_{\mathbb T^3}\cos^2 x_2\,\mathrm dx=2\pi^3\mathrm e^{-2\eta t}.
$$
其导数是 $-4\eta\pi^3\mathrm e^{-2\eta t}$。又有 $\int|\nabla b|^2=4\pi^3\mathrm e^{-2\eta t}$，与定理 1.2 的磁扩散项一致。

</div>

<div data-mb-solution="mhd-total-pressure-reconstruction-answer" data-mb-for="mhd-total-pressure-reconstruction">

**练习 1.4 解。** 对动量方程取散度，时间导数及速度扩散的散度都为零。展开 $\nabla\cdot[(u\cdot\nabla)u]$ 得 $\sum_{i,j}(\partial_i u_j)(\partial_j u_i)$，另一个二阶项 $u\cdot\nabla(\nabla\cdot u)$ 消失。对磁张力用同一乘积法则，则
$$
-\Delta P=\sum_{i,j}(\partial_i u_j)(\partial_j u_i)
-\sum_{i,j}(\partial_i b_j)(\partial_j b_i).
$$
题中非零的一阶导数各来自前两个坐标的交叉项。速度求和为 $2\cos x_1\cos x_2$，磁场求和为 $4\sin2x_1\sin x_2$。这两个 Fourier 形状在 $-\Delta$ 下的特征值分别为 $2,5$，所以零平均总压力为
$$
P=\cos x_1\cos x_2-\tfrac45\sin2x_1\sin x_2 .
$$

</div>

<div data-mb-solution="mhd-mean-free-energy-decay-answer" data-mb-for="mhd-mean-free-energy-decay">

**练习 1.5 解。** 对总压力形式的两式求空间积分。$\nabla P$ 和两个 Laplace 项的积分都是零。每个非线性项形如 $(v\cdot\nabla)w$，其中 $v$ 无散，所以逐分量写为 $\sum_j\partial_j(v_jw_i)$，其周期积分也是零。于是 $\langle u\rangle,\langle b\rangle$ 恒定。减去这两项以后，$\mathcal E_0$ 与总能量的差是一个常数。设 $m=\min(\nu,\eta)>0$。周期 Fourier 展开中非零模满足 $|k|^2\ge1$，Parseval 等式给出 $\int|\nabla u|^2\ge\int|u-\langle u\rangle|^2$，对 $b$ 同样成立。代入定理 1.2 得
$$
\mathcal E_0'(t)\le-2m\mathcal E_0(t).
$$
乘以积分因子 $\exp(2mt)$，可得 $\mathcal E_0(t)\le\mathcal E_0(0)\exp(-2mt)$。

</div>

## 第二章

<div data-mb-solution="mhd-elsasser-unequal-diffusion-answer" data-mb-for="mhd-elsasser-unequal-diffusion">

**练习 2.1 解。** 令 $\delta=(\nu-\eta)/2\ne0$。初始负支为零，所以它的输运和自身扩散项都是零，交叉扩散项为 $\delta\Delta z^+=-\delta\cos x_3\,\mathbf e_1$。若负支在一个时段内保持为零，初始时刻必须满足 $\nabla P=-\delta\cos x_3\,\mathbf e_1$。对第一分量沿 $x_1$ 取整周期积分，左侧给出零，右侧在 $x_3=0$ 给出 $-2\pi\delta\ne0$，矛盾。故这个初态不能维持单支为零。

</div>

<div data-mb-solution="mhd-cross-helicity-balance-answer" data-mb-for="mhd-cross-helicity-balance">

**练习 2.2 解。** 令 $A:B=\sum_{i,j}A_{ij}B_{ij}$ 为矩阵的逐项内积。两支方程分别乘 $z^\pm/2$ 积分，输运和压力项均消失，得到
$$
(E^\pm)'=-\frac{\mu}{2}\int|\nabla z^\pm|^2\,\mathrm dx
-\frac{\delta}{2}\int\nabla z^\pm:\nabla z^\mp\,\mathrm dx.
$$
后两个交叉积分相等，所以在 $H=E^+-E^-$ 的导数里相消。因 $|\nabla z^+|^2-|\nabla z^-|^2=4\nabla u:\nabla b$，故
$$
H'=-(\nu+\eta)\int\nabla u:\nabla b\,\mathrm dx.
$$
若某时刻 $b=-u$，右端为 $(\nu+\eta)\int|\nabla u|^2$。光滑周期 $u$ 不是常量时该积分严格为正，因此此时 $H'>0$。

</div>

<div data-mb-solution="mhd-alfven-standing-wave-answer" data-mb-for="mhd-alfven-standing-wave">

**练习 2.3 解。** 初始两支同为 $a\cos x_3\,\mathbf e_1$，随背景场向相反方向平移，得 $w^\pm(t,x)=a\cos(x_3\pm Bt)\,\mathbf e_1$。取和与差的一半，
$$
v=a\cos x_3\cos(Bt)\,\mathbf e_1,\qquad
h=-a\sin x_3\sin(Bt)\,\mathbf e_1.
$$
在 $t=\pi/(2B)$ 时 $v=0$，$h=-a\sin x_3\,\mathbf e_1$。因同频的余弦和正弦在周期上的平方积分相等，磁扰动能此时恰等于初始速度扰动动能。

</div>

<div data-mb-solution="mhd-perpendicular-and-constant-modes-answer" data-mb-for="mhd-perpendicular-and-constant-modes">

**练习 2.4 解。** $B_0\cdot\nabla=\partial_3$，对两个给定剖面均为零，各场只满足一模热方程。初始非零模的 $|k|^2=1$，因此
$$
v(t,x)=\mathrm e^{-\mu t}\cos x_1\,\mathbf e_2,\qquad
h(t,x)=\mathrm e^{-\mu t}\sin x_1\,\mathbf e_3.
$$
它没有非零的实传播频率。当 $\mu=0$，剖面静止。加入的常向量是 $k=0$ 模，背景输运和扩散都不作用在它上面，故 $h$ 在上述表达式之外始终多出 $a_0$，$v$ 保持原式。

</div>

<div data-mb-solution="mhd-alfven-circular-polarization-answer" data-mb-for="mhd-alfven-circular-polarization">

**练习 2.5 解。** 正支频率为 $-B$，相位角为 $s=x_3+Bt$。取复振幅乘 $\exp(\mathrm i s)$ 的实部，得到 $w^+=\cos s\,\mathbf e_1-\sin s\,\mathbf e_2$。因 $w^-=0$，
$$
v=h=\tfrac12(\cos s\,\mathbf e_1-\sin s\,\mathbf e_2).
$$
两个分量均与 $B_0$ 垂直，固定位置观察到振幅在横向平面旋转，$|v|=\tfrac12\sqrt{\cos^2s+\sin^2s}=1/2$ 保持恒定。

</div>

## 第三章

<div data-mb-solution="mhd-exact-wave-reconstruct-fields-answer" data-mb-for="mhd-exact-wave-reconstruct-fields">

**练习 3.1 解。** $F$ 无散，因为它只随 $x_3$ 变化而第三分量为零。令 $s=x_3+2t$，按命题 3.1，
$$
u=\tfrac12(\cos s,\cos 2s,0),\qquad b=2\mathbf e_3+u.
$$
总压力取零时，$p=-|b|^2/2$。因 $u$ 与 $\mathbf e_3$ 正交，$|b|^2=4+(\cos^2s+\cos^2 2s)/4$，故 $p=-2-(\cos^2s+\cos^2 2s)/8$。

</div>

<div data-mb-solution="mhd-exact-wave-equal-diffusion-answer" data-mb-for="mhd-exact-wave-equal-diffusion">

**练习 3.2 解。** 因两种扩散相等，$w^-=0$ 与空间常总压力仍满足负支方程。正支方程为 $\partial_t w^+-2\partial_3w^+=\mu\Delta w^+$，故在平移坐标 $s=x_3+2t$ 中，第一个模乘 $\mathrm e^{-\mu t}$，第二个模乘 $\mathrm e^{-4\mu t}$。于是
$$
w^+(t,x)=(\mathrm e^{-\mu t}\cos s,\mathrm e^{-4\mu t}\cos 2s,0).
$$
代入该方程也可逐项核验。$u$ 与 $b-B_0$ 都等于 $w^+/2$，扰动能量为 $\tfrac14\int|w^+|^2$。两个余弦的平方积分在 $\mathbb T^3$ 上都为 $4\pi^3$，所以扰动能量为 $\pi^3(\mathrm e^{-2\mu t}+\mathrm e^{-8\mu t})$。

</div>

<div data-mb-solution="mhd-counterpropagating-curl-answer" data-mb-for="mhd-counterpropagating-curl">

**练习 3.3 解。** 两个剖面与 $x_3$ 无关，所以背景场方向的平移对它们都没有影响。若按此提议一直保持初始形状，正支方程的时间导数和背景输运均为零，非线性项则为
$$
(w^-\cdot\nabla)w^+=-\cos2x_1\sin x_2\,\mathbf e_1.
$$
该项的第三个旋度分量为 $\cos2x_1\cos x_2$，非恒为零。它不能等于 $-\nabla P$，因此这个各自平移的提议不满足正支方程。

</div>

<div data-mb-solution="mhd-moving-shear-surface-answer" data-mb-for="mhd-moving-shear-surface">

**练习 3.4 解。** 两场无散，而且以 $u$ 作方向导数都为零，因为它只指向 $x_1$，而各场仅随 $x_2$ 变化。磁场方向的导数在这些场上等于 $\partial_2$。直接验得
$$
\partial_t u=-\sin x_2\sin t\,\mathbf e_1=(b\cdot\nabla)b,\qquad
\partial_t b=\cos x_2\cos t\,\mathbf e_1=(b\cdot\nabla)u.
$$
故理想方程成立。流轨迹的第二、三坐标不动，第一坐标积分得
$$
X(t,a)=(a_1+\sin a_2\sin t,a_2,a_3).
$$
搬运后的曲面用 $a_2,a_3$ 参数化，两个切向量是 $(\cos a_2\sin t,1,0)$、$(0,0,1)$，它们的叉积为 $(1,-\cos a_2\sin t,0)$。沿曲面的磁场为 $(\cos a_2\sin t,1,0)$，与该向量面积元素的内积处处为零。故磁通始终为零，与初始磁场 $\mathbf e_2$ 在原曲面上的零通量一致。

</div>

<div data-mb-solution="mhd-resistive-flux-counterexample-answer" data-mb-for="mhd-resistive-flux-counterexample">

**练习 3.5 解。** $b$ 与 $x_1$ 无关且仅有第一分量，因此无散且 $(b\cdot\nabla)b=0$。取 $P=0$ 时动量方程成立。感应方程为 $b_t=\eta\Delta b$，而 $\Delta b=-4b$，符合给定指数衰减。由于 $u=0$，曲面固定，磁通为
$$
\Phi(t)=\mathrm e^{-4\eta t}\int_0^{\pi/4}\cos(2x_2)\,\mathrm dx_2\int_0^1\mathrm dx_3
=\tfrac12\mathrm e^{-4\eta t}.
$$
故 $\Phi'(t)=-2\eta\mathrm e^{-4\eta t}$。由 $\Delta b=-4b$，磁扩散项的曲面积分是 $-4\eta\Phi(t)$，与该导数相等。

</div>
