# 习题解答

## 第一章　Glen 剪切律与浅冰通量

<div data-mb-solution="shallow-ice-linear-shear-column-proof" data-mb-for="shallow-ice-linear-shear-column">

**练习 1.1 解。** 因 $s_x=-1$，有 $\tau=s-z$，故 $u_z=3(s-z)$。在床面 $u(b)=0$，积分给
$$
u(z)=\tfrac32\bigl(9-(s-z)^2\bigr),\qquad u(s)=27/2.
$$
直接积分得 $q=\tfrac32\left(9\cdot3-3^3/3\right)=27$。通量公式里 $K=A/(n+2)=1$，所以 $q=-1\cdot3^3\cdot(-1)=27$，与速度积分一致。

</div>

<div data-mb-solution="shallow-ice-inclined-bed-constant-thickness-proof" data-mb-for="shallow-ice-inclined-bed-constant-thickness">

**练习 1.2 解。** $s=2-x/2$，故 $s_x=-1/2$ 且 $g_3(s_x)=-1/8$。实际通量是 $-2^5(-1/8)=4$。$H$ 恒定，$H_x=0$。若以厚度梯度取代表面坡度，计算就给 $q=0$，遗漏整个由床坡带来的表面驱动。

</div>

<div data-mb-solution="shallow-ice-additive-basal-velocity-proof" data-mb-for="shallow-ice-additive-basal-velocity">

**练习 1.3 解。** 新旧的 $u_z$ 相同，因此在每个截面上两速度相差一个与 $z$ 无关的常数。新旧床面速度相差 $u_b$，故新剖面等于旧剖面加 $u_b$。对厚度积分得通量增量 $(s-b)u_b=Hu_b$。合成算例中旧通量为 $1/2$，$H=2$、$u_b=2$，因此新通量为 $1/2+4=9/2$。

</div>

<div data-mb-solution="shallow-ice-surface-to-average-speed-proof" data-mb-for="shallow-ice-surface-to-average-speed">

**练习 1.4 解。** $(s-z)/H=1-y$。将速度公式除以同一截面的表面速度，得 $u(z)/u(s)=1-(1-y)^{n+1}$。它关于 $y$ 的单位区间积分为 $1-1/(n+2)=(n+1)/(n+2)$，这正是 $(q/H)/u(s)$。$n=1$ 时比值 $2/3$，$n=3$ 时为 $4/5$。这两个比值也适用于水平速度方向为负的截面。

</div>

<div data-mb-solution="shallow-ice-kinematic-mass-balance-proof" data-mb-for="shallow-ice-kinematic-mass-balance">

**练习 1.5 解。** $u_x=z$、$w_z=-z$ 相消，所以不可压缩。在 $z=0$，$u=w=0$，满足平床不透底与无滑移。表面有 $s_x=0$、$w(s)=-2$，故 $a=s_t+u(s)s_x-w(s)=1+0+2=3$。另一方面，在所取时刻 $q=\int_0^2xz\,dz=2x$，有 $q_x=2$ 与 $H_t=s_t=1$，所以厚度方程同样给 $a=3$。

</div>

## 第二章　恒定积累下的 Vialov 厚度剖面

<div data-mb-solution="shallow-ice-vialov-linear-rheology-proof" data-mb-for="shallow-ice-vialov-linear-rheology">

**练习 2.1 解。** $q=a_0x=x$。对 $n=1$ 有 $r=2,m=4$，所以 $H^4=2(1/2)(9-x^2)=9-x^2$。分水岭厚度 $H(0)=9^{1/4}=\sqrt3$。求导得 $H'(x)=-x/[2(9-x^2)^{3/4}]$，故 $H'(2)=-5^{-3/4}$。在 $x=2$，$H^3=5^{3/4}$，于是 $q=-2H^3H'=2$。

</div>

<div data-mb-solution="shallow-ice-vialov-center-scaling-proof" data-mb-for="shallow-ice-vialov-center-scaling">

**练习 2.2 解。** 从 $H_0=[2(a_0/K)^{1/n}L^r]^{1/m}$ 知，$H_0$ 关于 $L$ 的指数是 $r/m=1/2$，关于 $a_0$ 的指数是 $1/(nm)=1/[2(n+1)]$。取 $n=3$，两操作的倍数依次为 $4^{1/2}=2$ 和 $256^{1/8}=2$。若同时改变两参数，倍数相乘为 $4$。

</div>

<div data-mb-solution="shallow-ice-vialov-margin-exponent-proof" data-mb-for="shallow-ice-vialov-margin-exponent">

**练习 2.3 解。** $H^{8/3}=2(1-x^{4/3})\sim(8/3)(1-x)$，所以所求厚度比值趋于 $(8/3)^{3/8}$。通量 $q=x$ 在边缘趋于 $1$。若同时假设 $H\to0$ 且 $H'$ 保持有限，通量律 $q=-K H^{n+2}g_n(H')$ 的乘积将趋于零，与这里的正外流不相容。

</div>

<div data-mb-solution="shallow-ice-symmetric-balance-outflow-proof" data-mb-for="shallow-ice-symmetric-balance-outflow">

**练习 2.4 解。** 偶剖面使 $H'$ 为奇函数，通量 $q$ 也是奇函数，故 $q(L^-)=a_0L$、$q(-L^+)=-a_0L$。左边界的外向方向是 $-x$，左右两侧的向外通量各为 $a_0L$，净向外通量为 $2a_0L$。若两端无流出，则由厚度方程在 $[-L,L]$ 上积分得 $\frac{d}{dt}\int_{-L}^L H\,dx=\int_{-L}^L a_0\,dx=2a_0L$。

</div>

<div data-mb-solution="shallow-ice-divide-second-derivative-proof" data-mb-for="shallow-ice-divide-second-derivative">

**练习 2.5 解。** 令 $B_0=(a_0/K)^{1/n}$，$k=m-1$。由 $H'=-B_0x^{1/n}H^{-k}$ 得
$$
H''=-\frac{B_0}{n}x^{1/n-1}H^{-k}
     +B_0 k x^{1/n}H^{-k-1}H' .
$$
在分水岭附近 $H$ 趋于正值 $H_0$，$H'=O(x^{1/n})$，所以第二项为 $O(x^{2/n})$。若 $n=1$，第一项趋于 $-(a_0/K)H_0^{-3}$。若 $n>1$，第一项按 $-\frac{B_0}{n}H_0^{-k}x^{1/n-1}$ 趋于负无穷。原来的 $H'$ 按 $x^{1/n}$ 趋于零，与其变化率无界并不冲突。

</div>

## 第三章　非均匀收支与正厚度条件

<div data-mb-solution="shallow-ice-cubic-cumulative-flux-proof" data-mb-for="shallow-ice-cubic-cumulative-flux">

**练习 3.1 解。** 由一次积分得 $Q(x)=x^3$，因 $Q$ 非负，$f_3(Q(x))=x$。$m=8/3$，所以
$$
H(x)^{8/3}=\frac83\int_x^1 u\,du=\frac43(1-x^2).
$$
分水岭厚度为 $(4/3)^{3/8}$，边缘通量是 $Q(1)=1$。恒定源率 $a=1$ 同样给边缘通量一，但分水岭厚度是 $2^{3/8}$，大于本题。此处较靠边缘的积累分布使内部截面的通量更小。

</div>

<div data-mb-solution="shallow-ice-balanced-accumulation-ablation-proof" data-mb-for="shallow-ice-balanced-accumulation-ablation">

**练习 3.2 解。** 积分得 $Q=x-x^2$，故终端通量为零。$0<x<1$ 上 $Q>0$，所以每个从 $x<1$ 到边缘的尾积分严格正。直接算出
$$
H^4=4\int_x^1(u-u^2)\,du
=\tfrac23-2x^2+\tfrac43x^3
=\tfrac23(1-x)^2(1+2x).
$$
当 $x\uparrow1$，末项给 $H^4\sim2(1-x)^2$，故 $H\sim2^{1/4}(1-x)^{1/2}$。这里后半段虽有消融，但累计通量在整个开区间仍正。

</div>

<div data-mb-solution="shallow-ice-signed-flux-nonmonotone-profile-proof" data-mb-for="shallow-ice-signed-flux-nonmonotone-profile">

**练习 3.3 解。** $Q=-x+2x^2=x(2x-1)$，于是
$$
G=4\int_x^1(-u+2u^2)\,du
=\tfrac23+2x^2-\tfrac83x^3.
$$
$G'=-4Q$，故 $G$ 在 $(0,1/2)$ 严格上升，在 $(1/2,1)$ 严格下降。因为 $G(0)=2/3>0$ 且 $G(1)=0$，所以整个 $[0,1)$ 上都有 $G>0$。$H^4=G$，其最大值在 $x=1/2$，四次方为 $2/3+1/2-1/3=5/6$。在内半段，负通量使厚度从分水岭向外上升。

</div>

<div data-mb-solution="shallow-ice-positive-boundary-thickness-threshold-proof" data-mb-for="shallow-ice-positive-boundary-thickness-threshold">

**练习 3.4 解。** $Q=-3x+4x^2$，所以
$$
G(x)=H_L^4-\tfrac23+6x^2-\tfrac{16}3x^3.
$$
由于 $G'=-4Q$，$G$ 从 $0$ 到 $3/4$ 递增，再下降至 $G(1)=H_L^4$。端点中较小的是 $G(0)=H_L^4-2/3$，也是全区间最小值。严格正内部厚度要求分水岭也严格正，因此条件为 $H_L>(2/3)^{1/4}$。取 $H_L=1$，$H(0)=(1/3)^{1/4}$。

</div>

<div data-mb-solution="shallow-ice-general-margin-flux-power-proof" data-mb-for="shallow-ice-general-margin-flux-power">

**练习 3.5 解。** 在边缘内侧，$Q>0$，且 $f_n(Q(x))\sim c^{1/n}(L-x)^{j/n}$。故
$$
H^m\sim \frac{m(c/K)^{1/n}}{1+j/n}(L-x)^{1+j/n}.
$$
写 $\beta=(1+j/n)/m=(n+j)/(2(n+1))$、$B=[m(c/K)^{1/n}/(1+j/n)]^{1/m}$，便有 $H(x)\sim B(L-x)^\beta$。为求导数，不直接对渐近等式求导，使用精确通量关系 $H'=-K^{-1/n}H^{-(m-1)}f_n(Q)$。代入上面的主项，得到 $H'\sim-B\beta (L-x)^{\beta-1}$。边缘坡度极限有限当且仅当 $\beta\ge1$，即 $j\ge n+2$，等号时为有限负值，更大的 $j$ 给零坡度。

</div>
