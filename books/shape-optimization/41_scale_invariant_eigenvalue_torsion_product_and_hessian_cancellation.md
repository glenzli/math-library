# 第四十一章　把最低特征值乘上扭转刚度的平方根，高频的二阶罚分为什么几乎相消

首 Dirichlet 特征值和扭转刚度在圆盘附近对高频边界波纹的响应，都具有与频率成一次量级的二阶权重。然而前者随非平移形变增大，后者减少。若将两者组成一个恰好消除尺寸尺度的泛函，它们的领先高频代价会相互抵消。相消以后是否还剩严格正的代价、能量采用什么边界范数，不能由两个单独的极值定理猜测。我们将直接用上一章的谱乘子和先前的扭转二阶式推导这一组合泛函的精确 Hessian。

## 41.1 一个尺度不变的组合泛函

令 $\Omega\subset\mathbb R^2$ 为有界光滑域，第一 Dirichlet 特征值记 $\lambda_1(\Omega)$，扭转刚度定义为 $T(\Omega)=\int_\Omega v$，其中 $-\Delta v=1,v|_{\partial\Omega}=0$。对于尺度 $a>0$，方程换元给

$$
\lambda_1(a\Omega)=a^{-2}\lambda_1(\Omega),\qquad
T(a\Omega)=a^4T(\Omega).
$$

因此组合

$$
\mathcal F(\Omega)=\lambda_1(\Omega)\sqrt{T(\Omega)}
\tag{41.1}
$$

在二维不依赖整体缩放。这是谱值与扭转刚度之间的一个尺度不变组合（Kohler–Jobin 型泛函）；我们在本章证明圆盘附近的约束二阶性质，而不借用或宣称已证明其一般全局最优定理。

仍取单位圆盘 $B$，记 $\lambda=j^2,T_0=\pi/8,\mathcal F_0=\lambda\sqrt{\pi/8}$。沿 $r_t=1+t\rho+t^2\kappa/2+O(t^3)$ 的等面积二阶变形，第一谱值与扭转刚度的一阶导数均为零。由[第二十一章的调和校正](21_torsion_disk_second_variation_and_fourier_modes.md)，扭转刚度二阶式为

$$
T''_0=-\frac12\sum_{m\ge1}(m-1)\int_0^{2\pi}\rho_m^2\,d\theta .
\tag{41.2}
$$

第二十一章首先针对三角多项式速度给出，若速度为一般光滑周期函数，可以通过相同的固定域椭圆微分论证、调和 Dirichlet-to-Neumann Fourier 分解得到：二阶边界速度的均值仍由面积关系消去，调和校正的法向导数乘子为 $m$，且光滑速度保证换求和积分合法。因此 (41.2) 对此处的光滑路径也成立。

## 41.2 两种频率代价的精确差

由[上一章](40_dirichlet_disk_constrained_hessian_and_bessel_multipliers.md) (40.7) 与 $\beta^2=\lambda/\pi$，

$$
\frac{\lambda''_0}{\lambda}=\frac2\pi\sum_{m\ge1}(1+\tau_m)\int\rho_m^2,
\qquad \tau_m=jJ_m'(j)/J_m(j).
$$

又由 (41.2)，

$$
\frac{T''_0}{T_0}=-\frac4\pi\sum_{m\ge1}(m-1)\int\rho_m^2.
$$

对 (41.1) 作二次微分，由所有一阶导数为零，

$$
\boxed{\frac{\mathcal F''_0}{\mathcal F_0}
=\frac2\pi\sum_{m\ge1}(2+\tau_m-m)\int_0^{2\pi}\rho_m^2\,d\theta.}
\tag{41.3}
$$

利用 Bessel 导数恒等式 $zJ_m'(z)=mJ_m(z)-zJ_{m+1}(z)$，令

$$
\xi_m=\frac{jJ_{m+1}(j)}{J_m(j)},\qquad
2+\tau_m-m=2-\xi_m.
\tag{41.4}
$$

我们已知 $J_m(j)>0$ 对每个 $m\ge1$，所以 $\xi_m>0$。对 $m=1$，用递推 $J_2(j)=2J_1(j)/j-J_0(j)$，由于 $J_0(j)=0$，得到 $\xi_1=2$。因此平移模仍为零（同时也由两个几何泛函的平移不变性保证）。但要证明所有 $m\ge2$ 模的严格正性，单知道 $\tau_m>\tau_1$ 不够，因为乘子中还减了 $m$，需要对 Bessel 比值作更锋利的比较。

## 41.3 用径向对数导数证明比值严格递减

仍用 $f_m(r)=J_m(jr)/J_m(j)$，记 $g_m(r)=r^{-m}f_m(r)$，将第 $m$ 角向的自然消失阶抽掉。它在 $(0,1]$ 正、在 $r=0$ 有正光滑极限，由 Bessel 方程得到

$$
g_m''+\frac{2m+1}{r}g_m'+j^2g_m=0,\qquad g_m(1)=1,
$$

即 $(r^{2m+1}g_m')'=-j^2r^{2m+1}g_m$。由于 $g_m$ 在中心的导数为 $O(r)$，积分给

$$
g_m'(r)=-j^2r^{-2m-1}\int_0^r t^{2m+1}g_m(t)\,dt<0
\qquad(0<r\le1).
$$

定义正的对数斜率 $z_m(r)=-r g_m'(r)/g_m(r)$。其初值渐近由 Bessel 级数（或在上述微分方程做幂级数展开估计）得到

$$
z_m(r)=\frac{j^2}{2m+2}\,r^2+O(r^4)\qquad(r\downarrow0).
\tag{41.5}
$$

求导并用 $g_m$ 方程消去二阶导数，得 Riccati 方程

$$
r z_m'=z_m^2-2m z_m+j^2 r^2 .
\tag{41.6}
$$

对 $m'>m$，(41.5) 说明在充分小正半径处 $z_{m'}<z_m$。若存在第一次接触 $r_0\in(0,1]$，两者共同值 $z>0$，则由 (41.6)，

$$
r_0(z_{m'}'-z_m')(r_0)=-2(m'-m)z<0.
$$

然而两者差此前为负而首次到达零，左导数必非负，矛盾。所以在整个 $(0,1]$ 上 $z_{m'}<z_m$。边界处 $g_m(1)=1,\ g_m'(1)=\tau_m-m$，故

$$
z_m(1)=m-\tau_m=\xi_m .
$$

综上，

$$
\boxed{2=\xi_1>\xi_2>\xi_3>\cdots>0.}
\tag{41.7}
$$

因此 (41.3) 对每个非平移角频率的乘子 $2-\xi_m$ 严格正，并随 $m$ 递增。

## 41.4 高阶频率的精确相消及 L² 权重

上一章径向能量比较已经给出在 $m>j$ 时 $\tau_m\ge\sqrt{m^2-\lambda}$，所以

$$
0<\xi_m=m-\tau_m\le m-\sqrt{m^2-\lambda}
=\frac{\lambda}{m+\sqrt{m^2-\lambda}}
=O(m^{-1}).
$$

这说明 $2-\xi_m\to2$。还可明确最小的非平移权重：由递推 $J_2(j)=2J_1(j)/j$，得 $J_3(j)=4J_2(j)/j-J_1(j)$，因此 $\xi_2=4-j^2/2$，从而 $2-\xi_2=j^2/2-2>0$（正性已经由 (41.7) 证明，不必先用 $j$ 的数值近似）。

若速度无常数模和一阶平移模，则 (41.3) 与 (41.7) 给双边界

$$
\boxed{\frac{j^2-4}{\pi}\int_0^{2\pi}\rho^2
\le\frac{\mathcal F''_0}{\mathcal F_0}
\le\frac4\pi\int_0^{2\pi}\rho^2.}
\tag{41.8}
$$

左侧等号在纯二阶模取得；右侧对非零速度是严格不等（所有 $\xi_m>0$），但常数四除以 $\pi$ 是最优的统一上界，因为纯频率 $m$ 趋无穷时可任意接近。

相比之下，单独的 $\lambda_1$ 之 Hessian 与扭转刚度负 Hessian，都在排除对称模以后控制 $H^{1/2}$ 范数平方，因为它们的 Fourier 权分别类似 $m+1$、$m-1$。在这个组合泛函里，领先的一次频率项精确相消：

$$
(1+\tau_m)-(m-1)=2-\xi_m\longrightarrow2 .
$$

结果只控制 $L^2$ 范数平方，不再控制任何严格正指数的 Sobolev 半阶导数。这不意味着组合泛函在圆盘附近失去二阶正性，而是说它的 Hessian 所能控制的自然边界范数变弱了。若希望证明有限变形下的局部定量极值，必须另外控制二阶余项相对于这一较弱范数的大小，尤其不能把两个单独泛函较强的二阶罚分直接拿来作为组合泛函的下界。

## 41.5 缩放、平移与真实的低频形变

因为 $\mathcal F$ 对整体缩放严格不变，即便不限制面积，圆盘的一阶常数速度也是严格零方向；由于在圆盘对非零均值速度的一阶导数也由缩放和线性性分解为零，圆盘实际上对任意光滑形变都是这个泛函的一阶驻点。二阶计算时，可以在每条给定形变上作全局缩放，将面积精确固定而不改动 $\mathcal F$。例如速度 $\rho=\bar\rho+\rho_0$，归一化后的一阶速度是 $\rho_0$，其均值零。故对任意路径都可用 (41.3) 处理去均值的速度，得到常数模和两个平移模为二阶核。

取真正的等面积椭圆形变，轴长为 $a=e^t,b=e^{-t}$，其一阶极径速度为 $\rho=\cos2\theta$。由 (41.3) 有 $\mathcal F''_0/\mathcal F_0=2(2-\xi_2)=j^2-4$，即展开

$$
\frac{\mathcal F(\Omega_t)}{\mathcal F_0}=1+\frac{j^2-4}{2}t^2+o(t^2).
$$

这个值在无均值、无平移且 $\int\rho^2=\pi$ 的所有一阶速度中恰达到 Hessian 的最小值。它描述圆盘最容易产生二阶起伏的真实方向，而不是说椭圆在所有有限远的形变中一定给出全局最小亏量。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 在 $\mathbb R^d$ 中，首 Dirichlet 特征值缩放为 $a^{-2}$，而扭转刚度缩放为 $a^{d+2}$。求使积 $\lambda_1 T^\gamma$ 尺度不变的 $\gamma$，并核对本文二维的取值。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 取 $\rho=\cos m\theta$（$m\ge2$），求 $\mathcal F''_0/\mathcal F_0$。说明当 $m\to\infty$ 该值是多少，并与 $\lambda''_0/\lambda$ 的高频增长相比较。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 由 $g_m$ 的径向微分方程直接推导 (41.6) 的 Riccati 形式，并说明严格比较中为什么需要 $z_m(r)>0$。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 取速度 $\rho=\cos2\theta+\sin3\theta$，给出组合 Hessian 的表达式。若固定 $\int\rho^2$ 后将速度改成纯二阶模，说明 Hessian 变大、变小还是相等。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 对 $\rho=\cos(m\theta)$，证明组合 Hessian 不可能统一控制任意正阶周期 Sobolev 范数的平方（即使已去掉均值和平移）。说明这并不与 (41.8) 的严格正性矛盾。

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)
