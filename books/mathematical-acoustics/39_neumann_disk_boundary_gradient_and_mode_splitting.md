# 第三十九章　刚性墙只往外移，为什么某个音反而升高

上一章的定压壁有一个可靠的方向：墙全往外移，同一组固有值的一阶斜率都不会为正。把墙换成刚性壁，场在墙上不必消失；恰恰是在有些振型沿墙面变化最快的地方，往外移一小片墙能够提高该振型的能量与质量之比。本章把圆形硬壁声腔的频移分成平均扩张和振型分裂两项，算出它与定压壁相同和不同的部分，并指出在总面积严格不变时还剩下什么。

## 39.1　墙面上有两种相反的贡献

用与上一章相同的光滑有界域、关于 $t$ 解析的光滑形变 $\Phi_t$ 以及法向速度 $h$，现在解的是刚性壁问题
$$
 -\Delta u=\lambda u,\qquad \partial_\nu u|_{\partial\Omega}=0 .
$$
仍只比较从一个孤立谱簇分出的分支。记 $\nabla_\tau u$ 为沿边界的切向梯度，在平面里等于弧长导数乘单位切向量。

**命题 39.1（Neumann 形变矩阵）。** 若 $u_i$ 是原本征空间的 $L^2$ 正交归一基，则一阶斜率为
$$
 Q_{ij}=\int_{\partial\Omega}
          h\,\big(\nabla_\tau u_i\cdot\nabla_\tau u_j-\lambda u_i u_j\big)\,dS
 \tag{39.1}
$$
的本征值。

**证明。** Neumann 弱方程同样由原域和变域上的能量形式严格给出，只是试验空间为 $H^1$ 而非 $H^1_0$。上一章引理 38.1 因而适用。将能量与质量在固定域上求导后仍是 (38.3)，仍等于 (38.4) 的散度。取 (38.4) 的边界法向通量，最后两项因 $\partial_\nu u_i=\partial_\nu u_j=0$ 同时消失；第一项的梯度皆为切向，且墙上场值不必为零。这给 (39.1)。$\square$

若 $\Omega$ 连通，常数零模一直是精确的 $\lambda=0$，不参与换算成正频率的导数。在其他模态上，(39.1) 有减去质量的项，也有非负的切向梯度平方项；因此仅知道 $h$ 的正负还不够。单纯照搬定压壁的面积直觉会丢掉后面这一项。

## 39.2　相同谐波决定方向，切向梯度放大分裂

令 $z=kR>0$ 为 $J_m'$ 的根，$\lambda=k^2$，$m\ge1$；假定本征空间恰为这一角向族的二维空间。缩写 $\alpha=m^2/R^2$。由能量不等式或归一化公式，$\lambda>\alpha$。仍以 $\bar h,h_c,h_s$ 分别记平均位移以及对 $\cos 2m\theta$、$\sin2m\theta$ 的 Fourier 系数，定义
$$
 H=\begin{pmatrix}h_c&h_s\\h_s&-h_c\end{pmatrix},
 \qquad \rho=\sqrt{h_c^2+h_s^2}.
$$

**定理 39.2（圆盘刚壁的重频分裂）。** 按 $\cos m\theta$、$\sin m\theta$ 的顺序选归一化基时，形变矩阵为
$$
 Q=-\frac{2\lambda\bar h}{R}I-\frac{\lambda}{R}
             \frac{\lambda+\alpha}{\lambda-\alpha}\,H .
 \tag{39.2}
$$
因此两个 $\lambda$ 斜率的中心是 $-2\lambda\bar h/R$，它们相差
$$
 \frac{2\lambda\rho}{R}\frac{\lambda+\alpha}{\lambda-\alpha}.
 \tag{39.3}
$$

**证明。** 在墙上写 $f=(\cos m\theta,\sin m\theta)^\top$ 以及 $g=(-\sin m\theta,\cos m\theta)^\top$。相应一对归一化振型的墙面值是 $C J_m(z)f$，切向导数则是 $C J_m(z)(m/R)g$，其中 $C=(\pi I_m)^{-1/2}$。因 $J_m'(z)=0$，第三十六章给
$$
 I_m=\frac{R^2}{2}\left(1-\frac{\alpha}{\lambda}\right)J_m(z)^2 .
$$
利用 $dS=R\,d\theta$，代入 (39.1)，再用
$$
 \frac1\pi\int_0^{2\pi}h\,ff^\top\,d\theta=\bar h I+\tfrac12H,\qquad
 \frac1\pi\int_0^{2\pi}h\,gg^\top\,d\theta=\bar h I-\tfrac12H
$$
得到
$Q= R J_m(z)^2 I_m^{-1}\big[(\alpha-\lambda)\bar h I-(\alpha+\lambda)H/2\big]$，化简即 (39.2)。$H$ 的谱为 $\pm\rho$，从而得到 (39.3)。$\square$

与定压壁一样，只有平均位移和第 $2m$ 次谐波进入一阶，振型方向也由同一矩阵 $H$ 决定。但把斜率差除以各自未扰动的 $\lambda$ 比较，刚壁多了倍数 $(\lambda+\alpha)/(\lambda-\alpha)>1$；这不是说两种墙的原始 $\lambda$ 相同。若关心听到的角频率，还要把每个 $\lambda$ 斜率乘 $c_s/(2\sqrt{\lambda})$。同一角指数上，若径向根很大，倍数趋近于 $1$；当角向变化贡献占 $\lambda$ 的份额较大时，差异就更明显。

## 39.3　固定面积也能分裂，扩张也能升高

圆盘上的极径扰动 $r(\theta)=R+th(\theta)$ 满足
$$
 |\Omega_t|=\pi R^2+2\pi R t\,\bar h+\frac{t^2}{2}\int_0^{2\pi}h(\theta)^2\,d\theta .
$$
若 $\bar h=0$，再把变形后的域整体乘以 $\sqrt{\pi R^2/|\Omega_t|}$，可严格保持原面积而不改初速度。只要 $\rho>0$，(39.2) 就给一正一负两条斜率。例如 $h=d\cos 2m\theta$ 保留两条互相错开 $\pi/(2m)$ 的驻波方向，后一整体缩放不改变两者的一阶分裂。反之，形变径向速度的均值为零并不能保证分裂；若第 $2m$ 次成分也为零，整个一阶矩阵为零。

还可构造真正向外扩张的例子。选归一化振型 $u\propto J_m(kr)\sin(m\theta)$，在墙面的 $\theta=0$ 处它的值为零但切向导数非零。取不恒零的 $h\ge0$，仅支撑在该点附近梯度平方严格大于 $\lambda u^2$ 的小弧，(39.1) 在这一方向为正。对 $t>0$，扩张后的域确实包含原圆盘，却至少有一个从该谱簇分出的值上升。因为矩阵迹是 $-4\lambda\bar h/R<0$，另一条同时下移。Neumann 频率不能像 Dirichlet 频率那样仅凭域包含关系判断，这是一个可通过短推导看见的反例。

## 习题

<div data-mb-exercise="ch39-ex01">

**39.1　刚性壁不是场值为零。** 从上一章的通量向量 (38.4) 恢复刚壁公式，并检验正则圆盘上的常数零模为何不会因光滑形变出现频移。

</div>

<div data-mb-exercise="ch39-ex02">

**39.2　径向简单模态没有角向伙伴。** 考虑正的、恰为单重的 $m=0$ Neumann 圆盘模态。由径向范数和 (39.1) 求它在任意 $h$ 下的斜率，核对整圈等距外移的精确公式。

</div>

<div data-mb-exercise="ch39-ex03">

**39.3　一种非负形变何时使较高分支升频。** 对 $m\ge1$ 的二重族，取 $h=d(1+\cos2m\theta)$，$d>0$。求两个斜率，证明较大的斜率为正当且仅当 $\lambda<3\alpha$。定压壁会否得到同样的结论？

</div>

<div data-mb-exercise="ch39-ex04">

**39.4　保持面积与保持谱是两回事。** 取 $h=d\sin2m\theta$。为极径扰动乘上一个保持面积的因子，求其二阶系数；并写出正声速下两条角频率的一阶差。若换成 $h=d\sin((2m+1)\theta)$，一阶结果如何？

</div>

<div data-mb-exercise="ch39-ex05">

**39.5　不用特定 Bessel 根制造扩张反例。** 对任意满足二重假设的 $m\ge1$ 谱簇，严格说明应如何选一块非负光滑墙面扰动，使两个斜率异号。说明这个证明为什么不要求 $\lambda<3\alpha$。

</div>

[查看习题解答](SOLUTIONS.md#第三十九章)
