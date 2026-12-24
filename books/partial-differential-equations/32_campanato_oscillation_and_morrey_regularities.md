# 第三十二章　每个小球上的平均起伏不大，能不能恢复点值

弱解只在几乎处处有意义。积分估计可以说某个小球里偏离平均的量很少，却没有一开始就告诉我们中心点该取什么值。关键是让这份起伏在每次把球半径折半时都按正幂下降：这样不仅能把不同大小的平均值接成一个极限，还能比较相邻两个中心。没有那个正幂时，每一步仍可能不大，但许多步加起来就足以让一个点附近的函数无界。

## 32.1 从球上的振荡控制到中心的连续代表

记 $f_B=\operatorname{avg}_B f=|B|^{-1}\int_B f$。设 $\Omega\subset\mathbb R^d$ 开，$1\le p<\infty$，$f\in L^p_{\rm loc}(\Omega)$。在所有 $\overline{B_r(x)}\subset\Omega$、$r\le r_0$ 上假设
$$
 \left(\operatorname{avg}_{B_r(x)}|f-f_{B_r(x)}|^p\right)^{1/p}
       \le M r^\alpha,\qquad \alpha>0.
 \tag{32.1}
$$
若用未除球体积的积分记法，这正是右端为常数乘 $r^{d+p\alpha}$ 的 Campanato 振荡条件。

**定理 32.1（Campanato 振荡的局部点态解释）。** (32.1) 给出唯一的连续代表 $f^*$，使每个闭包严格内含的球满足
$$
 |f^*(x)-f_{B_r(x)}|
 \le \frac{2^{d/p}}{1-2^{-\alpha}}M r^\alpha .
 \tag{32.2}
$$
若 $\rho=|x-y|>0$、$2\rho\le r_0$，且 $\overline{B_{2\rho}(x)}\subset\Omega$，则 $|f^*(x)-f^*(y)|\le C_{d,p,\alpha} M\rho^\alpha$。反之，若 $f^*$ 在所考察的球上统一满足 $\alpha$-Hölder 不等式，则 (32.1) 在这些球上成立。

**证明。** 关键一步是
$$
 |f_{B_{r/2}(x)}-f_{B_r(x)}|
 \le \left(\operatorname{avg}_{B_{r/2}(x)}|f-f_{B_r(x)}|^p\right)^{1/p}
 \le 2^{d/p}M r^\alpha.
$$
沿半径 $r, r/2, r/4,\ldots$ 求和是几何级数，得平均值极限及 (32.2)。任何中间半径都可与最近的二进尺度比较，二者大小比至多二，故同样得误差 $O(Mr^\alpha)$，说明这个极限与起始尺度无关。Lebesgue 微分定理保证极限在几乎处处等于原 $f$。

对两个中心，各取半径 $\rho$ 的小球，就都包含在 $B_{2\rho}(x)$ 中。各小球平均与大球平均之差，由 Hölder 不等式、体积比和 (32.1) 都至多为 $2^{d/p}M(2\rho)^\alpha$；再各自加上 (32.2) 即得点态比较。因此 $f^*$ 局部连续，两个连续代表若几乎处处相等则处处相等。反向只需以同一球内的 $|f^*(x)-f^*(y)|\le C(2r)^\alpha$ 控制平均。$\square$

这个证明只比较严格内含于 $\Omega$ 的球，因而不自动给边界外的 Hölder 延拓。系数中的 $(1-2^{-\alpha})^{-1}$ 也明确指出：$\alpha\downarrow0$ 时，该求和方法不会凭空给出临界端点的点值控制。原始背景可查 [Campanato 的 Hölder 类论文](https://numdam.org/item/ASNSP_1963_3_17_1-2_175_0/)。

## 32.2 一阶弱导数怎样落到这个判据里

设 $p>d$、$f\in W^{1,p}(\Omega)$。球上的 [Poincaré 不等式](09_sobolev_and_poincare_inequalities.md)给
$$
 \left(\operatorname{avg}_{B_r}|f-f_{B_r}|^p\right)^{1/p}
   \le C r\left(\operatorname{avg}_{B_r}|\nabla f|^p\right)^{1/p}
   \le C r^{1-d/p}\|\nabla f\|_{L^p(\Omega)} .
 \tag{32.3}
$$
因此 $f$ 有局部 $C^{0,1-d/p}$ 的代表。这个推论在每个内部紧集上也可只用一个包含其邻域的局部 Sobolev 范数。在凸球的半径固定分数内，两点足够靠近便可直接用上面的大球；较远两点可沿线段分成有限个短段，得到整个小球上的 Hölder 估计。若跨到一般区域的边界，仍需额外的几何或延拓假设。

在 (32.1) 的 $\alpha=0$ 端点，考虑 $\Omega=B_1(0)$ 上的 $f(x)=\log|x|$。若 $|x_0|\ge 2r$，球上的梯度至多 $1/(|x_0|-r)$，振荡统一有界。若 $|x_0|<2r$，改用常数 $\log r$，缩放得到位于 $B_3(0)$ 中的单位球；$\int_{B_3}|\log |y||^p\,\mathrm dy$ 有限，于是相对于这个常数的 $p$ 次平均统一有界。相对于实际平均只多至多一个因子二。该函数仍在零点附近无界，说明端点绝不能把 $\alpha=0$ 直接代入 (32.2)。

## 32.3 哪种振荡是必须先减掉的

(32.1) 先减局部常数，因此它只看到函数本身跨尺度的变化。若取 $\alpha>1$，在任一小球上把线段等分为 $m$ 段，点态估计的总变化至多 $C|x-y|^\alpha m^{1-\alpha}$，趋零；在连通域上函数只可能是常数。要说明非恒函数的一阶导数连续，应该转而研究梯度的平均振荡，或在函数层面先扣掉局部仿射项，而不是硬把 (32.1) 的幂次提高过一。[下一章](33_newtonian_gradient_modulus_and_dini_hessian.md)从 Newton 核看梯度及 Hessian 的两个不同正则尺度。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　幂函数在原点的振荡能下降多快。** 对 $f(x)=|x|^\beta$、$0<\beta<1$，计算 $f_{B_r(0)}$，并证明其 $p$ 次归一振荡恰等于一个正的常数乘 $r^\beta$；因此条件 (32.1) 在这些球上不能用 $\alpha>\beta$ 替换。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　小球并不需要同心。** 设一个球 $B$ 包含两个球 $B_1,B_2$，且 $|B_i|\ge\theta |B|$。证明 $|f_{B_1}-f_{B_2}|\le 2\theta^{-1/p}(\operatorname{avg}_B |f-f_B|^p)^{1/p}$，并说明这一步如何用于两个不同中心。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　对数的中心球平均每次折半差多少。** 求 $(\log|x|)_{B_r(0)}$，证明减去这个平均后的归一 $L^p$ 振荡不随半径变，并算出每次缩为 $r/2$ 时的平均差。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　仿射函数正好碰到指数一的边界。** 对 $f(x)=a+\xi\cdot x$，直接求任意内含球上的归一 $L^2$ 振荡。若 $\xi\ne0$，说明为什么 $\alpha=1$ 可行而更大的 $\alpha$ 不可行。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　临界 Sobolev 指数为什么不能保点值。** 对 $d\ge2$，在 $B_1(0)$ 取 $f(x)=\log\log(e^2/|x|)$。检查 $f,\nabla f\in L^d$，说明原点不妨碍该梯度成为弱导数，并证明它没有局部有界的代表。

</div>
