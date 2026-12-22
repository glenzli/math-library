# 第七章　壁面不漏水，为什么还没有说完边界条件

在固定的杯壁上，只说水不能穿过杯壁，便知道到达壁面的速度没有法向分量。可是沿着壁面流动，究竟会被完全拦住、毫无摩擦地滑过，还是交出一部分动能？这三种答案与同一个内部速度方程相容。要分清它们，需要跟踪壁面施给流体的切向力，以及这股力对流体做的功。

## 7.1 流体动能的边界项

设 $\Omega$ 是固定的光滑有界区域，或者在某些坐标上周期而在其余方向有壁的区域（周期对边的边界积分相消）。常密度 $\rho_0>0$、动力黏度 $\mu>0$，令 $(\mathbf u,p)$ 足够光滑到边界并满足（6.4）及 $\operatorname{div}\mathbf u=0$；壁面满足**不穿透** $\mathbf u\cdot\mathbf n=0$，其中 $\mathbf n$ 为流体区域的外法向。定义切向分量 $\mathbf v_{\rm tan}=\mathbf v-(\mathbf v\cdot\mathbf n)\mathbf n$，动能 $E(t)=\frac{\rho_0}{2}\int_\Omega|\mathbf u|^2\,dx$。

**定理 7.1（有壁区域的动能恒等式）。** 在上述条件下，
$$
\frac{dE}{dt}+2\mu\int_\Omega|D(\mathbf u)|^2\,dx
=\int_\Omega\mathbf f\cdot\mathbf u\,dx
 +\int_{\partial\Omega}\mathbf u_{\rm tan}\cdot(2\mu D(\mathbf u)\mathbf n)_{\rm tan}\,dS .
\tag{7.1}
$$

**证明。** 用 $\mathbf u$ 点乘第六章的应力形式动量方程再积分。时间导数得到 $E'$。输运项是 $\rho_0\int_\Omega\mathbf u\cdot\nabla(|\mathbf u|^2/2)$，由无散可写成边界通量；不穿透使该通量为零。对 $\operatorname{div}\sigma$ 分部积分得到 $\int_{\partial\Omega}\mathbf u\cdot\sigma\mathbf n-\int_\Omega\sigma:\nabla\mathbf u$。纯压力部分在体内为 $-p\operatorname{div}\mathbf u=0$，在壁面为 $-p\,\mathbf u\cdot\mathbf n=0$。因为对称矩阵与反对称矩阵的 Frobenius 配对为零，$2\mu D(\mathbf u):\nabla\mathbf u=2\mu|D(\mathbf u)|^2$。剩下的边界项只取切向速度和切向牵引力，就是式（7.1）。

壁面没有质量通量，并不意味着没有机械功率。只有把切向条件代进去，最后一项的符号才确定。

## 7.2 三种固定壁面条件的不同

下面的每种条件都要同时加上不穿透。对**固定不动的壁面**，三种常见的理想模型是：

- **无滑移：** $\mathbf u_{\rm tan}=0$；连同不穿透即 $\mathbf u=0$。壁面功率项为零，但壁面切向力未必为零。
- **自由滑移：** $(2\mu D(\mathbf u)\mathbf n)_{\rm tan}=0$。壁面功率项为零，但壁面切向速度未必为零。
- **Navier 滑移：** $(2\mu D(\mathbf u)\mathbf n)_{\rm tan}=-\kappa\mathbf u_{\rm tan}$，摩擦系数 $\kappa\ge0$。此时流体边界的能量支出为 $\int_{\partial\Omega}\kappa|\mathbf u_{\rm tan}|^2\,dS$，其前面的负号来自力与滑移速度相反。$\kappa=0$ 就是自由滑移；无滑移直接指定的是速度，不是有限的 $\kappa$。

**命题 7.2（无滑移时的无体力衰减）。** 若 $\mathbf u=0$ 于全部壁面，且 $\Omega$ 有适用于零壁面迹向量场的 Poincaré 不等式 $\|\mathbf u\|_2\le C_P\|\nabla\mathbf u\|_2$，则在 $\mathbf f=0$ 时
$$
E(t)\le E(t_0)\exp\!\left(-\frac{2\mu(t-t_0)}{\rho_0 C_P^2}\right)\qquad(t\ge t_0).
$$

**证明。** 法向与切向速度都零时，分部积分（周期方向的项相消）给
$$
\int_\Omega\sum_{i,j}\partial_j u_i\,\partial_i u_j\,dx
=-\int_\Omega\sum_i u_i\,\partial_i\operatorname{div}\mathbf u\,dx=0 .
$$
展开 $2|D(\mathbf u)|^2$ 可知 $2\int_\Omega|D(\mathbf u)|^2\,dx=\int_\Omega|\nabla\mathbf u|^2\,dx$。用（7.1）及 Poincaré 界便有 $E'\le -2\mu E/(\rho_0 C_P^2)$，乘相应指数并积分得结论。对一般切向非零的场不能省略前面分部积分的边界项；例如圆盘中的刚体转动不穿透壁面且 $D=0$，却有 $\nabla\mathbf u\ne0$。对这类自由滑移壁面，原来的 $D$ 形式才直接反映耗散。

## 7.3 两块平板之间，滑移让流量增加多少

**例题 7.3（同一体力、两种壁面流量）。** 令区域在 $x$ 上周期、在 $0<y<H$ 有上下平板。流体内部取稳态剪切 $\mathbf u=(w(y),0)$、常压力和均匀体力 $\mathbf f=(G,0)$（单位体积力）。则 $\operatorname{div}\mathbf u=0$、$\mathrm D_t\mathbf u=0$，方程简化为 $\mu w''=-G$。固定板上若都取无滑移，解为 $w_0(y)=G y(H-y)/(2\mu)$。

若两壁均取同一 $\kappa>0$ 的 Navier 滑移，取下壁外法向 $-\mathbf e_y$ 与上壁外法向 $\mathbf e_y$，就得到
$$
\mu w'(0)=\kappa w(0),\qquad
-\mu w'(H)=\kappa w(H).
\tag{7.2}
$$
因此
$$
w(y)=\frac{G}{2\mu}y(H-y)+\frac{GH}{2\kappa},\qquad
\mathcal Q=\int_0^H w(y)\,dy=\frac{GH^3}{12\mu}+\frac{GH^2}{2\kappa}.
\tag{7.3}
$$
这里 $\mathcal Q$ 是垂直于该二维截面的每单位深度的有向流量。式（7.3）可直接代回两边条件核对。若有两个这样的剪切解，它们的差 $z$ 满足 $\mu z''=0$ 和齐次的（7.2）。乘以 $z$、积分后有 $\mu\int_0^H|z'|^2\,dy+\kappa(z(0)^2+z(H)^2)=0$，所以 $z=0$。这一唯一性只针对选定的剪切流类。

滑移在这里给整个抛物线补了一个常量，并没有改变 $w'$。把 $\ell_s=\mu/\kappa$ 记作平板上的滑移长度，则流量为无滑移值乘上 $1+6\ell_s/H$。当 $\kappa$ 变大，常量趋零。反过来若 $G\ne0$，不能直接把 $\kappa$ 设为零后仍求同样的稳态：两边要求 $w'=0$，但 $\mu(w'(H)-w'(0))=-GH$。此时沿板方向的体力失去了原来在壁面上的平衡项；这不是内部黏度变成了零。关于 Navier 切向律与滑移长度的广义表述，可参阅 [《Flow》期刊的原始论文，第 2 节](https://www.cambridge.org/core/journals/flow/article/firstorder-analysis-of-slip-flow-for-micro-and-nanoscale-applications/490BD4648720180653EFF9F1733CD513)。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　取周期长度为 $L$、间距为 $H$ 的两平板，下板静止，上板沿 $x$ 轴以速度 $U$ 移动（几何位置仍固定），液体在每一块板上都与板无相对滑移。无体力、压力取常数时，求稳态剪切流，并核对上板输入的功率等于体内耗散。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　把例题 7.3 的上、下板改为不同的正摩擦系数 $\kappa_H,\kappa_0$，定义对应的滑移长度 $\ell_H,\ell_0$。设 $G>0$，求 $w(y)$ 及最高流速所在的高度。保持上板条件不变、增大下板滑移长度时，这个位置会向哪里移？

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　对例题 7.3 的相同摩擦系数情形，取 $x$ 的周期长度为 $L$。分别算出（7.1）中的体力输入、体内耗散和两壁的总耗散，并验证稳态下第一项等于后两项之和。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　半径为 $R$ 的二维圆盘中取 $\mathbf u(x,y)=\omega(-y,x)$，其中 $\omega\ne0$ 为常数。证明它在无体力时可以满足自由滑移的稳态方程，求合适的压力与动能。这个例子能否同时满足无滑移？

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　在命题 7.2 的无滑移条件下加回体力，记 $F(t)=\|\mathbf f(t)\|_2$。用 Young 不等式将输入项拆成一半黏性耗散和一个只含 $F(t)$ 的项，写出 $E(t)$ 的积分上界。

</div>
