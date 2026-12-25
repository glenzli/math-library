# 第三十七章　不可压流搬动涡量时，为什么环流和螺旋度能保持

把一根随流体移动的小闭环一直带着走，它的形状虽然变了，理想流体的环流并不因此改变。对整个封闭区域积分，还能看出螺旋度在无黏模型下保持。但这两条陈述依赖的是不同的积分方式：一条沿移动曲线，另一条对体积积分并处理边界。用同一条一形式方程可以同时推导，也可以看清加上黏性后，螺旋度为什么不再像动能那样一定沿一个方向变化。

## 37.1　从 Euler 方程到随流搬运

先在标准平坦三环面，或带光滑固定边界的 Euclidean 三维区域中，取一条已存在的光滑不可压 Euler 解：
$$
   \partial_tu+(u\cdot\nabla)u=-\nabla p,\qquad \nabla\cdot u=0 .
$$
若有边界，假设 $u$ 与边界相切。令速度一形式 $\alpha=u\cdot dx$、涡量二形式 $\beta=d\alpha$，再记 $B=p-|u|^2/2$。Lie 导数的坐标公式给
$$
       (\partial_t+\mathcal L_u)\alpha=-dB,\qquad
       (\partial_t+\mathcal L_u)\beta=0 .
\tag{37.1}
$$
事实上 $(\mathcal L_u\alpha)_i=u^j\partial_j u_i+u_j\partial_i u^j$，第二项是 $\partial_i(|u|^2/2)$；然后用 $d$ 与 Lie 导数可交换以及 $d^2=0$ 得第二式。

记 $\Phi_t$ 为速度场在所考察时段内的流映射。$\frac d{dt}\Phi_t^*\beta(t)=\Phi_t^*((\partial_t+\mathcal L_u)\beta)=0$，所以涡量二形式被流原样搬运，亦即它在随流曲面上的通量不变。对一形式，
$$
             \frac d{dt}\Phi_t^*\alpha(t)=-d(\Phi_t^*B(t)).
\tag{37.2}
$$
给定任意闭曲线 $\Gamma_0$，在它上面把 (37.2) 积分，右端闭曲线上的恰当形式积分为零。这就是 Kelvin 环流恒等式：$\int_{\Phi_t(\Gamma_0)}\alpha(t)$ 保持不变。它不是说在空间里固定不动的一条测试曲线上做积分总会不变。

## 37.2　体积积分的边界通量

由 $\beta$ 闭、(37.1) 与外积乘积规则，
$$
      (\partial_t+\mathcal L_u)(\alpha\wedge\beta)
                   =-dB\wedge\beta=-d(B\beta).
\tag{37.3}
$$

**定理 37.1（无黏螺旋度平衡）。** 在闭流形上的上述情形，$\mathcal H(t)=\int_M\alpha\wedge\beta$ 保持不变。若有固定边界且 $u$ 相切，则
$$
                   \frac d{dt}\mathcal H(t)=-\int_{\partial M}\iota^*(B\beta).
\tag{37.4}
$$
尤其当涡量二形式的边界拉回为零时，螺旋度仍保持。

**证明。** 对三形式 $\alpha\wedge\beta$，其外导数因维数为三而为零，Cartan 公式将其 Lie 导数写成 $d(\iota_u(\alpha\wedge\beta))$。闭空间上此项积分消失；当 $u$ 相切时，其二形式在边界上的拉回也为零，因为用三形式代入三个都与二维边界相切的向量必为零。于是将 (37.3) 积分并用 Stokes，就得 (37.4)。$\square$

若一开始 $\iota^*\beta=0$ 且 $u$ 与固定边界相切，第二条输运式保证边界拉回始终为零，因为 $\Phi_t$ 将边界映回自身。单有速度切边界只消去三形式的对流边界项，不自动使 (37.4) 右侧为零。

## 37.3　周期域里的黏性修正不保证一个符号

在平坦三环面上加入常黏性 $\nu\ge0$，即右侧另加 $\nu\Delta u$。仍假设解光滑。令 $\omega=\nabla\times u$，由周期分部积分可把旋度从内积一边移到另一边；再利用 $\nabla\cdot u=0$ 给 $\Delta u=-\nabla\times\omega$，则
$$
    \frac d{dt}\int u\cdot\omega\,dx
           =-2\nu\int \omega\cdot(\nabla\times\omega)\,dx .
\tag{37.5}
$$
具体地，时间微分的两个项用旋度的对称积分化为 $2\int(\partial_tu)\cdot\omega$。非黏部分使用 $(u\cdot\nabla)u=\nabla(|u|^2/2)-u\times\omega$：叉积与 $\omega$ 正交，梯度项因 $\nabla\cdot\omega=0$ 且周期而积分为零。黏性项按上述向量恒等式写成 (37.5)。右侧不是一个范数平方，可以为正、为负或为零。这与动能的黏性耗散不同。

## 习题

<div data-mb-exercise="ch37-ex01">

**37.1　把速度的输运改写成一形式。** 直接从 Euclidean 坐标的 Euler 方程和 $\alpha=u\cdot dx$ 验证 (37.1) 的两式。说明压力应与 $|u|^2/2$ 相减还是相加。

</div>

<div data-mb-exercise="ch37-ex02">

**37.2　两条随流曲线的积分为何保持差值。** 设 $\Gamma_0$ 为任意光滑闭曲线，写出 $d(\int_{\Phi_t(\Gamma_0)}\alpha(t))/dt$。若它是随流曲面 $\Sigma_t$ 的边界，再用 Stokes 将环流与哪个涡量通量联系起来？

</div>

<div data-mb-exercise="ch37-ex03">

**37.3　一个不同的边界消去条件。** 假设 $u$ 相切且 $B$ 在每个边界连通分量上各自为常数（可随时间变，也可因分量不同而不同）。即使 $\iota^*\beta$ 不恒为零，证明 (37.4) 右侧仍为零。若只知道某个替代的 $\beta$ 闭而没有全局势，为什么用全边界的 Stokes 恒等式不能直接得到这个结论？

</div>

<div data-mb-exercise="ch37-ex04">

**37.4　一个黏性解的螺旋度数值上升。** 在单位周期三环面上，取 $u_0=(\cos(2\pi z),\sin(2\pi z),0)$。验证 $u(t)=e^{-\nu(2\pi)^2t}u_0$ 为零压力梯度的黏性解，求其螺旋度与时间导数。

</div>

<div data-mb-exercise="ch37-ex05">

**37.5　黏性甚至可让螺旋度绝对值从零增大。** 令 $u_+=(\cos(2\pi z),-\sin(2\pi z),0)$、$u_-=(\cos(4\pi z),\sin(4\pi z),0)$。在 $\nu>0$ 时，从初值 $u_++u_-/\sqrt2$ 求对应的黏性解和螺旋度，检查 $t=0$ 与 $t>0$ 的区别。

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)
