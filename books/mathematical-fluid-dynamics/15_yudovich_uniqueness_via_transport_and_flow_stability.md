# 第十五章　两套流都由同一份涡量产生，为什么不能各走各的

试想两份候选解都从同一张涡量图开始，却各自用自己推动出来的新图计算下一刻速度。上一章给定速度的轨迹唯一性，不能直接排除这两套速度从一开始就不同。本章要比较的是两个由同一组标签承载的整片流：先确认任何有界弱解确实在搬运这些标签，再用保持面积把奇异核的点值差换成可积的平移差。

## 15.1　分布方程真的会沿流搬运初值

沿用[第十四章](14_periodic_euler_existence_for_bounded_vorticity.md)的弱表述。设 $\omega$ 在有限时窗 $[0,T]$ 时空有界，零均值，$u=m+K*\omega$，并满足 (14.2)。卷积重建给无散速度；按空间 Fourier 模式，$\|\nabla u(t)\|_2=\|\omega(t)\|_2$：每个非零模式的速度与波向量 $k$ 正交，旋度模长恰为 $|k|\,|\widehat u(k)|$。所以 $\nabla u\in L^2([0,T]\times\mathbb T^2)$。

速度还有连续代表元。若 $J$ 是光滑核，$J*\omega$ 的分布时间导数由 (14.2) 给出，绝对值一致不超过 $\|\nabla J\|_\infty\|u\|_\infty\|\omega\|_\infty\mathsf A$，空间方向同样有一致 Lipschitz 界。由最初在全测时间集上的连续延拓，$J*\omega$ 在整个时窗有联合连续代表元，初值为 $J*\omega_0$。让 $J\to K$ 于 $L^1$，由卷积一致估计得到联合连续的 $u$。其对数连续模同样从全测时间集延拓到每个时刻。必要时在一个例外时刻取全测时间点逼近，利用空间有界涡量的弱星紧性，得到该时刻速度的有界旋度；旋度唯一确定此极限，并使卷积重建在每个时刻都成立。这些是[定理 13.3](13_bounded_vorticity_and_unique_particle_paths.md)给出保面积流 $X_t$ 所用的条件。

**引理 15.1（给定速度时的有界弱输运唯一性）。** 设 $u$ 在此时空域有界，分布无散，且 $\nabla_x u\in L^2$。实值有界函数 $f$ 若满足带零初值的弱输运方程，则 $f=0$ 几乎处处。这里不必预先知道 $f$ 沿流输运。

**证明。** 用空间磨平核 $\eta_\epsilon$ 定义 $f_\epsilon=\eta_\epsilon*f$。由弱方程，
$$
\partial_t f_\epsilon+u\cdot\nabla f_\epsilon
=r_\epsilon(t,x):=\int\nabla\eta_\epsilon(y)\cdot\bigl(u(t,x)-u(t,x-y)\bigr)f(t,x-y)\,dy .
$$
由于 $\operatorname{div}u=0$，将右侧的 $f(t,x-y)$ 改成 $f(t,x-y)-f(t,x)$ 不改变它：相差的一项是 $f(t,x)$ 乘 $-\operatorname{div}(\eta_\epsilon*u)(t,x)=0$。这一步抵消使误差真正随着尺度缩小，而不只是有界。用 $\|u(\cdot,\cdot-y)-u\|_2\le |y|\|\nabla_xu\|_2$（先对光滑场沿线积分，再逼近）、时空 Cauchy–Schwarz 与平移连续性，得到
$$
\|r_\epsilon\|_{L^1_{t,x}}\le
\|\nabla_xu\|_{L^2_{t,x}}
\left(\int |y|\,|\nabla\eta_\epsilon(y)|\,dy\right)
\sup_{|y|\le\epsilon}\|f(t,x-y)-f(t,x)\|_{L^2_{t,x}}
\longrightarrow0.
\tag{15.1}
$$
中间因子在固定形状的磨平核缩放下保持有界。空间平滑后的时间导数由 $-\operatorname{div}(\eta_\epsilon*(uf))$ 给出，所以可取关于时间绝对连续的代表元，且它在 $t=0$ 的值由零初值弱式确认为零。乘 $f_\epsilon$ 后积分，纯输运项为 $\int u\cdot\nabla(f_\epsilon^2/2)=0$，得到
$$
\tfrac12\|f_\epsilon(t)\|_2^2
\le \|f\|_\infty\int_0^t \|r_\epsilon(s)\|_1\,ds .
$$
由 (15.1) 与 $f_\epsilon\to f$ 于时空 $L^2$，右侧趋零，故 $f=0$。

对任一给定的连续重建速度，上章已用沿轨迹求导证明 $\omega_0\circ X_t^{-1}$ 满足同一线性输运弱式。它与原 $\omega$ 的差满足引理，故两者相等。这使任何有界涡量弱解都可写成它自己的流搬运初值的闭环。

## 15.2　只估平均粒子距离，奇异核便不再卡在单条轨迹上

记 $\rho(r)=r\log(D/r)$，$\rho(0)=0$，取 $D>e(\operatorname{diam}(\mathbb T^2)+1)$。在所有用到的距离范围上，$\rho$ 递增，并且凹（$r>0$ 时 $\rho''(r)=-1/r$）。[第十三章](13_bounded_vorticity_and_unique_particle_paths.md)中核分近远场的估计，直接给
$$
\|K(\cdot+h)-K\|_1\le C\rho(d(h,0)).
\tag{15.2}
$$
的确，若 $r=d(h,0)$ 小，两个奇点各自的近邻用 $|K|\lesssim1/d$ 积为 $O(r)$；而离两点至少 $2r$ 的部分，用 $|DK|\lesssim d^{-2}$ 沿最短位移积分，得到 $O(r\log(D/r))$。对不小的 $r$ 用 $2\|K\|_1$ 并增大 $C$。

**定理 15.2（自洽流的平均距离不等式）。** 设 $(X,u)$ 与 $(Y,v)$ 是两套保持面积的 Euler 流，初值涡量分别为 $\omega_0,\zeta_0$，平均速度分别为 $m,n$。定义
$$
A(t)=\frac{1}{\mathsf A}\int_{\mathbb T^2}d(X_t(a),Y_t(a))\,da,\qquad H=\max(\|\omega_0\|_\infty,\|\zeta_0\|_\infty).
$$
则 $A$ 绝对连续，且几乎处处有
$$
A'(t)\le C_1H\rho(A(t))+\delta,\qquad
\delta=|m-n|+\frac{\|K\|_1}{\mathsf A}\|\omega_0-\zeta_0\|_1.
\tag{15.3}
$$

**证明。** 距离的短时变化率上界是 $|u(t,X_t(a))-v(t,Y_t(a))|$；在每个时刻用实现最短距离的一对平面代表点比较，即使代表点的选择随时间改变，该上界仍成立。速度统一有界，故可对标签平均并得 $A$ 绝对连续。在下式省略时间。两速度差除去 $m-n$，有同一标签积分的三项：
$$
\int\!\left[K(X(a)-X(b))-K(Y(a)-X(b))\right]\omega_0(b)\,db,
$$
$$
\int\!\left[K(Y(a)-X(b))-K(Y(a)-Y(b))\right]\omega_0(b)\,db,
\quad
\int K(Y(a)-Y(b))(\omega_0-\zeta_0)(b)\,db .
$$
对第一项固定 $a$，用 $b\mapsto X(b)$ 保面积，把 $b$ 积分估为 $H$ 乘核平移差的 $L^1$ 范数；因此被 $CH\rho(d(X(a),Y(a)))$ 控制。对第二项固定 $b$，换成对 $a\mapsto Y(a)$ 平均，得到同形的界（再对 $b$ 平均）。这两次不同的换元分别处理移动的观察点和移动的源点；只估单条轨迹上的核值则没有这样的积分界。对第三项同样先在 $Y(a)$ 平均，给 $\|K\|_1\|\omega_0-\zeta_0\|_1/\mathsf A$。所有换序都可用非负绝对值先做 Tonelli，保面积给出的 $L^1$ 界确保最终有限。两项 $\rho$ 的平均不超过 $\rho(A(t))$（凹性 Jensen），合并即得 (15.3)。

## 15.3　对数恰好足够闭合唯一性

**推论 15.3（周期有界涡量 Euler 的唯一性与流稳定性）。** 相同的初始涡量和平均速度给出唯一的有界涡量弱解（按几乎处处识别），以及唯一的连续速度与流。若 $0<\delta\le1$，两套流都从恒等标签开始，则对每个有限时刻有
$$
A(t)+\delta\le D\left(\frac{\delta}{D}\right)^{\exp[-(C_1H+1)t]} .
\tag{15.4}
$$
这是一条固定时窗的连续依赖界，不是关于大时间的收缩。

**证明。** 若 $\delta=0$，用 $A+\varepsilon$ 避免除零。由 $\rho$ 递增，$(A+\varepsilon)'\le C_1H\,\rho(A+\varepsilon)$。按第十三章的对数积分，$A(t)+\varepsilon\le D(\varepsilon/D)^{e^{-C_1Ht}}$。令 $\varepsilon\downarrow0$ 得 $A=0$。每个标签的距离连续，且面积在任意非空开集上为正，故平均距离为零意味着流映射处处相同；(14.1) 给涡量和速度也相同。第 15.1 节已经把所有有界弱解还原为这种流，故不只是所构造的子列解唯一。近似流族在紧时窗等度连续且每个收敛子列的极限都满足闭环，于是整个近似族收敛到同一流。

若 $\delta>0$，令 $Z=A+\delta$。在 $0<Z\le\operatorname{diam}(\mathbb T^2)+1$ 上 $\rho(Z)\ge Z\ge\delta$，所以 $Z'\le(C_1H+1)\rho(Z)$；由 $Z(0)=\delta$ 同样积分得 (15.4)。这道界同时允许初始涡量在 $L^1$ 中略有偏移，以及平均漂流不同；它依赖两份涡量各自有同一个上界。Yudovich 的经典数学背景见[原论文](https://www.mathnet.ru/eng/zvmmf7821)；这里的证明使用了周期核与保面积积分，不自动推广到带边界或更高维的情形。

## 习题

<div data-mb-exercise="ch15-ex01">

**习题 15.1。** 设 $A\ge0$ 绝对连续，$A'\le c(t)\rho(A)+g(t)$，其中 $c,g\ge0$ 可积，$A\le\operatorname{diam}(\mathbb T^2)$，且 $\int_0^Tg<1$。把 $A(0)$ 与总扰动 $\int_0^Tg$ 合为一个初始预算，给整个时窗的距离界；当预算为零时也要适用。

</div>

<div data-mb-exercise="ch15-ex02">

**习题 15.2。** 设给定速度恒为 $m$。对任意有界 $f_0$，求线性输运解；分别用弱式与磨平交换子解释为何没有别的有界解。

</div>

<div data-mb-exercise="ch15-ex03">

**习题 15.3。** 设 $X_j,X$ 均是保面积同胚，$X_j\to X$ 一致。证明对 $1\le p<\infty$ 和 $f\in L^p$，$f\circ X_j^{-1}\to f\circ X^{-1}$ 于 $L^p$。找出在 $L^\infty$ 中不成立的例子。

</div>

<div data-mb-exercise="ch15-ex04">

**习题 15.4。** 在定理 15.2 的条件下，比较两套速度在同一空间位置的平均差，证明它不超过 $CH\rho(A(t))+\delta$。与证明 (15.3) 相比，哪一类核移动不再需要估计？

</div>

<div data-mb-exercise="ch15-ex05">

**习题 15.5。** 已知同一零均值初始涡量所对应的零平均速度解 $(u^0,\omega^0,X^0)$。对任意常向量 $m$，从它显式写出对应的平均速度为 $m$ 的解，并验证弱方程与流。为什么这一变换不改变有界涡量条件？

</div>

[本章习题解答](SOLUTIONS.md#第十五章)
