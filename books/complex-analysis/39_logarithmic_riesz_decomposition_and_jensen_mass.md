# 第三十九章　局部 Riesz 分解及 Jensen 质量公式

上一章建立了连续次调和函数的分布 Laplace 算子与非负测度之间的对应。本章利用平面 Laplace 算子的对数基本解，将相应测度转化为对数势，并证明原函数与该势之差为调和函数。在此局部分解的基础上，建立圆周平均与圆盘测度随半径变化之间的 Jensen 质量公式。

## 39.1 对数基本解及其圆周平均

对实值测试函数 $\varphi$，在区域 $|z|>\epsilon$ 上对 $\log|z|$ 应用 Green 恒等式。该函数在穿孔区域内调和，内边界的外法向指向原点，因此 $\partial_\nu\log|z|=-1/\epsilon$。含 $\log\epsilon\,\partial_\nu\varphi$ 的边界项为 $O(\epsilon|\log\epsilon|)$，另一边界项趋于 $2\pi\varphi(0)$。利用 $\log|z|$ 的局部可积性，令 $\epsilon\downarrow0$，即得
$$
 \Delta\log|z|=2\pi\delta_0.
 \tag{39.1}
$$

**引理 39.1（对数的圆周平均）。** 对 $r>0$ 与任意复数 $z,\zeta$，
$$
 \frac1{2\pi}\int_0^{2\pi}\log|z+re^{i\theta}-\zeta|\,d\theta
     =\log\max\{r,|z-\zeta|\}.
 \tag{39.2}
$$

**证明。** 记 $b=|z-\zeta|$。当 $b>r$ 时，该对数函数在相应闭圆盘的邻域内调和，故其平均值为 $\log b$。当 $b<r$ 时，提出因子 $r$ 后，余项 $\log|1-c e^{-i\theta}|$（$|c|<1$）对应于一个无零全纯函数的对数模，其圆周平均为零。最后，当 $b=r$ 时，由 $|c|\uparrow1$ 取极限：经旋转可令 $c=\rho\in[1/2,1)$，利用
$$
 |1-\rho e^{i\theta}|^2=(1-\rho)^2+4\rho\sin^2(\theta/2)
$$
控制负对数部分，附近奇性至多为可积的 $|\log|\sin(\theta/2)||$，正部分也一致有界。由支配收敛仍得零。$\square$

## 39.2 局部 Riesz 分解

**定理 39.2（局部 Riesz 分解）。** 设 $u$ 连续次调和于 $\Omega$，其测度为 $\mu=\Delta u$。取任意闭圆盘 $K=\overline{D(z_0,R)}\Subset\Omega$，令
$$
 P_K(z)=\frac1{2\pi}\int_K\log|z-\zeta|\,d\mu(\zeta).
 \tag{39.3}
$$
则在 $K$ 内部有逐点等式 $u=h+P_K$，其中 $h$ 调和；$P_K$ 在该内部有限且连续。

**证明。** $\mu(K)<\infty$。在任意有界的 $z$ 区域，积分 $\int |\log|z-\zeta||\,dA(z)$ 对 $\zeta\in K$ 一致有界，因为平移后只需在某个固定的较大圆盘上积分绝对对数。因此 $P_K$ 局部可积，可利用 Fubini 定理及 (39.1) 证明其分布 Laplace 算子等于 $\mu|_K$。从而 $v=u-P_K$ 在 $K$ 的内部于分布意义下调和。

以下给出所需的 Weyl 引理的证明。将 $v$ 用光滑近似恒等核作卷积，得到内部的光滑调和函数 $v_\epsilon$，且卷积在局部 $L^1$ 中收敛于 $v$。对任一内紧集，利用固定半径的圆盘平均值公式估计两个卷积值之差，其绝对值至多为稍大内紧集上的 $L^1$ 差乘以某个固定常数。因此 $v_\epsilon$ 在各内紧集上一致 Cauchy。极限连续并保留圆周平均值性质，故为调和函数；也可以利用径向光滑核卷积说明满足平均值性质的连续极限局部光滑。记所得代表为 $h$。至此仅证明了 $u=h+P_K$ 几乎处处成立。

最后证明逐点等式。对固定的 $z$ 与 $r>0$，式 (39.3) 与圆周平均的积分次序可以交换：对数的正部分对 $\zeta\in K$ 一致有界，而由 (39.2) 可知有符号平均至少为 $\log r$，因此负部分的圆周积分也对 $\zeta$ 一致有界。于是
$$
 M_{P_K}(z,r)=\frac1{2\pi}\int_K\log\max\{r,|z-\zeta|\}\,d\mu(\zeta).
$$
当 $r\downarrow0$ 时，该值单调收敛于 $P_K(z)$，可将截断对数从固定上界中减去，再应用单调收敛定理；此时暂允许极限为 $-\infty$。利用几乎处处相等及以 $z$ 为中心的极坐标 Fubini 定理，可知对几乎每个充分小的 $r$，$P_K$ 的圆周平均等于 $u-h$ 的圆周平均。沿这些半径趋于零，由 $u-h$ 的连续性，相应极限为 $u(z)-h(z)$。因此 $P_K(z)$ 等于此有限值，并由逐点等式得到连续性。$\square$

上述结果也表明 $\mu$ 在内部不含原子：若 $\mu\{z\}>0$，则式 (39.3) 在该点 $z$ 处的积分为 $-\infty$，与有限性矛盾。不过，非原子测度仍可以集中在光滑曲线上，例如上一章的分片仿射函数所对应的测度。

## 39.3 Jensen 质量公式

**推论 39.3（连续次调和函数的 Jensen 质量公式）。** 若 $\overline{D(z,r)}\Subset\Omega$，则
$$
 M_u(z,r)-u(z)=\frac1{2\pi}\int_0^r\frac{\mu(D(z,t))}{t}\,dt.
 \tag{39.4}
$$

**证明。** 在同中心、半径稍大的闭圆盘上应用定理 39.2。调和项的圆周平均值与中心值相等，作差后消去；对每个 $\zeta$，对数势的圆周平均值与中心值对应的核之差为
$$
 \log\max\{r,|z-\zeta|\}-\log|z-\zeta|
   =\int_0^r\mathbf1_{\{|z-\zeta|<t\}}\frac{dt}{t}.
$$
上述差值非负，故由 Tonelli 定理可交换关于 $t$ 与 $\mu$ 的积分，从而得到 (39.4)。由于左端有限，右端积分虽含因子 $1/t$，仍为有限值。$\square$

对连通域上非恒零的全纯函数 $f$，$\log|f|$ 局部可积，但在零点会取 $-\infty$，不是本章连续定理的直接对象。恒零函数的对数模恒为 $-\infty$，不能定义这样的分布。不过若一个零点 $\zeta$ 的重数为 $k$，局部因式分解给 $\log|f|=k\log|z-\zeta|+\log|g|$，后者调和。于是分布源是 $2\pi k\delta_\zeta$；对不在零点上的中心逐项使用 (39.2)，便得到[第十八章](18_jensen_formula_and_zero_counting.md)的离散 Jensen 公式。连续情形的测度公式，则允许整条曲线甚至区域内的质量贡献，而不是只数零点。

局部分解的经典来源见 [Riesz 关于次调和函数的论文第二部分](https://projecteuclid.org/journals/acta-mathematica/volume-54/issue-none/Sur-les-fonctions-subharmoniques-et-leur-rapport-%C3%A0-la-th%C3%A9orie/10.1007/BF02547526.pdf)。

## 习题

<div data-mb-exercise="ch39-ex01">

**39.1　圆的半径扫过一点。** 计算 $U(z)=\log|z-a|$（$a\in\mathbb C$）在中心零、半径 $r>0$ 的平均。写出平均关于 $r$ 的导数在 $r<|a|$ 和 $r>|a|$ 时分别为什么，以及质量项何时开始出现在公式里。

</div>

<div data-mb-exercise="ch39-ex02">

**39.2　支撑于单位圆周的 Riesz 测度。** 设 $u(z)=\max\{0,\log|z|\}$（原点处取零）。求其分布 Laplace 测度，并利用 (39.4) 计算中心为零的圆周平均在 $r<1$、$r=1$、$r>1$ 三种情形的值。

</div>

<div data-mb-exercise="ch39-ex03">

**39.3　绝对连续测度的 Jensen 公式。** 对 $u(z)=|z|^4$，求 $\Delta u$ 与 $\mu(D(0,t))$，再利用 (39.4) 计算 $M_u(0,r)$。

</div>

<div data-mb-exercise="ch39-ex04">

**39.4　重零点的 Jensen 项。** 假设 $0<|a|<r<|b|$、$f(z)=(z-a)^2(z-b)$。仅利用 (39.2) 计算 $\log|f|$ 的圆周平均减去 $\log|f(0)|$，并求该半径范围内圆周平均值关于半径的导数。

</div>

<div data-mb-exercise="ch39-ex05">

**39.5　局部 Riesz 分解中的截断区域。** 若 $K_1,K_2\Subset\Omega$ 为同中心且半径不同的闭圆盘，且 $K_1$ 严格包含于 $K_2$ 的内部，证明 $P_{K_2}-P_{K_1}$ 在 $K_1$ 内部调和，并说明此性质与局部表示中测度的唯一性相容。

</div>

[本章习题解答](SOLUTIONS.md#第三十九章)
