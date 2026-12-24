# 第二十三章　影子只认正反面之和：球面余弦变换

上一章把所有影子求平均，读到了总面积。本章不丢掉方向，改问每个方向的影子合起来能辨认什么。以多面体为例，我们把每张面的面积放到它的法向方向上。投影只读该方向与视线夹角余弦的绝对值，因此法向朝正还是朝反一定分不清。问题在于除此之外有没有信息也不见了。通过球面上不同次数的谐函数，可以逐层回答。

## 23.1 面积可以记在法向的球面位置上

记 $\delta_v$ 为在 $v\in S^2$ 处的单位点质量。对有内点的凸多面体 $P$，定义法向面积测度 $\mu_P=\sum_F A_F\,\delta_{n_F}$。以 $b_P(u)=\operatorname{area}(\mathrm{pr}_u P)$ 记亮度，即影子面积。上一章的计数变为
$$
 b_P(u)=\tfrac12(\mathcal C\mu_P)(u),\qquad
 (\mathcal C\mu)(u)=\int_{S^2}|\langle u,v\rangle|\,d\mu(v).
$$
后一式对任意有限正则有符号 Borel 测度有意义，称球面余弦变换。因被积函数有界且随 $u$ 一致连续，$\mathcal C\mu$ 连续。令 $\iota(v)=-v$、$\mu_{\mathrm{ev}}=(\mu+\iota_*\mu)/2$；后一测度是偶部。核在 $v$ 上为偶函数，所以只读取 $\mu_{\mathrm{ev}}$。

## 23.2 在固定轴周围转一圈，只剩一个多项式

记 $\mathcal H_\ell$ 为 $\mathbb R^3$ 上次数为 $\ell$ 的齐次调和多项式（含零多项式）限制到 $S^2$ 所得的函数空间。此处「球面调和」按这个定义理解。固定轴 $v$ 后，将 $Y\in\mathcal H_\ell$ 绕此轴均匀平均，它仍来自一个齐次调和多项式。

**引理 23.1（轴向平均）。** 轴向平均后的函数为 $Y(v)L_\ell(\langle u,v\rangle)$，其中 $L_\ell(1)=1$，且
$$
\bigl((1-t^2)L_\ell'(t)\bigr)'=-\ell(\ell+1)L_\ell(t).
$$
$L_\ell$ 与次数 $\ell$ 同奇偶；对 $m\ge0$，
$$
L_{2m}(0)=(-1)^m\frac{\binom{2m}{m}}{4^m}.
$$

**证明。** 取 $v$ 为 $z$ 轴。绕轴不变的次数 $\ell$ 齐次多项式有形式 $\sum_{j=0}^{\lfloor\ell/2\rfloor}a_j z^{\ell-2j}(x^2+y^2)^j$：把它按 $z$ 的幂拆开，每项关于 $x,y$ 的齐次部分只能依赖半径，奇次数只能为零。施加三维 Laplacian，因平面径向幂的 Laplacian 为 $4j^2(x^2+y^2)^{j-1}$，调和性恰要求
$$
4(j+1)^2a_{j+1}=-(\ell-2j)(\ell-2j-1)a_j .
$$
所以轴向调和多项式由轴顶点的值 $a_0$ 唯一决定；对平均后的 $Y$，此值为 $Y(v)$。取 $a_0=1$，所得多项式在球面上用 $t=z$ 写出，定义 $L_\ell(t)$。奇偶性由各项中 $z$ 的幂得到。若 $\ell=2m$，则在赤道仅余 $a_m$；递推的分子乘积是 $(2m)!$，分母是 $4^m(m!)^2$，给所写公式。

为验证微分式，将该多项式在球面外写成 $r^\ell L_\ell(t)$，$r=|(x,y,z)|,\ t=z/r$。在 $r>0$ 上，$\nabla r\cdot\nabla t=0$、$|\nabla t|^2=(1-t^2)/r^2$、$\Delta t=-2t/r^2$，且 $\Delta r^\ell=\ell(\ell+1)r^{\ell-2}$。代入乘积与链式法则，零 Laplacian 给 $\ell(\ell+1)L_\ell+(1-t^2)L_\ell''-2t L_\ell'=0$，即断言。

## 23.3 每个偶次数都留下非零信号

**定理 23.2（余弦变换在球面调和上的乘子）。** 对 $Y\in\mathcal H_\ell$，
$$
 \int_{S^2}|\langle u,v\rangle|Y(u)\,d\omega(u)
   =\eta_\ell Y(v),\qquad
 \eta_\ell=2\pi\int_{-1}^1 |t|L_\ell(t)\,dt .
$$
有 $\eta_0=2\pi$、奇数 $\ell$ 时 $\eta_\ell=0$，且 $m\ge1$ 时
$$
 \eta_{2m}=\frac{(-1)^{m+1}4\pi}{(2m-1)(2m+2)}
              \frac{\binom{2m}{m}}{4^m}.
$$

**证明。** 固定 $v$，核绕 $v$ 轴不变，因而可将 $Y$ 先换成其轴向平均。引理 23.1 给 $Y(v)L_\ell(t)$，球面带的面积元在方位角积分后为 $2\pi\,dt$，得第一式。奇数次数由奇偶相消，$\ell=0$ 时由 $L_0=1$ 直接算出。对偶数 $\ell\ge2$，记 $J_\ell=\int_0^1 tL_\ell(t)\,dt$。将引理中的微分式乘 $t$ 后积分，边界项 $[t(1-t^2)L'_\ell]_0^1$ 消失，再对剩下的一阶导数分部积分，得到
$$
 -\ell(\ell+1)J_\ell
 =-\int_0^1(1-t^2)L'_\ell(t)\,dt=L_\ell(0)-2J_\ell .
$$
于是 $J_\ell=-L_\ell(0)/((\ell-1)(\ell+2))$，并且 $\eta_\ell=4\pi J_\ell$；将轴向零值代入即得。

**推论 23.3（恰能恢复偶部）。** 两个有限正则有符号测度的余弦变换相同，当且仅当它们的偶部相同。因此多面体的全部影子面积恰能恢复法向面积测度的偶部；一般不能恢复法向面积测度的奇部。

**证明。** 已知相同偶部给相同的变换。反过来，取两偶部之差 $\nu$，则 $\nu$ 偶且 $\mathcal C\nu=0$。对 $Y\in\mathcal H_\ell$，Fubini 和定理给
$$
 0=\int_{S^2}Y(u)(\mathcal C\nu)(u)\,d\omega(u)=\eta_\ell\int_{S^2}Y(v)\,d\nu(v).
$$
偶次数由 $\eta_\ell\ne0$ 消去，奇次数由 $\nu$ 的偶性消去，因此所有调和矩都为零。

为见这足以确定测度，先把任何多项式限制分解为有限个调和限制。对齐次 $p$（次数 $\ell$），令 $c_0=1$，取 $c_j=-c_{j-1}/(2j(2\ell-2j+1))$。乘积求导给出
$$
\Delta(r^{2j}q)=2j(2m+2j+1)\,r^{2j-2}q+r^{2j}\Delta q
$$
（$q$ 齐次次数为 $m$）。代入 $q=\Delta^j p$，可见 $p+\sum_{1\le j\le\lfloor\ell/2\rfloor}c_j r^{2j}\Delta^j p$ 调和，而它与 $p$ 之差可除以 $r^2$。在球面上 $r=1$，递归处理次数低二的差，即得分解。于是 $\nu$ 对所有多项式限制的积分为零。它们在连续函数中一致稠密：例如用归一化的核 $(1+\langle u,v\rangle)^M$ 平均一个连续函数，所得关于 $u$ 为多项式；给定 $\delta>0$ 后，$|u-v|\ge\delta$ 的归一化质量至多 $(M+1)(1-\delta^2/4)^M$，因为全核积分为 $4\pi\,2^M/(M+1)$。先利用一致连续性选小 $\delta$，再令 $M$ 增大，即得一致近似。有限正则测度由其对连续函数的积分唯一确定，故 $\nu=0$。

若 $P$ 中心对称，其法向面积测度本身为偶，因此可恢复这整个测度。对一般多面体，$P$ 与 $-P$ 的每个影子面积相同，即使它们并不是彼此的平移；这说明不能把恢复偶测度偷换成恢复任意原体。球面谐函数与投影体的更多联系可参看 [Gardner，《Geometric Tomography》的投影体一章](https://www.cambridge.org/core/books/abs/geometric-tomography/projection-bodies-and-volume-inequalities/54BB00EABFA7275692B289712A21403B)。

## 习题

<div data-mb-exercise="ch23-ex01">

对单位向量 $v$，计算 $\mathcal C(\delta_v+\delta_{-v})$ 与 $\mathcal C(\delta_v-\delta_{-v})$。若另有单位向量 $w$ 且 $\mathcal C\delta_v=\mathcal C\delta_w$，证明 $w=\pm v$。

</div>

<div data-mb-exercise="ch23-ex02">

求乘子 $\eta_0,\eta_2,\eta_4,\eta_6$；再用 $L_2(t)=(3t^2-1)/2$ 直接积分核对 $\eta_2$ 的常数和符号。

</div>

<div data-mb-exercise="ch23-ex03">

设偶测度在球面面积元下的密度为 $a+bL_2(\langle v,e_3\rangle)$，读数为 $b_*(u)=\tfrac12(\mathcal C\mu)(u)$。若只准沿极轴与任一赤道方向各测一次，解出 $a,b$，并给出密度非负的条件。

</div>

<div data-mb-exercise="ch23-ex04">

用 Stirling 公式确定 $|\eta_{2m}|$ 的衰减阶。证明不存在统一的常数 $C$ 使所有偶球面多项式 $f$ 都满足 $\lVert f\rVert_{L^2}\le C\lVert\mathcal C(f\,d\omega)\rVert_{L^2}$。

</div>

<div data-mb-exercise="ch23-ex05">

取四面体 $P=\operatorname{conv}(0,e_1,e_2,e_3)$。说明 $P$ 与 $-P$ 的全部投影面积相同，但不是彼此平移。这一反例丢掉的是法向面积测度的哪部分信息？

</div>

[查看本章题解](SOLUTIONS.md#第二十三章)
