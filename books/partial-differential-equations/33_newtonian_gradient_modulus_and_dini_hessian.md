# 第三十三章　右端只是连续，Poisson 解就一定有连续二阶导数吗

Newton 势的梯度只有可积的奇性，可以直接把近处和远处的贡献分开。再求一次导时，核的绝对值在每个比例环上都有同一量级，单靠右端点值连续不一定能把无穷多圈加起来。正好能挽救这一积分的，是核在球面上的平均为零；交给这个相消机制的，则是右端在每个尺度上的变化量，而不是右端的绝对大小。

## 33.1 梯度核：有限指数与有界右端的差别

设 $d\ge2$，$f$ 紧支，令 $u=\Phi*f$，其中 $\Phi$ 满足 $-\Delta\Phi=\delta_0$，用[第二十章](20_laplace_fundamental_solution_and_newton_potential.md)的归一化。记 $S_d$ 为单位球面的面积，其梯度核为
$$
 G(z)=\nabla\Phi(z)=-\frac{z}{S_d|z|^d},\qquad
 |G(z)|\le C_d |z|^{1-d},\qquad |DG(z)|\le C_d |z|^{-d}.
$$
若 $p>d$ 且 $p<\infty$，则
$$
 |\nabla u(x)-\nabla u(y)|\le C_{d,p}\|f\|_p |x-y|^{1-d/p}.
 \tag{33.1}
$$
证明取 $\rho=|x-y|>0$，将卷积积分分成 $|z-x|\le2\rho$ 和外侧。近区中到 $x,y$ 的核分别局限在半径 $2\rho,3\rho$ 的球上；利用 Hölder，其 $L^{p'}$ 积分给 $C\rho^{1-d/p}$。远区中连结 $x,y$ 的线段离 $z$ 至少为 $|z-x|/2$，故核差至多 $C\rho|z-x|^{-d}$。在 $r>2\rho$ 对这条估计取 $L^{p'}$ 范数也是 $C\rho^{1-d/p}$。两区相加即得。

若 $f\in L^\infty$，同一近区给 $C\|f\|_\infty\rho$，但远区用绝对值积分要累加 $\int_{2\rho}^{L}\mathrm dr/r$。这里 $L$ 选成统一覆盖源与所观察紧集的距离上界，可放大使 $\rho\le L/2$。从而局部有
$$
 |\nabla u(x)-\nabla u(y)|
 \le C_d\|f\|_\infty \rho\bigl(1+\log(L/\rho)\bigr).
 \tag{33.2}
$$
这不是直接在 (33.1) 令 $p=\infty$ 得到的 Lipschitz 估计；常数和径向积分在端点必须重新计算。梯度的卷积公式可先作为分布恒等式，再用这些连续模量把它读成经典梯度。

## 33.2 二阶公式的球面相消与原点质量

对 $z\ne0$，
$$
 K_{ij}(z)=\partial_jG_i(z)
      =\frac{d z_i z_j-\delta_{ij}|z|^2}{S_d|z|^{d+2}},\qquad
 \int_{S^{d-1}}\!K_{ij}(\theta)\,\mathrm dS(\theta)=0 .
$$
第二式来自 $\int\theta_i\theta_j\,\mathrm dS=S_d\delta_{ij}/d$。在分布意义下却还有一个原点项：
$$
 \partial_i\partial_j\Phi=\operatorname{p.v.}K_{ij}
                       -\frac{\delta_{ij}}d\,\delta_0 .
 \tag{33.3}
$$
验证时把 $\langle\partial_jG_i,\psi\rangle=-\int G_i\partial_j\psi$ 在去掉半径 $r$ 的球后分部积分。穿孔区域在内球面上的外法向是 $-\theta$，所以被减去的内边界积分趋于 $\psi(0)\delta_{ij}/d$。球面相消使剩余的截断积分可减去测试函数的中心值并取极限。取迹核对：$\sum_iK_{ii}=0$（离开原点后），原点项之和为 $-\delta_0$，正是 $\Delta\Phi$。

设一致连续的紧支 $f$ 有模量 $\omega(t)=\sup_{|x-y|\le t}|f(x)-f(y)|$。

**定理 33.1（Dini 连续性给 Newton 势的连续 Hessian）。** 若
$$
 \int_0^1\frac{\omega(t)}t\,\mathrm dt<\infty ,
 \tag{33.4}
$$
则 $u=\Phi*f$ 有连续的二阶导数，且
$$
 \partial_i\partial_j u(x)=
 \int_{|z|<1}K_{ij}(z)\bigl[f(x-z)-f(x)\bigr]\,\mathrm dz
 +\int_{|z|\ge1}K_{ij}(z)f(x-z)\,\mathrm dz
 -\frac{\delta_{ij}}d f(x).
 \tag{33.5}
$$

**证明。** (33.3) 的截断和球面相消允许从内区减去 $f(x)$。在 $|z|<r$，新积分绝对值至多 $C_d\int_0^r\omega(s)\,\mathrm ds/s$，均匀趋零。对固定 $r>0$，其余积分在任意紧集上连续（源有紧支且远离核奇点）。所以 (33.5) 给连续函数，测试函数与截断卷积交换积分表明它就是分布 Hessian。将 $u$ 在内部作光滑化，梯度和这个 Hessian 在紧集上一致收敛；沿短线段的微积分公式取极限，就得到经典二阶导数。$\square$

特别地，任何正指数的 Hölder 模量都符合 (33.4)，但普通连续允许 $\omega$ 下降得太慢。若在局部区域解 $-\Delta v=f$，可截断数据后减去 Newton 势，剩下的是调和函数；因而 (33.5) 是局部问题的工具，而不是必须先求整个空间解的边界条件。

## 33.3 一个连续而没有二阶 Taylor 展开的右端

取光滑径向截断 $\eta$，使它在 $r<1/4$ 时为一，$r\ge1/2$ 时为零。定义
$$
 f(z)=\eta(|z|)\frac{d(z_1/|z|)^2-1}{\log(e/|z|)}
 \quad (0<|z|<1/2),\qquad f(0)=0,
$$
并在外侧取零。它连续，但 $\omega(r)$ 至少为常数乘 $1/\log(e/r)$，不满足 Dini 条件。对 $K_{11}$，源的角因子与核的角因子相同，球面平均的乘积为正，所以在零点的截断主值含有
$$
 c_d\int_\epsilon^{1/4}\frac{\mathrm dr}{r\log(e/r)},\qquad
 c_d=S_d^{-1}\int_{S^{d-1}}(d\theta_1^2-1)^2\,\mathrm dS>0 ,
$$
随 $\epsilon\downarrow0$ 发散。为免把“主值发散”直接当成不存在经典点态导数，取半径 $\epsilon$ 的光滑径向单位质量平滑核 $\rho_\epsilon$。在 $|z|>\epsilon$，$(\partial_{11}\Phi)*\rho_\epsilon$ 由调和平均性质恰等于 $K_{11}(z)$；在 $|z|\le\epsilon$，分布核的缩放给上界 $C\epsilon^{-d}$，内区配对仅为 $O(1/\log(e/\epsilon))$。所以 $\partial_{11}(u*\rho_\epsilon)(0)$ 本身趋于正无穷。如果 $u$ 在零点有二阶 Taylor 展开，用 $\partial_{11}\rho_\epsilon$ 检验其中的余项 $o(|z|^2)$，贡献必趋零，而二次多项式给有限极限，矛盾。这说明某些连续数据确实不够，而不是公式选错了正则化方式。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　球面相消不代表原点项也为零。** 设 $f$ 是紧支径向连续函数，且原点附近恒为常数 $a$。用球面对称说明在原点，(33.5) 的两个核积分都为零，再写出 Hessian 并核对其迹。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　对数模量的阈值。** 对 $\omega(r)=[\log(e/r)]^{-\beta}$、$\beta>0$，判定 (33.4) 何时成立，且在成立时给出 $\int_0^\epsilon\omega(r)\,\mathrm dr/r$ 的精确表达式。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　把两个梯度积分的指数分别算出来。** 针对 $d<p<\infty$，计算近区 $|z|^{1-d}$ 在 $B_{3\rho}$ 上的 $L^{p'}$ 范数和远区 $\rho|z|^{-d}$ 在 $|z|>2\rho$ 上的 $L^{p'}$ 范数随 $\rho$ 的幂次。指出近区条件在哪里用到了 $p>d$。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　不满足 Dini 不等于每个右端都失败。** 把第 33.3 节源的角因子改为一，仍取同样径向截断。用径向方程说明 Newton 势在零点附近仍有连续 Hessian，求零点 Hessian。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　算出发散的角向常数。** 证明 $c_d=2(d-1)/(d+2)$。可用旋转不变性先求 $\operatorname{avg}_{S^{d-1}}\theta_1^4$；并写出第 33.3 节截断核积分随 $\epsilon$ 的领先发散项。

</div>
