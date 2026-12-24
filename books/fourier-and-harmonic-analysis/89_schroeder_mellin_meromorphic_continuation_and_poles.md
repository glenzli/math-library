# 第八十九章 分枝极限的 Mellin 亚纯延拓与对数周期极点谱

第87章获得分枝极限密度 $f_1$ 在零附近任意固定阶的尺度展开，第88章则辨认了各周期函数的 Fourier 模式。本章将两者结合，用 Mellin 变换研究复阶矩。近零处的实幂指数决定极点的实部，对数周期谐波决定极点的虚部，而解析 Schröder 逆的系数决定哪些条带实际出现极点。由此还可以计算负矩接近临界阶时的精确发散常数。

## 89.1 复阶矩的初始定义域

继续使用第87至88章的假设：谱分枝极限 $W>0$，概率密度 $f_1$，$\beta=-\log p/\log\mu>0$，$T=\log\mu$。第87章给任意固定整数 $M\ge1$ 的展开

$$
f_1(x)=\sum_{\ell=1}^M h_\ell x^{\ell\beta-1}b_\ell(x)+O_M(x^{(M+1)\beta-1}),\qquad x\downarrow0,
$$

其中 $h_\ell$ 是局部 Schröder 逆的 Taylor 系数，$h_1=1$。所有 $b_\ell$ 正、光滑、乘法周期，且在正轴上有共同于尺度的正上下界（常数可依赖 $\ell$）。第81章已证明 $W$ 的所有正阶矩有限。

定义

$$
\mathcal M(z)=\mathbb E[W^z]=\int_0^\infty x^z f_1(x)dx,\qquad x^z=e^{z\log x}.
$$

当 $\operatorname{Re}z>-\beta$，近零处绝对积分有限，因为 $f_1(x)=O(x^{\beta-1})$；远端由正阶矩控制。任意紧子集上还可同时控制任意固定的对数幂乘积：在零端留出一个小的实部余量吸收 $|\log x|^k$，远端利用更高正阶矩。因此 $\mathcal M$ 在半平面 $\operatorname{Re}z>-\beta$ 全纯，且各次导数为

$$
\mathcal M^{(k)}(z)=\mathbb E[W^z(\log W)^k].
$$

对实 $z\le-\beta$，第87章的严格正首项下界给该矩发散（包括端点）。复变亚纯延拓并不意味着原来发散的积分重新成为有限期望。

## 89.2 周期幂函数的 Mellin 变换

记第88章的系数 $a_{\ell,n}$，则

$$
b_\ell(x)=\sum_{n\in\mathbb Z}a_{\ell,n}x^{i\omega_n},\qquad
\omega_n=2\pi n/T.
$$

由于 Fourier 系数快速衰减，在 $\operatorname{Re}z>-\ell\beta$ 可逐项积分，

$$
\int_0^1 x^{z+\ell\beta-1} b_\ell(x)dx=
\sum_{n\in\mathbb Z}\frac{a_{\ell,n}}{z+\ell\beta+i\omega_n}.
$$

右侧实际上是全复平面上的亚纯函数。确实，对任意避开离散候选点集合 $\{-\ell\beta-i\omega_n:n\in\mathbb Z\}$ 的紧集，有限多个低频分母在其上有统一正下界，高频的分母绝对值至少为常数乘 $|n|$，而 $a_{\ell,n}$ 绝对可和。故该级数在紧子集上一致收敛，仅可能在对应候选点处发生简单极点，其留数是 $a_{\ell,n}$（若这一系数为零则无极点）。

另一种形式直接利用 $b_\ell$ 的尺度周期。对零到一的积分按 $x\in[\mu^{-j-1},\mu^{-j}]$ 分段，令 $x=\mu^{-j}v$，得到

$$
\int_0^1 x^{z+\ell\beta-1} b_\ell(x)dx
=\frac{\displaystyle\int_{\mu^{-1}}^1 v^{z+\ell\beta-1}b_\ell(v)dv}
{1-e^{-T(z+\ell\beta)}} .
$$

分子整个全纯，分母在同一离散候选点集上有简单零点。若 $z_0=-\ell\beta-i\omega_n$，分母导数为 $T$，分子值为

$$
\int_{\mu^{-1}}^1 v^{-1-i\omega_n}b_\ell(v)dv
=\int_{-T}^0 e^{-i\omega_nu}A_\ell(u)du=T a_{\ell,n}.
$$

所得留数仍为 $a_{\ell,n}$。这个分段公式也无需借助高频系数衰减即可证明候选极点的位置。

## 89.3 所有复阶矩的亚纯延拓

**定理（Mellin 极点谱）。** $\mathcal M(z)$ 具有在全复平面上的唯一亚纯延拓，可能的极点全为简单极点，位置属于

$$
z=-\ell\beta-i\omega_n,\qquad \ell=1,2,\ldots,\ n\in\mathbb Z.
$$

这些点的留数为 $h_\ell a_{\ell,n}$；若该乘积非零，极点确实存在，否则该点可去。

**证明。** 对固定 $M\ge1$，定义余项（$0<x\le1$）

$$
R_M(x)=f_1(x)-\sum_{\ell=1}^M h_\ell x^{\ell\beta-1}b_\ell(x).
$$

由第87章，小 $x$ 时 $|R_M(x)|\le C_M x^{(M+1)\beta-1}$。在离开零的区间上，它连续且有界。因此 $R_M$ 的 Mellin 积分

$$
U_M(z)=\int_0^1 x^z R_M(x)dx
$$

全纯于 $\operatorname{Re}z>-(M+1)\beta$（同第89.1节以余量处理所有对数幂）。又尾积分 $V(z)=\int_1^\infty x^z f_1(x)dx$ 由所有正阶矩有限而在整个平面全纯。

在初始半平面 $\operatorname{Re}z>-\beta$，有准确等式

$$
\mathcal M(z)=V(z)+U_M(z)
+\sum_{\ell=1}^M h_\ell\sum_{n\in\mathbb Z}
\frac{a_{\ell,n}}{z+\ell\beta+i\omega_n}.
$$

第89.2节已证明后面的每个周期项亚纯，故右侧在 $\operatorname{Re}z>-(M+1)\beta$ 定义一个亚纯延拓。不同 $M$ 的表达在初始半平面相同，由亚纯函数恒等原理在相交半平面一致。令 $M$ 逐个增大即可覆盖全平面。对候选点 $z_0=-\ell\beta-i\omega_n$，取 $M\ge\ell$；其他 $\ell'$ 的候选点实部不同，固定 $\ell$ 下不同 $n$ 的虚部不同。因此只有一项可能在 $z_0$ 产生极点，其简单留数是 $h_\ell a_{\ell,n}$；余项和尾积分均全纯。这证明了定理的全部断言，并未假设原密度的无穷级卷积展开整体收敛。

## 89.4 临界负矩与首个确定极点

由 $a_{\ell,0}=T^{-1}\int_0^T A_\ell(u)du>0$，$h_1=1$，点 $z=-\beta$ 必有简单实极点，留数 $a_{1,0}$。取实 $\gamma\uparrow\beta$，有

$$
\boxed{\mathbb E W^{-\gamma}
=\frac{a_{1,0}}{\beta-\gamma}+O(1).}
$$

理由是在 $z=-\beta$ 附近，其他候选极点距它正远（取半径小于 $\min(\beta,2\pi/T)$），故去掉简单极项后余下函数全纯有界。这样负矩的发散常数是密度对数周期的平均值，而不是选择某个尺度子序列上的周期函数值。

设 $k\ge2$ 为首个 $p_k>0$ 的高阶后代数，第87章给 $h_2=\cdots=h_{k-1}=0,h_k=-a_k^{\rm Sch}<0$（此处 $a_k^{\rm Sch}$ 为 Schröder 函数 $K$ 的 Taylor 系数，不是 Fourier 系数）。所以所有实部 $-\ell\beta$、$2\le\ell<k$ 的候选极点都不存在，而 $z=-k\beta$ 是另一个确定的简单实极点，其留数为 $-a_k^{\rm Sch}a_{k,0}<0$。这反映第87章首个密度修正项的符号。

非零谐波 $n\ne0$ 的候选点是否实际为极点，要检查相应 Fourier 系数。在首条竖线 $\operatorname{Re}z=-\beta$ 上除了实极点没有其他极点，当且仅当密度首项对数周期恒定（由所有 $a_{1,n}=0$、$n\ne0$ 及 Fourier 唯一性）。没有从上述一般定理推出给定 $P$ 时必须出现非实极点。

## 89.5 复阶负矩与 Laplace 变换的 Mellin 关系

对 $u$ 满足 $0<\operatorname{Re}u<\beta$，由 Gamma 积分换元，对每个 $W>0$，

$$
\int_0^\infty t^{u-1}e^{-tW}dt=\Gamma(u)W^{-u}.
$$

绝对积分的期望等于 $\Gamma(\operatorname{Re}u)\mathbb E[W^{-\operatorname{Re}u}]<\infty$，故由 Fubini，

$$
\int_0^\infty t^{u-1} L(t)dt=\Gamma(u)\mathcal M(-u)
\qquad(0<\operatorname{Re}u<\beta).
$$

第88章证明 Gamma 在正半平面无零点，因此这一关系能在该区域精确传递信息。原积分只在指定条带内保证成立，右侧则可利用亚纯延拓转到 $\operatorname{Re}u>0$ 的其他点。在 $u=\ell\beta+i\omega_n$ 的候选极点，因 $z=-u$，$\mathcal M(-u)$ 的留数是 $-h_\ell a_{\ell,n}$；再乘 Gamma，留数为

$$
-h_\ell\Gamma(\ell\beta+i\omega_n)a_{\ell,n}=-h_\ell c_{\ell,n}.
$$

这恰对应第88章 Laplace 周期的 Fourier 模式及大参数下积分的方向（在无穷端而非零端产生发散）。因此 Mellin 极点谱与两侧周期系数在符号、实部、虚部及 Gamma 乘子上完全一致。

## 习题

<div data-mb-exercise="ch89-ex01">

对任意光滑 $T$ 周期 $A$ 及 $b(x)=A(\log x)$，以分段法证明其周期幂的 Mellin 变换公式，并直接由分母导数核对候选点的留数。

</div>
<div data-mb-exercise="ch89-ex02">

若某个 $h_\ell$ 为非零实数，证明在实点 $-\ell\beta$ 必有简单极点且留数与 $h_\ell$ 同号。说明为何位于同一竖线的非实候选点则可能可去。

</div>
<div data-mb-exercise="ch89-ex03">

设 $P(z)=3z/4+z^3/4$。写出 $\mu,p,\beta$ 和从上一章展开得到的首两个确定实极点，计算第二个极点留数中的 $h_3$ 系数。

</div>
<div data-mb-exercise="ch89-ex04">

利用第89.3节的亚纯展开，证明当实 $\gamma\uparrow\beta$ 时

$$
\mathbb E[W^{-\gamma}(-\log W)]\sim a_{1,0}(\beta-\gamma)^{-2}.
$$

解释其与直接从定义积分求导的关系。

</div>
<div data-mb-exercise="ch89-ex05">

从 Gamma 积分证明 Laplace Mellin 关系，核对 $z=-u$ 引起的留数负号。若首项密度周期恒定，说明 $\Gamma(u)\mathcal M(-u)$ 的第一条候选竖线上为何也只有实极点。

</div>

[本章习题解答](SOLUTIONS.md#第八十九章)
