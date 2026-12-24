# 第三十三章　投影不能保住端点范数，还能保住怎样的导数

把一个模恒为一的输入交给 Bergman 投影，圆盘内部的每个值都有意义，但没有一个统一常数能控制所有位置的输出。失败并不表示投影在端点毫无用处：适当用距边界的量缩放导数，就能得到一个自然的全纯空间。这个空间还给出 $A^1$ 上连续线性读数的表示，只是积分要按正确的极限解释。

## 33.1 在同一个点把核相位全部对齐

沿用[上一章](32_bergman_projection_weighted_schur_and_lp_duality.md)的归一化面积 $\mathrm dA$、核 $K(z,w)=(1-z\bar w)^{-2}$ 及其投影 $P$。对固定 $z$，取
$$
 f_z(w)=\frac{\overline{K(z,w)}}{|K(z,w)|}.
$$
它的模恒为一，故 (32.1) 给
$$
 (Pf_z)(z)=\int_{\mathbb D}|K(z,w)|\,\mathrm dA(w)
 =\frac{-\log(1-|z|^2)}{|z|^2},
 \tag{33.1}
$$
在 $z=0$ 处按连续值一理解（可由上一章习题 32.3 的一维积分直接算出）。当 $|z|\to1$，右边发散，故 $P$ 没有 $L^\infty$ 到 $L^\infty$ 的统一有界性。这里每个靠边的测量点可用不同的 $f_z$；这已经足以否定统一算子范数界。

$P$ 也不是 $L^1\to L^1$ 有界算子。若对 $f\in L^2\cap L^1$ 有 $\|Pf\|_1\le C\|f\|_1$，则对任意 $g\in L^\infty$，利用面积有限与 $L^2$ 自伴性，有
$$
 \left|\int f\,\overline{Pg}\,\mathrm dA\right|
 \le C\|f\|_1\|g\|_\infty .
$$
用 $L^1$ 对偶，或者取受限于任意测度正的集合上的有界相位测试，推出 $\|Pg\|_\infty\le C\|g\|_\infty$，与上面的反例冲突。

## 33.2 改测距边界加权的斜率

定义 Bloch 空间 $\mathcal B$ 为满足下式的全纯函数：
$$
 \|g\|_{\mathcal B}=|g(0)|+
 b(g),\qquad b(g)=\sup_{z\in\mathbb D}(1-|z|^2)|g'(z)|<\infty.
 \tag{33.2}
$$
沿半径积分即给 $|g(re^{i\theta})|\le |g(0)|+\tfrac{b(g)}2\log((1+r)/(1-r))$。所以 Bloch 函数可以不有界，但增长至多是对数，特别属于 $A^2$。

**定理 33.1（正确的上端点）。** Bergman 投影从 $L^\infty$ 有界映到 $\mathcal B$，并且是满射。一个显式的有界原像是
$$
 \Psi_g(w)=(1-|w|^2)(2g(w)+wg'(w)),\qquad P\Psi_g=g .
 \tag{33.3}
$$

**证明。** 可在紧子圆盘内对 (32.1) 逐点微分，导数满足
$$
 |(Pf)'(z)|\le2\|f\|_\infty\int_{\mathbb D}|1-z\bar w|^{-3}\,\mathrm dA(w).
$$
做自同构换元 $w=(z-u)/(1-\bar z u)$。其面积雅可比为 $(1-|z|^2)^2/|1-\bar z u|^4$，并且 $|1-z\bar w|=(1-|z|^2)/|1-\bar z u|$。于是
$$
 (1-|z|^2)\int_{\mathbb D}|1-z\bar w|^{-3}\,\mathrm dA(w)
   =\int_{\mathbb D}|1-\bar z u|^{-1}\,\mathrm dA(u).
$$
当 $|z|\le1/2$，右边至多二；否则写成 $|z|^{-1}|u-1/\bar z|^{-1}$。点 $1/\bar z$ 距原点小于二，单位圆盘包含在以该点为中心、半径三的圆盘内；将 $1/|u-1/\bar z|$ 在较大圆盘积分，得到统一上界。加上 $|(Pf)(0)|\le\|f\|_\infty$，完成有界性。

为证满射，由半径积分也有 $(1-r^2)|g(re^{i\theta})|\le |g(0)|+b(g)$：用 $\int_0^r(1-t^2)^{-1}\,\mathrm dt\le r/(1-r^2)$ 即可。因此 $\Psi_g$ 有界。若 $g(w)=\sum_{n\ge0}a_nw^n$，$2g+wg'$ 的第 $n$ 个系数为 $(n+2)a_n$。用核级数、圆周取系数与面积积分，
$$
 P\bigl((1-|w|^2)w^n\bigr)(z)
 =(n+1)\left(\int_0^1 (1-t)t^n\,\mathrm dt\right)z^n
 =\frac{z^n}{n+2}.
$$
同一计算适用于 $\Psi_g$ 的第 $n$ 个系数：先在固定半径取角积分，再作径向积分，整体可积性由 $\Psi_g$ 有界保证。故投影的每个系数都是 $a_n$，证毕。$\square$

构造原像的关键是先用导数改 Taylor 系数，再用距边界的权把它压回有界数据。关于更一般带权投影的原像构造，可参阅 [Perälä 的分数导数与 Bergman 投影](https://arxiv.org/abs/1810.02070)。

## 33.3 下端点的全纯对偶要用 Abel 配对

**定理 33.2（$A^1$ 的全纯对偶）。** 每个连续线性泛函 $\ell$ 在 $A^1$ 上有唯一的 Bloch 代表 $g$，通过
$$
 \ell_g(f)=\lim_{r\uparrow1}\int_{\mathbb D}
                      f(z)\overline{g(rz)}\,\mathrm dA(z)
 \tag{33.4}
$$
给出。并且 $\|\ell_g\|$ 与 $\|g\|_{\mathcal B}$ 互相控制到统一常数。

**证明。** 先给定 $g\in\mathcal B$，写 $g_r(z)=g(rz)$。因 $r(1-|z|^2)\le1-r^2|z|^2$，所有 $g_r$ 的 Bloch 范数至多 $\|g\|_{\mathcal B}$。所以 (33.3) 的 $\Psi_{g_r}$ 有一致的有界范数，且点态趋于 $\Psi_g$。由 $g_r=P\Psi_{g_r}$ 和 $L^2$ 自伴性，对 $f\in A^2$ 有 $\int f\bar g_r=\int f\overline{\Psi_{g_r}}$；对一般 $f\in A^1$，先以其径向压缩逼近。对固定 $r<1$，$g_r$ 和 $\Psi_{g_r}$ 都有界，故等式传到 $A^1$。最后对 $r\uparrow1$ 用支配收敛，(33.4) 等于 $\int f\overline{\Psi_g}\,\mathrm dA$，给出上界。

反过来，将 $\ell$ 等范延拓到 $L^1$，取 $G\in L^\infty$ 表示，令 $g=PG$，定理 33.1 给出范数界。对全纯多项式 $f$，由 $P$ 自伴而且 $Pf=f$，有 $\ell(f)=\int f\bar g$；角积分只涉及有限个 Taylor 系数，可在 (33.4) 中取极限验证 $\ell=\ell_g$ 在这些多项式上一致。多项式稠密于 $A^1$，因为先用径向压缩，再用 Taylor 部分和一致逼近压缩后的函数。由连续性得完全相等。若代表之差与每个多项式配对都为零，逐个单项式读出所有 Taylor 系数，故代表唯一。$\square$

不能省掉配对里的极限：虽然 $A^1$ 函数可积，Bloch 代表的对数增长也够慢，但二者乘积未必可积。下面的最后一题给出具体例子。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　相位对齐是在每个点都最坏吗。** 固定 $z\in\mathbb D$，证明在所有 $\|f\|_\infty\le1$ 的可测输入中，$|Pf(z)|$ 的最大值恰是 (33.1) 的右边。这个结论为什么不需要找一个对所有 $z$ 同时取等的输入？

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　一个输出不有界，却有准确的加权斜率。** 对 $g(z)=-\log(1-z)$（从原点取解析支），求 $b(g)$，并写出公式 (33.3) 给出的一个 $L^\infty$ 原像。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　改用二次的边界权，系数又要补多少。** 对非负整数 $n,k$，求 $P((1-|w|^2)^k w^n)(z)$ 的系数，写成阶乘式，并核对 $k=0,1$ 两个情形。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　用 Abel 极限读取一个 Taylor 系数。** 对 $f(z)=\sum_{j\ge0}a_jz^j\in A^1$ 及 $g(z)=z^n$，直接算 (33.4) 的值。说明为什么这也能检验不同的 Bloch 代表是否给同一泛函。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　配对不是总能直接做绝对积分。** 取解析支 $L(z)=\log(4/(1-z))$、$f(z)=(1-z)^{-2}L(z)^{-2}$。证明 $f\in A^1$、$L\in\mathcal B$，但 $f\overline L$ 不在 $L^1$。可在 $1-z$ 的极坐标里比较半径积分。

</div>
