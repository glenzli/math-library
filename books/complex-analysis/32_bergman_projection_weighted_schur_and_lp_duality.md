# 第三十二章　投到全纯函数，为什么平方以外也能控制范数

Hardy 空间用圆周附近的积分管住函数；把积分改成圆盘内的面积积分，就得到 Bergman 空间。平方可积时，投到全纯子空间的正交投影当然有界。然而在三次可积的空间里没有这种正交性；如果仍用同一个核，边界处变尖的权重会不会吃掉全部余量？答案取决于用什么权重来做积分估计，而不是把 $L^2$ 结论直接复制到其他指数。

## 32.1 把面积模型与投影核固定下来

令 $\mathrm dA=\mathrm dx\,\mathrm dy/\pi$，单位圆盘 $\mathbb D$ 面积为一。记 $A^p=\mathcal O(\mathbb D)\cap L^p(\mathbb D,\mathrm dA)$。对 $1\le p<\infty$，全纯函数在内圆盘 $D(z,r)\subset\mathbb D$ 的面积平均等于 $f(z)$，故 Jensen 不等式给
$$
 |f(z)|^p\le r^{-2}\int_{D(z,r)}|f(w)|^p\,\mathrm dA(w).
$$
对紧子集可统一选择 $r$，所以上式既说明点值局部有界，也说明 $A^p$ 为闭子空间：$L^p$-Cauchy 列在紧子集上一致 Cauchy，局部全纯极限与原来的 $L^p$ 极限一致。

面积正交给 $\|z^n\|_2^2=1/(n+1)$。全纯函数的 Taylor 系数由角积分取出，所以 $\sqrt{n+1}\,z^n$ 构成 $A^2$ 的一组标准正交基。逐项求和给平方可积的正交投影
$$
 Pf(z)=\int_{\mathbb D}\frac{f(w)}{(1-z\bar w)^2}\,\mathrm dA(w).
 \tag{32.1}
$$
对每个固定的 $z$，核关于 $w$ 有界，故此式甚至能在 $L^1$ 上逐点定义；它能否给出同一 $L^p$ 范数内的有界算子，是另一个问题。这里的核二次幂来自面积权重 $1/(n+1)$，不同于[第二十章](20_hardy_space_and_l2_boundary_values.md)的 Hardy 核。

## 32.2 最简单的绝对值积分不够，给它一个边界权

**引理 32.1（带权核积分）。** 对 $0<s<1$，存在有限常数 $C_s$，使得
$$
 I_s(z)=\int_{\mathbb D}\frac{(1-|w|^2)^{-s}}{|1-z\bar w|^2}\,\mathrm dA(w)
     \le C_s(1-|z|^2)^{-s}.
 \tag{32.2}
$$

**证明。** 令 $r=|z|$，先对 $w$ 的相位积分：几何级数与角正交性把该角平均变成 $(1-r^2|w|^2)^{-1}$。令 $u=1-|w|^2$，于是
$$
 I_s(z)=\int_0^1\frac{u^{-s}}{\delta+r^2u}\,\mathrm du,\qquad
 \delta=1-r^2.
$$
若 $r^2\le1/2$，分母至少 $1/2$，右边不超过 $2/(1-s)$。否则分母至少 $(\delta+u)/2$；令 $u=\delta v$ 得上界
$$
 2\delta^{-s}\int_0^\infty \frac{v^{-s}}{1+v}\,\mathrm dv
 \le 2\delta^{-s}\bigl((1-s)^{-1}+s^{-1}\bigr).
$$
最后按 $v\le1$ 与 $v\ge1$ 分开即可；一头要求 $s<1$，另一头要求 $s>0$。$\square$

**定理 32.2（Bergman 投影的内部指数）。** 每个 $1<p<\infty$ 上，式 (32.1) 定义一个从 $L^p$ 到 $A^p$ 的有界投影。即使将积分核换成绝对值核，得到的正算子仍在 $L^p$ 上有界。

**证明。** 记 $q=p/(p-1)$、$k(z,w)=|1-z\bar w|^{-2}$，取 $\varepsilon>0$ 足够小使 $\varepsilon p,\varepsilon q\in(0,1)$，设 $h(z)=(1-|z|^2)^{-\varepsilon}$。引理与核的对称性给出
$$
 \int k(z,w)h(w)^q\,\mathrm dA(w)\le C_{\varepsilon q}h(z)^q,\qquad
 \int k(z,w)h(z)^p\,\mathrm dA(z)\le C_{\varepsilon p}h(w)^p .
$$
把 $\int k(z,w)|f(w)|\,\mathrm dA(w)$ 里的 $|f(w)|$ 拆成 $h(w)$ 与 $|f(w)|/h(w)$，用 Hölder 并取 $p$ 次方，上界变为
$$
 C_{\varepsilon q}^{p/q}h(z)^p
      \int_{\mathbb D} k(z,w)|f(w)|^p h(w)^{-p}\,\mathrm dA(w).
$$
对 $z$ 积分、交换非负积分，再用第二个权估计，得到正算子的范数至多 $C_{\varepsilon q}^{1/q}C_{\varepsilon p}^{1/p}$。这就是所需的带权 Schur 检验。带相位的 $P$ 被它逐点控制，所以也有界。

再检验投影的值域。固定紧子圆盘，核的解析导数有统一上界，故 (32.1) 的输出全纯。对 $f\in A^p$，径向压缩 $f_r(z)=f(rz)$ 属于 $A^2$，并且 $f_r\to f$ 于 $L^p$：先在固定内圆盘用一致收敛；外圈的积分可通过换元被 $r^{-2}$ 乘一份稍大的外圈积分控制，取 $r$ 充分接近一后，尾部一起趋小。由于 $P f_r=f_r$ 且 $P$ 在 $L^p$ 中有界，取极限得 $Pf=f$。$\square$

上式只用面积里的权重来平衡两个共轭指数。$p$ 或 $q$ 为无穷时不能照抄这个选择；[下一章](33_bergman_endpoint_bloch_and_abel_duality.md)给出两个端点的反例与正确的替代空间。

## 32.3 谁代表整个全纯面积空间上的连续线性读数

**推论 32.3（内部指数的对偶）。** 若 $1<p<\infty$、$q=p/(p-1)$，则 $A^p$ 的每个连续线性泛函都唯一写成
$$
 \ell(f)=\int_{\mathbb D} f\bar g\,\mathrm dA,\qquad g\in A^q,\qquad
 \|\ell\|\le\|g\|_q\le\|P\|_{L^q\to L^q}\,\|\ell\|.
 \tag{32.3}
$$

**证明。** Hahn–Banach 将 $\ell$ 等范延拓到 $L^p$，由 $L^p$ 对偶取表示函数 $G\in L^q$。$L^2$ 的自伴关系 $\int Pf\,\bar G=\int f\,\overline{PG}$ 先对 $L^2$ 交集中的输入成立，然后对两种指数分别用稠密性和定理 32.2 传递。取 $g=PG$ 且 $Pf=f$，便得所需表示及两个范数界。若一个 $g\in A^q$ 与所有 $f$ 的配对都为零，取 $f(z)=z^n$，角积分给出 $g$ 的各个 Taylor 系数为零，故 $g=0$。$\square$

这里真正挪动的是积分中的投影，而不是把泛函与任意 $L^q$ 代表混同；线性泛函的全纯代表因此具备唯一性。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　投影留下的是哪一项。** 设 $a,b$ 是非负整数，直接计算 $P(w^a\bar w^b)(z)$，区分 $a<b$ 和 $a\ge b$。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　给三次可积找一组可用权重。** 令 $p=3$，取 $\varepsilon=1/4$。算出 Schur 检验两侧真实使用的指数，并由引理证明中的显式常数给一个 $P:L^3\to L^3$ 的有限上界。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　不加权时究竟多出多少。** 把 (32.2) 的积分形式用于 $s=0$，精确求 $I_0(z)$；写出 $r=0$ 时的连续值以及 $r=|z|\to1$ 时的增长量级。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　径向压缩不会增大面积范数。** 证明对 $f\in A^p$、$1\le p<\infty$ 和 $0<r<1$，有 $\|f(r\,\cdot)\|_p\le\|f\|_p$。可用 $|f|^p$ 次调和及其圆周均值的单调性。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　原点导数的全纯代表。** 对 $1<p<\infty$，在 (32.3) 中给 $\ell(f)=f'(0)$ 找一个表示函数 $g$ 并证明唯一。

</div>
