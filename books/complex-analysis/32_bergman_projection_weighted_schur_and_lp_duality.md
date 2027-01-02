# 第三十二章　投到全纯函数，为什么平方以外也能控制范数

不同于由圆周平方平均或更一般的边界积分定义的 Hardy 空间，Bergman 空间由圆盘内的面积积分定义。在平方可积的情形，到全纯函数子空间的正交投影是有界算子。然而在其他可积指数下，不能直接使用 Hilbert 空间的正交性。本章利用带权积分估计，建立同一投影核在 $L^2$ 之外的有界性，并由此刻画 Bergman 空间的对偶空间。

## 32.1 把面积模型与投影核固定下来

令 $\mathrm dA=\mathrm dx\,\mathrm dy/\pi$，单位圆盘 $\mathbb D$ 面积为一。记 $A^p=\mathcal O(\mathbb D)\cap L^p(\mathbb D,\mathrm dA)$。对 $1\le p<\infty$，全纯函数在内圆盘 $D(z,r)\subset\mathbb D$ 的面积平均等于 $f(z)$，故 Jensen 不等式给
$$
 |f(z)|^p\le r^{-2}\int_{D(z,r)}|f(w)|^p\,\mathrm dA(w).
$$
对紧子集可统一选择 $r$，所以上式既说明点值局部有界，也说明 $A^p$ 为闭子空间：$L^p$-Cauchy 列在紧子集上一致 Cauchy，局部全纯极限与原来的 $L^p$ 极限一致。

由面积积分的正交性可知 $\|z^n\|_2^2=1/(n+1)$。全纯函数的 Taylor 系数可通过角积分确定，因此 $\sqrt{n+1}\,z^n$ 构成 $A^2$ 的一组正交规范基。利用基展开及求和公式，可得平方可积空间到全纯子空间的正交投影
$$
 Pf(z)=\int_{\mathbb D}\frac{f(w)}{(1-z\bar w)^2}\,\mathrm dA(w).
 \tag{32.1}
$$
对每个固定的 $z$，积分核作为 $w$ 的函数有界，因此式（32.1）甚至可定义 $L^1$ 输入在相应内点处的投影值。该公式是否定义在同一 $L^p$ 空间内的有界算子，则需另行证明。此处核的二次幂由面积范数中的权重 $1/(n+1)$ 决定，区别于[第二十章](20_hardy_space_and_l2_boundary_values.md)的 Hardy 核。

## 32.2 最简单的绝对值积分不够，给它一个边界权

**引理 32.1（带权核积分）。** 对 $0<s<1$，存在有限常数 $C_s$，使得
$$
 I_s(z)=\int_{\mathbb D}\frac{(1-|w|^2)^{-s}}{|1-z\bar w|^2}\,\mathrm dA(w)
     \le C_s(1-|z|^2)^{-s}.
 \tag{32.2}
$$

**证明。** 令 $r=|z|$，先对 $w$ 的辐角积分。利用几何级数和 Fourier 正交性，角平均值为 $(1-r^2|w|^2)^{-1}$。令 $u=1-|w|^2$，得到
$$
 I_s(z)=\int_0^1\frac{u^{-s}}{\delta+r^2u}\,\mathrm du,\qquad
 \delta=1-r^2.
$$
若 $r^2\le1/2$，分母至少 $1/2$，右边不超过 $2/(1-s)$。否则分母至少 $(\delta+u)/2$；令 $u=\delta v$ 得上界
$$
 2\delta^{-s}\int_0^\infty \frac{v^{-s}}{1+v}\,\mathrm dv
 \le 2\delta^{-s}\bigl((1-s)^{-1}+s^{-1}\bigr).
$$
最后分别在 $v\le1$ 与 $v\ge1$ 的区间估计积分。前一区间的收敛要求 $s<1$，后一区间的收敛要求 $s>0$。$\square$

**定理 32.2（Bergman 投影的内部指数）。** 每个 $1<p<\infty$ 上，式 (32.1) 定义一个从 $L^p$ 到 $A^p$ 的有界投影。即使将积分核换成绝对值核，得到的正算子仍在 $L^p$ 上有界。

**证明。** 记 $q=p/(p-1)$、$k(z,w)=|1-z\bar w|^{-2}$，取 $\varepsilon>0$ 足够小使 $\varepsilon p,\varepsilon q\in(0,1)$，设 $h(z)=(1-|z|^2)^{-\varepsilon}$。引理与核的对称性给出
$$
 \int k(z,w)h(w)^q\,\mathrm dA(w)\le C_{\varepsilon q}h(z)^q,\qquad
 \int k(z,w)h(z)^p\,\mathrm dA(z)\le C_{\varepsilon p}h(w)^p .
$$
对积分 $\int k(z,w)|f(w)|\,\mathrm dA(w)$，将其中的 $|f(w)|$ 分解为 $h(w)$ 与 $|f(w)|/h(w)$ 的乘积，应用 Hölder 不等式并取 $p$ 次方，得到上界
$$
 C_{\varepsilon q}^{p/q}h(z)^p
      \int_{\mathbb D} k(z,w)|f(w)|^p h(w)^{-p}\,\mathrm dA(w).
$$
对 $z$ 积分，由 Tonelli 定理交换非负积分，再利用第二个带权估计，得正算子的范数至多为 $C_{\varepsilon q}^{1/q}C_{\varepsilon p}^{1/p}$，即得带权 Schur 判据所需的估计。由于原投影 $P$ 的绝对值受此正算子逐点控制，故它也是有界算子。

再检验投影的值域。固定紧子圆盘，核的解析导数有统一上界，故 (32.1) 的输出全纯。对 $f\in A^p$，径向压缩 $f_r(z)=f(rz)$ 属于 $A^2$，并且 $f_r\to f$ 于 $L^p$：具体地，先取 $R_0<1$，使 $\int_{|w|>R_0}|f(w)|^p\,\mathrm dA(w)$ 任意小，再固定 $R_0<R<1$。在 $|z|\le R$，$f_r$ 一致趋于 $f$；当 $r$ 足够接近一且 $rR>R_0$ 时，换元给
$$
 \int_{|z|>R}|f(rz)|^p\,\mathrm dA(z)
 =r^{-2}\int_{rR<|w|<r}|f(w)|^p\,\mathrm dA(w)
 \le r^{-2}\int_{|w|>R_0}|f(w)|^p\,\mathrm dA(w).
$$
外圈内 $f$ 本身也由同一个小尾积分控制。由于 $P f_r=f_r$ 且 $P$ 在 $L^p$ 中有界，取极限得 $Pf=f$。$\square$

上述估计利用面积测度下的权函数同时满足两个共轭指数的积分条件。当 $p$ 或 $q$ 为无穷时，这一权函数选择不再适用；[下一章](33_bergman_endpoint_bloch_and_abel_duality.md)将讨论两个端点处的反例及相应的替代空间。

## 32.3 谁代表整个全纯面积空间上的连续线性读数

**推论 32.3（内部指数的对偶）。** 若 $1<p<\infty$、$q=p/(p-1)$，则 $A^p$ 的每个连续线性泛函都唯一写成
$$
 \ell(f)=\int_{\mathbb D} f\bar g\,\mathrm dA,\qquad g\in A^q,\qquad
 \|\ell\|\le\|g\|_q\le\|P\|_{L^q\to L^q}\,\|\ell\|.
 \tag{32.3}
$$

**证明。** 由 Hahn–Banach 定理将 $\ell$ 等范延拓到 $L^p$，再由 $L^p$ 的对偶表示定理取得表示函数 $G\in L^q$。$L^2$ 上的自伴关系 $\int Pf\,\bar G=\int f\,\overline{PG}$ 先对 $L^2$ 与相应空间交集中的输入成立，然后分别利用两个指数下的稠密性以及定理 32.2 传递至原空间。取 $g=PG$，并利用 $Pf=f$，即得所述表示及双侧范数界。若有一个 $g\in A^q$ 与所有 $f$ 的配对均为零，则取 $f(z)=z^n$，由角积分可知 $g$ 的全部 Taylor 系数均为零，故 $g=0$。$\square$

上述对偶表示利用投影的积分自伴关系将一般的 $L^q$ 表示函数转化为全纯表示函数，后者具有唯一性。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　混合单项式的 Bergman 投影。** 设 $a,b$ 为非负整数，直接计算 $P(w^a\bar w^b)(z)$，区分 $a<b$ 与 $a\ge b$ 两种情形。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　三次可积空间的 Schur 估计。** 令 $p=3$，取 $\varepsilon=1/4$。求带权 Schur 判据中的两个指数，并利用引理中的显式常数给出 $P:L^3\to L^3$ 的范数上界。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　无权核积分。** 在 (32.2) 的积分中取 $s=0$，精确计算 $I_0(z)$；求 $r=0$ 处的连续值和 $r=|z|\to1$ 时的渐近量级。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　径向压缩不会增大面积范数。** 证明对 $f\in A^p$、$1\le p<\infty$ 和 $0<r<1$，有 $\|f(r\,\cdot)\|_p\le\|f\|_p$。可用 $|f|^p$ 次调和及其圆周均值的单调性。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　原点导数泛函的全纯代表。** 对 $1<p<\infty$，利用 (32.3) 确定 $\ell(f)=f'(0)$ 的表示函数 $g$，并证明其唯一性。

</div>
