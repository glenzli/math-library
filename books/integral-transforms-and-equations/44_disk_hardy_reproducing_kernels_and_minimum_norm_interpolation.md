# 第四十四章　圆盘 Hardy 空间中的解析函数，为什么有限个取值能由核函数构造最小范数插值

上一章在上半平面研究了平方可积的解析边界，用正频谱刻画对应 Hardy 空间。本章换成单位圆盘，从 Taylor 系数直接建立范数与边界值的等价性，再通过 Hilbert 空间中取值泛函的表示向量，导出精确点值界和有限插值的最小范数解。这里的关键不在一般解析插值是否可做（有限个点可以用多项式插值），而在于给定观测值后，哪一个平方能量最小的解析函数精确满足它们。

## 44.1　平方可积 Hardy 空间与 Taylor 系数范数

令 $\mathbb D=\{z\in\mathbb C:|z|<1\}$，在边界单位圆用规范化角测度 $dm=d\theta/(2\pi)$。对 $\mathbb D$ 上全纯函数 $f$，记

$$
 \|f\|_{H^2}^2=\sup_{0<r<1}
            \int_0^{2\pi}|f(re^{i\theta})|^2\,dm ,
$$

令 $H^2(\mathbb D)$ 是此值有限的全部全纯函数。

**定理 44.1（平方系数刻画和范数边界值）。** 若 $f(z)=\sum_{n=0}^\infty a_n z^n$ 在单位圆盘全纯，则

$$
 f\in H^2(\mathbb D)
 \quad\Longleftrightarrow\quad
 \sum_{n=0}^\infty |a_n|^2<\infty,\qquad
 \|f\|_{H^2}^2=\sum_{n=0}^\infty |a_n|^2 .
 \tag{44.1}
$$

对此 $f$，存在唯一 $L^2(\mathbb T,dm)$ 边界函数 $f^*$，其负频 Fourier 系数全为零、非负频系数为 $a_n$，并且

$$
 \|f(re^{i\cdot})-f^*\|_{L^2}\longrightarrow0
                    \quad(r\uparrow1).
 \tag{44.2}
$$

**证明。** 对每个 $r<1$，Taylor 级数在半径 $r$ 的闭圆盘一致收敛，利用 $e^{in\theta}$ 的正交性并取部分和的平方积分极限，得到

$$
 \int |f(re^{i\theta})|^2dm=\sum_{n\ge0}|a_n|^2 r^{2n}.
$$

右端对 $r$ 单调不减，令 $r\uparrow1$，非负级数的单调收敛给 (44.1)。当该值有限时，$\sum_{n\ge0}a_n e^{in\theta}$ 于 $L^2$ 收敛到 $f^*$，其 Fourier 系数如述，完整 Fourier 基保证唯一。又

$$
 \|f(re^{i\cdot})-f^*\|_2^2
   =\sum_{n\ge0}|a_n|^2|r^n-1|^2\longrightarrow0,
$$

由逐项趋零且被可求和的 $|a_n|^2$ 控制。证毕。

反过来，给定任意序列 $(a_n)\in\ell^2(\mathbb N_0)$，级数 $\sum a_n z^n$ 在圆盘内局部一致绝对收敛，因为对 $|z|\le r<1$，Cauchy–Schwarz 给

$$
 \sum_{n\ge0}|a_n||z|^n
       \le\Bigl(\sum_n|a_n|^2\Bigr)^{1/2}(1-r^2)^{-1/2}.
$$

因此得到全纯函数，有相应范数。给 $H^2$ 规定内积（对第一变量线性）

$$
 \langle f,g\rangle_{H^2}
   =\sum_{n\ge0}a_n\overline{b_n}
   =\int f^*\overline{g^*}\,dm
       \quad\Bigl(g(z)=\sum_{n\ge0}b_nz^n\Bigr)
$$

后，由与序列 Hilbert 空间 $\ell^2$ 的满射等距对应，$H^2$ 就是完备 Hilbert 空间。这个构造仅声称 $L^2$ 意义的径向边界收敛，不在这里证明每点或者几乎处处的逐点边界收敛。

## 44.2　取值泛函的再生核和精确常数

对 $a\in\mathbb D$，定义

$$
 k_a(z)=\frac1{1-\overline a z}
            =\sum_{n=0}^\infty\overline a^{\,n}z^n .
 \tag{44.3}
$$

因为 $|a|<1$，它属于 $H^2$，并且 $\|k_a\|_{H^2}^2=(1-|a|^2)^{-1}$。由内积的约定，

$$
 \langle f,k_a\rangle_{H^2}
    =\sum_{n\ge0}a_n a^n=f(a).
 \tag{44.4}
$$

求和中 $a_n$ 是 $f$ 的第 $n$ 个系数，$a$ 是固定取值点。$k_a$ 因而是取值泛函的再生核向量。

**推论 44.2（精确点值界及最小范数单点插值）。** 对任意 $f\in H^2$，

$$
 |f(a)|\le\frac{\|f\|_{H^2}}{\sqrt{1-|a|^2}},
 \tag{44.5}
$$

且界的常数不能缩小。若要求 $f(a)=y$，唯一的最小范数函数为

$$
 f_{\min}(z)=y(1-|a|^2)k_a(z),
 \qquad \|f_{\min}\|_{H^2}^2=|y|^2(1-|a|^2).
 \tag{44.6}
$$

**证明。** 由 (44.4) 和 Cauchy–Schwarz 得 (44.5)，取 $f=k_a$ 即达到等号，故常数最优。候选 $f_{\min}$ 通过 $k_a(a)=(1-|a|^2)^{-1}$ 满足指定取值。若另一函数有相同取值，差 $g=f-f_{\min}$ 满足 $g(a)=0$，即 $\langle g,k_a\rangle=0$，因此与 $f_{\min}$ 正交，由 Pythagoras 恒等式 $\|f\|^2=\|f_{\min}\|^2+\|g\|^2$ 可知唯一极小点就是此候选，代入其核范数得到 (44.6)。证毕。

类似地，导数取值也是连续线性泛函。定义

$$
 d_a(z)=\frac{z}{(1-\overline a z)^2}
      =\sum_{n\ge1} n\,\overline a^{\,n-1}z^n .
$$

逐项计算 $\langle f,d_a\rangle=f'(a)$，且用几何级数求导得到

$$
 \|d_a\|_{H^2}^2=\sum_{n\ge1}n^2|a|^{2n-2}
        =\frac{1+|a|^2}{(1-|a|^2)^3}.
 \tag{44.7}
$$

在 $a=0$ 时上式按 $d_0(z)=z$ 直接理解，包括首项一。再用 Cauchy–Schwarz 得精确导数界 $|f'(a)|\le\|f\|\sqrt{1+|a|^2}/(1-|a|^2)^{3/2}$，取 $f=d_a$ 给等号。于是同一套 Hilbert 空间方法不仅控制值，还控制局部变化率。

## 44.3　多个点的取值如何变成一个 Hermitian Gram 矩阵

固定两两不同的 $a_1,\ldots,a_m\in\mathbb D$，$m\ge1$，指定复数 $y_i$。定义矩阵

$$
 G_{ij}=k_{a_j}(a_i)=\frac1{1-a_i\overline{a_j}}
       =\langle k_{a_j},k_{a_i}\rangle_{H^2}.
 \tag{44.8}
$$

注意由于内积对第一变量线性，$G_{ij}$ 的核参数是 $a_j$，取值点是 $a_i$。矩阵严格正定：对 $c\in\mathbb C^m$，

$$
 c^*Gc=\left\|\sum_{j=1}^m c_j k_{a_j}\right\|_{H^2}^2 .
$$

若和为零，则对任意多项式 $p$（属于 $H^2$）有 $\langle p,\sum_jc_jk_{a_j}\rangle=\sum_j\overline{c_j}p(a_j)=0$。取 Lagrange 多项式 $p_\ell(z)=\prod_{i\ne\ell}(z-a_i)/(a_\ell-a_i)$，其值为 $\mathbf1_{j=\ell}$，得到每个 $c_\ell=0$。所以 Gram 矩阵可逆。

**定理 44.3（有限取值的最小 Hardy 范数插值）。** 在约束 $f(a_i)=y_i$（$1\le i\le m$）下，唯一的最小范数函数是

$$
 f_{\min}(z)=\sum_{j=1}^m c_j k_{a_j}(z),
          \qquad c=G^{-1}y ,
 \tag{44.9}
$$

而最小范数平方为

$$
 \|f_{\min}\|_{H^2}^2=y^*G^{-1}y.
 \tag{44.10}
$$

**证明。** 因 $G$ 严格正定，$c$ 唯一存在。由 (44.8)，候选函数在各指定点的值恰为 $(Gc)_i=y_i$，所以约束满足。任意其他可行函数 $f$ 的差 $h=f-f_{\min}$ 在所有取值点处为零，由再生公式知 $h$ 与每个 $k_{a_j}$ 正交，因而与 $f_{\min}$ 正交。Pythagoras 恒等式表明候选的范数最小，且仅当 $h=0$ 时取等。最后范数平方为 $c^*Gc=(G^{-1}y)^*G(G^{-1}y)=y^*G^{-1}y$，用到了 $G^{-1}$ 仍 Hermitian。证毕。

因此 $\{f:f(a_i)=y_i\}$ 是一个闭仿射空间，由唯一核组合解加上全部零插值函数所成的闭线性子空间；有限维核张成空间恰与后者正交。这是下一章的解析因子分解要进一步解释的部分。

## 44.4　两点靠近怎样使取值约束变得昂贵

令 $a_1=0,a_2=r$，其中 $0<r<1$，且指定 $y=(0,1)^{\mathsf T}$。由 (44.8)，

$$
 G=\begin{pmatrix}1&1\\1&(1-r^2)^{-1}\end{pmatrix},
 \qquad
 G^{-1}y=\frac{1-r^2}{r^2}(-1,1)^{\mathsf T}.
$$

代入 (44.9)，

$$
 f_{\min}(z)=\frac{1-r^2}{r^2}
            \left(\frac1{1-rz}-1\right)
       =\frac{1-r^2}{r}\frac{z}{1-rz},
 \qquad
 \|f_{\min}\|^2=\frac{1-r^2}{r^2}.
 \tag{44.11}
$$

直接由函数值可核对 $f_{\min}(0)=0,f_{\min}(r)=1$。当 $r\downarrow0$，要求两个接近点的值分别为零和一，最小能量平方如 $r^{-2}$ 发散；这并不是插值问题失去代数可解性，而是局部差异要求导致最小 Hilbert 范数增大。当 $r\uparrow1$，指定值一的点逼近圆周，最小范数平方反而趋零，符合取值泛函范数在边界附近增长的事实。这两个不同极限都有明确的精确表达。

**小结。** 圆盘 Hardy 空间的系数范数与边界平方积分等价，取值及导数由再生核呈现；给定多个点值时，有限的正定核矩阵即可求出最小范数函数和精确能量。插值核空间的正交补正好由在这些点消失的 Hardy 函数组成。

## 习题

<div data-mb-exercise="ch44-ex01">

对 $f(z)=1/(1-\rho z)$，其中 $0<\rho<1$ 实数，计算其 $H^2$ 范数平方与 $f^*$ 的 $L^2$ 范数平方，核对二者相等。

</div>

<div data-mb-exercise="ch44-ex02">

在 $a=i/2$ 的单点约束 $f(a)=2$ 下，求唯一最小范数插值函数及其范数平方。

</div>

<div data-mb-exercise="ch44-ex03">

求导数泛函 $f\mapsto f'(1/2)$ 的范数，并给出满足 $f'(1/2)=1$ 的唯一最小范数函数。

</div>

<div data-mb-exercise="ch44-ex04">

对点 $0,a$（$a\in\mathbb D\setminus\{0\}$）约束 $f(0)=1,f(a)=1$。说明常函数一为何恰好是唯一最小范数解，并给出最小范数；不必求逆矩阵。

</div>

<div data-mb-exercise="ch44-ex05">

使用定理44.3与 (44.11)，求约束 $f(0)=0,f(1/2)=1$ 下的最小范数函数及其范数平方；再由 Taylor 系数求和独立核对范数。

</div>
