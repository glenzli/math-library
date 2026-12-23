# 第十二章　把黏性关小，什么时候会回到 Euler 流

前几章的稳定估计总留着正黏度，用耗散来抵消导数项。现在要把黏度降到零，那些含有黏度倒数的估计就失效了。一个更省力的办法是先找一份已经足够光滑的无黏流，让它逐时刻做比较对象；于是导数落在已知的参考流上，而不是落在可能很粗糙的误差上。周期区域里没有壁面，这个做法能直接给出有限时间的收敛速度。若有固壁，一份流满足无滑移，另一份只满足不穿透，同一证明就不再适用。

## 12.1 两个方程共用的测试

沿用[第四章](04_periodic_velocity_and_pressure_reconstruction.md)的周期平面 $\mathbb T^2$ 与归一化面积。以 $(v,w)_2$ 表示 $L^2$ 内积；矩阵场内积按分量求和。设光滑周期场 $(U,P)$ 定义在 $[0,T]\times\mathbb T^2$ 上，其中 $U$ 无散并满足
$$
\partial_t U+(U\cdot\nabla)U+\nabla P=f.
$$
让 $u_\nu$ 满足同一周期区域上的 Navier–Stokes 方程，黏度 $\nu>0$，体力为 $f_\nu\in L^1(0,T;L^2)$。只要求 $u_\nu$ 为无散的能量弱解：它在 $L^\infty(0,T;L^2)\cap L^2(0,T;H^1)$，在 $[0,T]$ 弱 $L^2$ 连续且取初值 $u_{\nu,0}$，满足对无散光滑测试场的弱方程，并在几乎每个时刻 $t$ 满足
$$
\frac12\|u_\nu(t)\|_2^2+\nu\int_0^t\|\nabla u_\nu(s)\|_2^2ds
\le\frac12\|u_{\nu,0}\|_2^2+\int_0^t(f_\nu,u_\nu)_2\,ds .
$$
这是比较定理的假设，不在此重做能量解构造。无体力且零均值的能量解可用[第十章](10_energy_class_and_positive_time_smoothing.md)获得。

记 $w=u_\nu-U$、$w_0=u_{\nu,0}-U(0)$。如果 $u_\nu$ 也是光滑的，可把两个方程相减并直接乘 $w$。弱解未必许可这么做，但它始终可以用 $U$ 测试。

**命题 12.1（相对能量不等式）。** 对几乎每个 $t\in[0,T]$，
$$
\begin{aligned}
\frac12\|w(t)\|_2^2+\nu\int_0^t\|\nabla w\|_2^2ds
\le {}&\frac12\|w_0\|_2^2\\
&+\int_0^t \big[(f_\nu-f+\nu\Delta U,w)_2
                    -((w\cdot\nabla)U,w)_2\big]ds .
\end{aligned}
$$

**证明。** 在弱方程中以时间截断乘 $U$ 为测试，取时间截断极限。各时间被积项可积，弱连续性识别端点。具体得到
$$
\begin{aligned}
(u_\nu(t),U(t))_2-(u_{\nu,0},U(0))_2
=\int_0^t\big[
 (u_\nu,\partial_t U)_2
 +((u_\nu\cdot\nabla)U,u_\nu)_2
 -\nu(\nabla u_\nu,\nabla U)_2
 +(f_\nu,U)_2\big]\,ds .
\end{aligned}
$$
代入 $U$ 的方程，压力项与 $u_\nu$ 配对为零，因为 $u_\nu$ 无散。对流项于是为 $((w\cdot\nabla)U,u_\nu)_2$；其中与 $U$ 的配对等于 $(w,\nabla(|U|^2/2))_2=0$，故只留下 $((w\cdot\nabla)U,w)_2$。把 $u_\nu$ 的能量不等式和 $U$ 的能量等式相加，再减这个交叉等式，得
$$
\frac12\|w(t)\|_2^2+\nu\int_0^t(\nabla u_\nu,\nabla w)_2ds
\le\frac12\|w_0\|_2^2
+\int_0^t\big[(f_\nu-f,w)_2-((w\cdot\nabla)U,w)_2\big]ds .
$$
左边的梯度配对等于 $\|\nabla w\|_2^2+(\nabla U,\nabla w)_2$。周期分部积分把后一项移到右边成为 $(\nu\Delta U,w)_2$，得到命题。关键不是对弱解作额外求导，而是把所有跨解比较的导数交给了已知的光滑场。

## 12.2 线性黏度速率

写 $S_U=(DU+(DU)^\mathsf T)/2$，其中 $DU$ 是 $U$ 的空间导数矩阵。记
$$
L(t)=\sup_{x\in\mathbb T^2}\|S_U(t,x)\|_{\mathrm{op}},\qquad
A(t)=\int_0^t L(s)\,ds.
$$
只有 $S_U$ 进入误差伸长率，因为反对称矩阵的二次型为零。

**定理 12.2（周期区域的有限时无黏极限）。** 在上述假设下，对每个 $t\in[0,T]$，
$$
\|u_\nu(t)-U(t)\|_2
\le e^{A(t)}\left[
\|w_0\|_2+
\int_0^t e^{-A(s)}\|f_\nu(s)-f(s)+\nu\Delta U(s)\|_2ds
\right].
$$
初值及体力相同且固定时，这给出 $L^\infty(0,T;L^2)$ 误差 $O(\nu)$。若初值与体力也变动，只要 $\|w_0\|_2+\|f_\nu-f\|_{L^1(0,T;L^2)}\to0$，仍得到强收敛。

**证明。** 置 $r(t)=\|w(t)\|_2$ 及 $g(t)=\|f_\nu-f+\nu\Delta U\|_2$。舍去非负耗散并估计二次型，得 $r(t)^2\le r(0)^2+2\int_0^t(Lr^2+gr)$，起初是几乎处处成立。给右端加常数 $\epsilon>0$ 并记为 $Y_\epsilon(t)$；它绝对连续，且 $r\le\sqrt{Y_\epsilon}$ 几乎处处。于是
$$
\frac{d}{dt}\sqrt{Y_\epsilon}\le L\sqrt{Y_\epsilon}+g
$$
几乎处处成立。乘积分因子 $e^{-A(t)}$，积分后令 $\epsilon\downarrow0$。因 $w$ 弱连续，范数弱下半连续，可用好时刻趋近任意时刻，右端又连续，遂将估计延至整个区间。

同初值同体力时，即使不想把 $\Delta U$ 显式放进估计，也可停在原梯度形式，将 $\nu(\nabla u_\nu,\nabla U)_2$ 用 Young 不等式吸收一半黏性耗散。这样得到平方误差 $O(\nu\int_0^T\|\nabla U\|_2^2)$ 的界，但对光滑 $U$ 通常不及定理 12.2。也可看到为什么有壁时不能直接搬用此证明：Euler 比较场一般不是满足无滑移的合法测试场，不同边界条件之间的误差不能凭周期积分消失。

## 习题

<div data-mb-exercise="ch12-ex01">

**习题 12.1。** 对整数 $k\ge1$，令同一初值为 $(\sqrt2\sin(ky),0)$、两方体力为零。分别求 Euler 与 Navier–Stokes 流，并证明在任意固定 $t>0$，归一化 $L^2$ 误差除以 $\nu$ 的极限为 $k^2t$。

</div>

<div data-mb-exercise="ch12-ex02">

**习题 12.2。** 对固定一维 $h\in L^2(\mathbb T)$，取剪切初场 $(h(y),0)$，用一维热半群给出黏性流；以相同的时间不变剪切场为无黏解。证明两者在 $0\le t\le T$ 一致强收敛，并证明这个收敛对 $L^2$ 单位球并不一致。

</div>

<div data-mb-exercise="ch12-ex03">

**习题 12.3。** 取两个初速度都等于空间常向量，体力也为空间常向量、可以随时间变。写出具体比较公式，并给一组情形使定理 12.2 的界取等号。

</div>

<div data-mb-exercise="ch12-ex04">

**习题 12.4。** 取 $U=(\sin y,0)$。求定理中的 $L(t)$ 和 $\|\Delta U\|_2$，再写出同初值、同为零体力的误差界；与直接算出的误差比较。

</div>

<div data-mb-exercise="ch12-ex05">

**习题 12.5。** 令 $\nu=0$，把 $u_\nu$ 换成带相同体力、相同初值的弱 $L^2$ 连续 Euler 解，并要求它满足相应能量不等式。用相对能量方法证明只要光滑比较解 $U$ 存在，两份解就完全一样。陈述这个结论没有涉及哪两项存在性或唯一性问题。

</div>
