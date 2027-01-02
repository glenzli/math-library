# 第一百三十一章 实插值的 K 泛函、递减重排与 Lorentz 空间

算子的插值理论研究由两个端点空间上的有界性得到中间空间上的有界性。实插值方法利用和空间中的元素分解构造插值空间。分解代价的下确界定义 Peetre K 泛函。本章证明相应的算子插值估计，在典型的 $(L^1,L^\infty)$ 情形计算该泛函，并由递减重排刻画相应 Lorentz 空间及强、弱 Lebesgue 空间。

## 131.1 两个空间与分解代价

设 $X_0,X_1$ 是连续嵌入同一 Hausdorff 拓扑向量空间的 Banach 空间。由这个公共空间定义 $X_0+X_1$ 及 $X_0\cap X_1$。对 $x\in X_0+X_1$、$t>0$ 定义
$$
K(t,x;X_0,X_1)=\inf_{x=x_0+x_1}(\|x_0\|_{X_0}+t\|x_1\|_{X_1}).
$$
分解中的各项分别属于所给端点空间，无须与 $x$ 具有相同的正则性。$K(t,x)$ 有限非负，关于 $x$ 齐次和次可加（对两个近似最优分解分别相加，再让近似误差趋零）。若 $K(t,x)=0$，则可取分解使 $\|x_0\|_{X_0}+\|x_1\|_{X_1}\to0$；由连续嵌入，两部分在公共空间中均趋零，由 Hausdorff 性知 $x=0$。因此 $K(t,\cdot)$ 是范数。它关于 $t$ 非减且凹，因为它是斜率非负的仿射函数族的下确界；可直接用每个仿射函数的凸组合值不小于两下确界的凸组合来验证凹性。因而该泛函在 $(0,\infty)$ 连续。

对 $0<\theta<1$、$1\le q<\infty$，定义
$$
\|x\|_{\theta,q;K}=\left(\int_0^\infty (t^{-\theta}K(t,x))^q\frac{dt}{t}\right)^{1/q},
$$
若 $q=\infty$ 则定义为 $\sup_{t>0}t^{-\theta}K(t,x)$。由该量有限的元素组成实插值空间。由 K 泛函的范数性质和 Minkowski 不等式，可知该量定义范数；本章使用的插值结论无须预先证明一般兼容空间对的完备性。

## 131.2 算子有界性的插值机制

设 $T:X_0+X_1\to Y_0+Y_1$ 为线性算子，并且在两端分别满足 $\|Tx_i\|_{Y_i}\le M_i\|x_i\|_{X_i}$，$M_i>0$。关键在于两端作用必须相容，即来自同一个定义在和空间上的算子。对任意分解，
$$
\begin{aligned}
K(t,Tx;Y_0,Y_1)
&\le\|Tx_0\|_{Y_0}+t\|Tx_1\|_{Y_1}\\
&\le M_0(\|x_0\|_{X_0}+(tM_1/M_0)\|x_1\|_{X_1}).
\end{aligned}
$$
取下确界，并作换元 $s=tM_1/M_0$ 计算插值范数，得到
$$
\boxed{\|Tx\|_{\theta,q;K(Y_0,Y_1)}
\le M_0^{1-\theta}M_1^\theta\,\|x\|_{\theta,q;K(X_0,X_1)}.}
$$
积分中的 $dt/t$ 在乘法尺度变换下保持不变，$q=\infty$ 的上确界的计算同理。若一个端点范数为零，可以先用任意正的上界代替它、再让上界趋零，仍可得到结论（在插值空间中该算子必为零）。这一证明仅使用端点有界性与分解估计。

下文计算经典端点空间对的 K 泛函，并据此识别相应实插值空间。

## 131.3 分布函数和递减重排

设 $(\Omega,\mu)$ 为 $\sigma$ 有限测度空间，$f$ 可测，令
$$
d_f(a)=\mu\{|f|>a\},\qquad
f^*(s)=\inf\{a\ge0:d_f(a)\le s\},\quad s>0
$$
（空集下确界取无穷）。其中 $d_f$ 非增；当 $a$ 从右侧趋于 $a_0$ 时，集合 $\{|f|>a\}$ 单调增至 $\{|f|>a_0\}$，故右连续（可取无穷值）。于是对任意 $a\ge0$，$f^*(s)>a$ 当且仅当 $s<d_f(a)$：若 $s\ge d_f(a)$ 则数值 $a$ 满足定义中的条件；反之若 $s<d_f(a)$，由右连续性可取某个大于 $a$ 的数值仍不满足条件，故下确界大于 $a$。因此在 Lebesgue 测度下，
$$
|\{s>0:f^*(s)>a\}|=d_f(a).
$$
对 $p>0$，由分布函数积分恒等式 $u^p=\int_0^u p a^{p-1}\,da$ 及 Tonelli，
$$
\int_\Omega |f|^p\,d\mu=\int_0^\infty (f^*(s))^pds
=p\int_0^\infty a^{p-1}d_f(a)\,da .
$$
各式均允许积分值为无穷，且无需假设测度空间无原子。

## 131.4 精确计算 K(t,f;L¹,L∞)

**定理。** 若 $f\in L^1(\mu)+L^\infty(\mu)$，则任意 $t>0$ 有
$$
\boxed{K(t,f;L^1,L^\infty)=\int_0^t f^*(s)\,ds.}
$$
证明。给定分解 $f=g+h$，令 $a=\|h\|_\infty$，由反三角不等式得 $(|f|-a)_+\le|g|$ 几乎处处。故 $\|g\|_1+t\|h\|_\infty\ge J_t(a)$，其中
$$
J_t(a)=\int_\Omega(|f|-a)_+d\mu+ta=\int_a^\infty d_f(u)du+ta.
$$
反之，对任意使积分有限的 $a\ge0$，令 $h=\operatorname{sgn}(f)\min(|f|,a)$、$g=f-h$，其中对复函数 $\operatorname{sgn}(f)=f/|f|$（零点取零）。则 $g\in L^1$、$h\in L^\infty$，代价不超过 $J_t(a)$。综上得 $K=\inf_{a\ge0}J_t(a)$。

对任何 $a$，$J_t(a)=\int_0^a t\,du+\int_a^\infty d_f(u)du\ge\int_0^\infty\min(t,d_f(u))du$。取 $a=f^*(t)$；该阈值有限（因为 $f=g+h$ 保证大阈值处的分布函数趋零），由定义与单调性，$u<a$ 时 $d_f(u)>t$、$u>a$ 时 $d_f(u)\le t$，故取该阈值即达到下界，其中单点的取值不影响积分。由 Tonelli 和重排分布性质，
$$
\int_0^\infty\min(t,d_f(u))du=\int_0^t f^*(s)ds .
$$
证毕。证明无须在 $\Omega$ 中选取任意给定测度的子集，因此对于有原子的测度空间仍然成立。

例如 $f=A1_E$、$A>0$、$\mu(E)=m<\infty$，有 $f^*=A1_{(0,m)}$，故 $K(t,f)=A\min(t,m)$。比较该值与两个仅含一个端点分量的分解代价，即可验证最小代价为二者的较小值。

## 131.5 Lorentz 尺度与端点

设 $1<p<\infty$、$\theta=1-1/p$，定义平均重排 $f^{**}(t)=t^{-1}\int_0^t f^*(s)ds$。由上式，
$$
t^{-\theta}K(t,f)=t^{1/p}f^{**}(t).
$$
通过 $f^*$ 定义 Lorentz 准范数
$$
L_{p,q}(f)=\left(\int_0^\infty[t^{1/p}f^*(t)]^q\frac{dt}{t}\right)^{1/q}
$$
（$q=\infty$ 取上确界）。由于 $f^*\le f^{**}$，有 $L_{p,q}\le\|f\|_{\theta,q;K}$。反之，由 $f^{**}(t)=\int_0^1 f^*(tv)dv$ 出发，应用 Minkowski 不等式及尺度换元得
$$
\|f\|_{\theta,q;K}
\le\int_0^1 v^{-1/p}dv\,L_{p,q}(f)
=\frac{p}{p-1}L_{p,q}(f),
$$
$q=\infty$ 直接交换上确界与积分即可。所有具有有限 Lorentz 量的可测函数都属于 $L^1+L^\infty$：例如在 $t\in[s/2,s]$ 上 $f^*(t)\ge f^*(s)$，从有限 $L_{p,q}$ 得 $f^*(s)\le C s^{-1/p}$，因而 $\int_0^1 f^*(t)dt<\infty$；由 131.4 的截断构造（以 $a=f^*(1)$）得适当分解。

特别 $q=p$ 时，$L_{p,p}=\|f\|_p$，因此实插值空间与 $L^p$ 具有等价范数；$q=\infty$ 时 $L_{p,\infty}=\sup_t t^{1/p}f^*(t)=\sup_a a\,d_f(a)^{1/p}$，是常用的弱 $L^p$ 量。后一等式来自 $t<d_f(a)$ 时 $f^*(t)>a$，以及对每个 $f^*(t)>0$ 从下方取 $a\uparrow f^*(t)$。强和弱之间确有差别，例如在 $(0,1)$ 上 $f(x)=x^{-1/p}$，其弱 $L^p$ 量为 $1$，但强 $L^p$ 积分发散。

## 习题

<div data-mb-exercise="ch131-ex01">

证明 $K(t,\cdot)$ 为范数及 $K(\cdot,x)$ 的单调性及凹性，并严格推导端点有界算子的插值界。

</div>
<div data-mb-exercise="ch131-ex02">

证明递减重排与原函数具有相同分布函数，继而证明分布函数积分 $L^p$ 恒等式（允许无穷值）。

</div>
<div data-mb-exercise="ch131-ex03">

通过任意分解及阈值截断证明 $K(t,f;L^1,L^\infty)$ 的精确公式，说明为什么不需要无原子假设。

</div>
<div data-mb-exercise="ch131-ex04">

用尺度不变的积分测度与 Minkowski 不等式证明 Lorentz 量的双边范数估计，包括 $q=\infty$ 的情形，并证明有限 Lorentz 量可推出 $L^1+L^\infty$ 分解。

</div>
<div data-mb-exercise="ch131-ex05">

对 $f=A1_E$（$\mu(E)=m\in(0,\infty)$）精确计算 $\|f\|_{\theta,q;K}$；再举例区分强与弱 $L^p$。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十一章)
