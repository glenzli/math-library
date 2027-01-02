# 第一百三十一章 实插值的 K 泛函、递减重排与 Lorentz 空间

算子的插值理论研究由两个端点空间上的有界性得到中间空间上的有界性。实插值方法利用和空间中的元素分解构造插值空间。分解代价的下确界定义 Peetre K 泛函。本章证明相应的算子插值估计，在典型的 $(L^1,L^\infty)$ 情形计算该泛函，并由递减重排刻画相应 Lorentz 空间及强、弱 Lebesgue 空间。

## 131.1 兼容 Banach 空间对及 K 泛函

设 $X_0,X_1$ 是连续嵌入同一 Hausdorff 拓扑向量空间的 Banach 空间。由这个公共空间定义 $X_0+X_1$ 及 $X_0\cap X_1$。对 $x\in X_0+X_1$、$t>0$ 定义
$$
K(t,x;X_0,X_1)=\inf_{x=x_0+x_1}(\|x_0\|_{X_0}+t\|x_1\|_{X_1}).
$$
在定义中，分解须满足 $x_i\in X_i$。对固定 $t>0$，$K(t,x)$ 有限非负且绝对齐次：对非零标量缩放分解并用其倒数缩放得到两个方向，零标量直接成立。三角不等式由合并两个近最优分解并令误差趋零得出。若 $K(t,x)=0$，可取分解序列 $x=x_{0,n}+x_{1,n}$ 使 $\|x_{0,n}\|_{X_0}+t\|x_{1,n}\|_{X_1}\to0$；因 $t>0$，两项各自趋零，由连续嵌入在公共空间也趋零，和为固定 $x$，Hausdorff 性推出 $x=0$。故 $K(t,\cdot)$ 为范数。关于 $t$，各分解的代价为斜率非负的仿射函数，故其下确界非减。对任意 $t,s>0$ 及 $0\le\alpha\le1$，每个仿射函数在 $(1-\alpha)t+\alpha s$ 的值至少为 $(1-\alpha)K(t,x)+\alpha K(s,x)$，再取下确界即得凹性。有限凹函数在开区间内连续。

对 $0<\theta<1$、$1\le q<\infty$，定义
$$
\|x\|_{\theta,q;K}=\left(\int_0^\infty (t^{-\theta}K(t,x))^q\frac{dt}{t}\right)^{1/q},
$$
若 $q=\infty$ 则定义为 $\sup_{t>0}t^{-\theta}K(t,x)$。由该量有限的元素组成实插值空间。由 K 泛函的范数性质和 Minkowski 不等式，可知该量定义范数；本章使用的插值结论无须预先证明一般兼容空间对的完备性。

## 131.2 实插值的算子有界性定理

设 $(Y_0,Y_1)$ 也是兼容 Banach 空间对，即连续嵌入某一公共 Hausdorff 拓扑向量空间。设 $T:X_0+X_1\to Y_0+Y_1$ 为线性算子，并且在两端分别满足 $\|Tx_i\|_{Y_i}\le M_i\|x_i\|_{X_i}$，$M_i>0$。关键在于两端作用必须相容，即来自同一个定义在和空间上的算子。对任意分解，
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
约定空集合的下确界为 $+\infty$。$d_f$ 非增且右连续（允许无穷值），因为当 $a_n\downarrow a$ 时，$\{|f|>a_n\}$ 单调增至 $\{|f|>a\}$，可用测度的下连续性。对每个 $a\ge0$ 和 $s>0$，若 $s\ge d_f(a)$，则 $a$ 为可行阈值，有 $f^*(s)\le a$。若 $s<d_f(a)$，由右连续性可取 $\varepsilon>0$ 使 $d_f(a+\varepsilon)>s$（即使 $d_f(a)=+\infty$ 也成立），再由单调性知所有不超过 $a+\varepsilon$ 的非负阈值均不可行，所以 $f^*(s)\ge a+\varepsilon>a$。因此 $\{s>0:f^*(s)>a\}=(0,d_f(a))$，从而 $f^*$ 非增且可测，并有
$$
|\{s>0:f^*(s)>a\}|=d_f(a).
$$
对 $p>0$，由分布函数积分恒等式 $u^p=\int_0^u p a^{p-1}\,da$ 及 Tonelli，
$$
\int_\Omega |f|^p\,d\mu=\int_0^\infty (f^*(s))^pds
=p\int_0^\infty a^{p-1}d_f(a)\,da .
$$
各式均允许积分值为无穷，且无需假设测度空间无原子。

## 131.4 L¹ 与 L∞ 的 K 泛函公式

**定理。** 若 $f\in L^1(\mu)+L^\infty(\mu)$，则任意 $t>0$ 有
$$
\boxed{K(t,f;L^1,L^\infty)=\int_0^t f^*(s)\,ds.}
$$
证明。给定分解 $f=g+h$，令 $a=\|h\|_\infty$，由反三角不等式得 $(|f|-a)_+\le|g|$ 几乎处处。故 $\|g\|_1+t\|h\|_\infty\ge J_t(a)$，其中
$$
J_t(a)=\int_\Omega(|f|-a)_+d\mu+ta=\int_a^\infty d_f(u)du+ta.
$$
反之，对任意 $a\ge0$ 若 $J_t(a)<\infty$，令 $h=\operatorname{sgn}(f)\min(|f|,a)$、$g=f-h$，实或复情形统一令 $\operatorname{sgn}(f)=f/|f|$ 在非零点成立、零点取零。于是 $\|h\|_\infty\le a$，且 $|g|=(|f|-a)_+$，故 $g\in L^1$，该分解代价至多 $J_t(a)$。由于 $f\in L^1+L^\infty$，任取原有分解，其有界部分范数作阈值时 $J_t$ 有限，故上述有限阈值集合非空。两方向结合得到 $K(t,f)=\inf_{a\ge0}J_t(a)$。

对每个 $a\ge0$，$J_t(a)=\int_0^a t\,du+\int_a^\infty d_f(u)du\ge\int_0^\infty\min(t,d_f(u))du$。由某个 $f=g+h$ 的分解，若 $u>\|h\|_\infty$，则 $d_f(u)\le\|g\|_1/(u-\|h\|_\infty)$，故 $d_f(u)\to0$，从而 $a=f^*(t)<\infty$。由定义及分布函数单调性，在 $0\le u<a$ 时 $d_f(u)>t$；若 $u>a$，则存在小于 $u$ 的可行阈值，故 $d_f(u)\le t$。单点 $u=a$ 不影响积分。因此 $J_t(a)$ 等于该下界；因已有某个有限的 $J_t$，所取 $J_t(a)$ 也有限，故截断确实给出可行分解。由非负函数的 Tonelli 定理和131.3节的重排等分布性质，
$$
\int_0^\infty\min(t,d_f(u))du=\int_0^t f^*(s)ds .
$$
证毕。证明无须在 $\Omega$ 中选取任意给定测度的子集，因此对于有原子的测度空间仍然成立。

例如 $f=A1_E$、$A>0$、$\mu(E)=m<\infty$，有 $f^*=A1_{(0,m)}$，故 $K(t,f)=A\min(t,m)$。比较该值与两个仅含一个端点分量的分解代价，即可验证最小代价为二者的较小值。

## 131.5 Lorentz 尺度与端点

设 $1<p<\infty$、$1\le q\le\infty$、$\theta=1-1/p$，定义平均重排 $f^{**}(t)=t^{-1}\int_0^t f^*(s)ds$。由上式，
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
$q=\infty$ 时用积分内各项的上确界控制积分的上确界，得到同一不等式。所有具有有限 Lorentz 量的可测函数都属于 $L^1+L^\infty$：对有限 $q$，在 $t\in[s/2,s]$ 上 $f^*(t)\ge f^*(s)$，因而 $L_{p,q}(f)^q\ge(\log2)(s/2)^{q/p}f^*(s)^q$；对 $q=\infty$，直接由定义估计。两者均给 $f^*(s)\le C s^{-1/p}$，从而 $\int_0^1 f^*(s)ds<\infty$。无需预先假设 $f\in L^1+L^\infty$：取有限阈值 $a=f^*(1)$，由分布函数的单调性和重排的定义，$u>a$ 时 $d_f(u)\le1$。因此由 Tonelli 及 131.3 的重排等分布性质，

$$
\int_a^\infty d_f(u)du\le\int_0^\infty\min(1,d_f(u))du=\int_0^1 f^*(s)ds<\infty.
$$

这就保证 131.4 中阈值截断的余项可积、截断部分本质有界，得到所需分解。

特别 $q=p$ 时，$L_{p,p}=\|f\|_p$，因此实插值空间与 $L^p$ 具有等价范数；$q=\infty$ 时 $L_{p,\infty}=\sup_t t^{1/p}f^*(t)=\sup_{a>0} a\,d_f(a)^{1/p}$，是常用的弱 $L^p$ 量。后一等式来自 $t<d_f(a)$ 时 $f^*(t)>a$，以及对每个 $f^*(t)>0$ 从下方取 $a\uparrow f^*(t)$。强和弱之间确有差别，例如在 $(0,1)$ 上 $f(x)=x^{-1/p}$，其弱 $L^p$ 量为 $1$，但强 $L^p$ 积分发散。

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

对 $f=A1_E$（$A$ 为任意实或复常数，$\mu(E)=m\in(0,\infty)$），在 $0<\theta<1$ 和 $1\le q\le\infty$ 下，精确计算 $\|f\|_{\theta,q;K}$；再举例区分强与弱 $L^p$（$1<p<\infty$）。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十一章)
