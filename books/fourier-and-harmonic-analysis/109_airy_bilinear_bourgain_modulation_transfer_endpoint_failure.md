# 第一百零九章 Airy 双线性 Bourgain 调制转移与临界时间指数失败

上一章通过频率几何的精确 Jacobian 得到自由 Airy 双线性估计。求解非线性演化时，函数通常不是一条自由波，而是许多稍有时间频率偏移的自由波的叠加。本章把估计推广到 Bourgain 时空空间，再构造自由双线性波的尺度集中，证明临界调制指数的失败并非仅是积分证明中的形式障碍。

## 109.1 调制分解与可积自由波叠加

对时空函数 $u(t,x)$，用酉二维 Fourier 变换（频率记为 $\tau,\xi$），定义
$$
\|u\|_{X^{0,b}}^2=\iint
\langle\tau-\xi^3\rangle^{2b}|\widehat u(\tau,\xi)|^2d\tau d\xi,\qquad
\langle\lambda\rangle=(1+\lambda^2)^{1/2}.
$$
一般 $X^{s,b}$ 还在积分中乘 $\langle\xi\rangle^{2s}$，本章只使用 $s=0$。定义自由初值切片 $f_\lambda$ 由 $\widehat f_\lambda(\xi)=\widehat u(\xi^3+\lambda,\xi)$ 确定。按 $\tau=\xi^3+\lambda$ 换元得
$$
u(t,x)=(2\pi)^{-1/2}\int e^{it\lambda}U(t)f_\lambda(x)d\lambda,\qquad
\|u\|_{X^{0,b}}^2=\int\langle\lambda\rangle^{2b}\|f_\lambda\|_2^2d\lambda .
$$
先对光滑紧支撑的时空 Fourier 密度证明这些式子，再以 $X^{0,b}$ 范数逼近。若 $b>1/2$，令
$$
C_b=\left(\int_{\mathbb R}\langle\lambda\rangle^{-2b}d\lambda\right)^{1/2}
=\left(\frac{\sqrt\pi\Gamma(b-1/2)}{\Gamma(b)}\right)^{1/2}<\infty .
$$
Gamma 表达式由 $(1+\lambda^2)^{-b}=\Gamma(b)^{-1}\int_0^\infty t^{b-1}e^{-t(1+\lambda^2)}dt$ 及 Tonelli、Gaussian 积分得到。Cauchy–Schwarz 使
$$
\int\|f_\lambda\|_2d\lambda\le C_b\|u\|_{X^{0,b}}.
$$
因此上述时域积分实际上给出连续有界的 $L^2_x$ 值函数：每个自由波在 $L^2_x$ 中随时间连续，统一主控为 $\|f_\lambda\|_2$，故可用 Bochner 积分及支配收敛。其作为分布的时空 Fourier 变换正是原密度，说明它提供 $X^{0,b}$ 中的真实时间代表。

## 109.2 双线性转移

令 $\mathfrak B(u,v)$ 为逐时间施加的空间双线性乘子，符号是第108章的
$$
J(\xi,\eta)^{1/2}=\sqrt{3|\xi^2-\eta^2|},
$$
即
$$
\mathfrak B(u,v)(t,x)=\frac1{2\pi}\iint
e^{ix(\xi+\eta)}J(\xi,\eta)^{1/2}
\widehat u_x(t,\xi)\widehat v_x(t,\eta)d\xi d\eta,
$$
其中帽标只表示空间 Fourier。先从光滑紧支撑时空频谱的 $u,v$ 考虑，此时相关积分与变换均可逐项解释。若 $f_\lambda,g_\mu$ 分别为两者的调制切片，由上一节，
$$
\mathfrak B(u,v)(t,x)
=\frac1{2\pi}\iint e^{it(\lambda+\mu)}
\mathcal B(f_\lambda,g_\mu)(t,x)d\lambda d\mu .
$$
这里 $\mathcal B$ 是第108章对自由初值定义的加权时空波。时间调制因子模为一，故 $L^2_{t,x}$ 范数不变。Minkowski 与第108章加权恒等式施用，
$$
\begin{aligned}
\|\mathfrak B(u,v)\|_2
&\le\frac{\sqrt2}{2\pi}
\left(\int\|f_\lambda\|_2d\lambda\right)
\left(\int\|g_\mu\|_2d\mu\right)\\
&\le\frac{\sqrt2 C_b^2}{2\pi}\|u\|_{X^{0,b}}\|v\|_{X^{0,b}}.
\end{aligned}
$$
因此 $b>1/2$ 时双线性算子唯一连续延拓到整个 $X^{0,b}\times X^{0,b}$。通过光滑紧支撑时空频谱逼近，所得定义与光滑乘子公式相符；也可按双调制积分在 $L^2_{t,x}$ 中直接解释。若两函数的空间频段不交，则自由切片的配对全为零，前面常数 $\sqrt2$ 可以去掉。

同样，如果两空间支撑分别处于 $|\xi|\le N/2$ 与 $|\eta|\ge N$，可用第108章无权低高频估计代替加权估计，得到
$$
\boxed{\|uv\|_{L^2_{t,x}}\le\frac{C_b^2}{2\pi}\frac{2}{3N}
\|u\|_{X^{0,b}}\|v\|_{X^{0,b}}.}
$$
可用同支撑的有界紧频谱近似来延拓（不必让支撑人为扩大）。当 $b>1/2$，其时间代表属于 $C_t L^2_x$，所以乘积在每个有限时空区间的积分意义下，确与双线性延拓一致：乘积在 $L^1_x$ 按时间一致趋近，而估计给 $L^2_{t,x}$ 收敛，两种分布极限一致。

## 109.3 为什么临界调制指数的失败是实际的

上面的转移需要 $C_b<\infty$，这在 $b=1/2$ 形式发散。但积分发散本身还不能排除用更精细证明取得该端点。我们构造确切的端点反例。

选取两组非零 Schwartz 初值 $f,g$，傅里叶支撑光滑紧致且不交（例如各在 $(1,2)$ 与 $(3,4)$）。由第108章，$B(t,x)=\mathcal B(f,g)(t,x)$ 的全时空 $L^2$ 范数严格正且有限；可取 $T_0>0$ 使
$$
\int_{|t|\le T_0}\int_{\mathbb R}|B(t,x)|^2dxdt=c_0>0.
$$
对 $R>0$ 令 $f_R(x)=R^{1/2}f(Rx),g_R(x)=R^{1/2}g(Rx)$，保持初始 $L^2$ 范数，且 Fourier 侧 $\widehat f_R(\xi)=R^{-1/2}\widehat f(\xi/R)$。Airy 相位为三次，权 $J^{1/2}$ 为一次齐次，直接换元得
$$
\mathcal B(f_R,g_R)(t,x)=R^2 B(R^3t,Rx).
$$
于是整个 $L^2_{t,x}$ 能量保持，而且质量 $c_0$ 压缩到 $|t|\le T_0/R^3$ 内。

接下来构造时间调制函数。对 $L>4$ 取 $0\le\chi_L\le1$ 的光滑函数，支撑于 $[1,2L]$，在 $[2,L]$ 恒为一。定义
$$
\widehat\psi_L(\lambda)=\frac{\chi_L(\lambda)}{\lambda\sqrt{\log L}}.
$$
这是光滑紧支撑频谱；其时间 $H^{1/2}$ 范数平方为
$$
\|\psi_L\|_{H^{1/2}}^2=\frac1{\log L}\int_1^{2L}
\langle\lambda\rangle\lambda^{-2}\chi_L(\lambda)^2d\lambda\le C,
$$
因为在 $\lambda\ge1$ 有 $\langle\lambda\rangle\le\sqrt2\lambda$。但时间足够短时，调制函数叠加几乎同相：对 $|t|\le1/(4L)$，有 $|t\lambda|\le1/2$ 对所有支撑频率成立，故
$$
|\psi_L(t)|\ge\operatorname{Re}\psi_L(t)
\ge (2\pi)^{-1/2}\frac{\cos(1/2)}{\sqrt{\log L}}\int_2^L\frac{d\lambda}{\lambda}
\ge c\sqrt{\log L}.
$$
这里 $\psi_L$ 可以复值，不需要偶频率对称。

令
$$
u_L(t,x)=\psi_L(t)U(t)f_R(x),\qquad
v_L(t,x)=\psi_L(t)U(t)g_R(x),\qquad R^3\ge4LT_0 .
$$
其时空 Fourier 密度分别精确为 $\widehat\psi_L(\tau-\xi^3)\widehat f_R(\xi)$ 与相应的 $g_R$ 密度，所以
$$
\|u_L\|_{X^{0,1/2}}=\|\psi_L\|_{H^{1/2}}\|f\|_2,\qquad
\|v_L\|_{X^{0,1/2}}=\|\psi_L\|_{H^{1/2}}\|g\|_2,
$$
均一致有界。因为 $\mathfrak B$ 只对空间频率施加乘子，$\mathfrak B(u_L,v_L)=\psi_L^2\mathcal B(f_R,g_R)$，故
$$
\|\mathfrak B(u_L,v_L)\|_2^2
\ge c^4(\log L)^2\int_{|t|\le T_0/R^3}\int|\mathcal B(f_R,g_R)(t,x)|^2dxdt
=c^4 c_0(\log L)^2 .
$$
由此范数至少以 $\log L$ 发散，证明 $b=1/2$ 时不存在全局频率统一的加权双线性估计。$u_L,v_L$ 的时空 Fourier 密度光滑紧支撑，因此反例可以取 Schwartz 函数，不是分布端点定义导致的假象。对于 $b<1/2$，$X^{0,b}$ 范数不超过 $X^{0,1/2}$ 范数，同一反例也排除统一估计。

## 109.4 有限调制带上的对数代价

临界情形若预先限制整个调制 $|\tau-\xi^3|\le L$，仍可证明带对数代价的转移：若 $L\ge2$，则
$$
\int_{-L}^L\langle\lambda\rangle^{-1}d\lambda
=2\log(L+\sqrt{1+L^2})\le C\log L.
$$
所以在第2节的双重 Minkowski 中，各调制切片的 $L^1_\lambda L^2_\xi$ 账本分别多出 $O(\sqrt{\log L})$，若两函数都限制在同一尺度的调制带，得到
$$
\|\mathfrak B(u,v)\|_2\le C(\log L)\|u\|_{X^{0,1/2}}\|v\|_{X^{0,1/2}}.
$$
上一节反例的调制限于 $[1,2L]$，同时保持两个输入范数有界而输出 $\gtrsim\log L$，故这个对数幂次实际最优。这里使用 $L$ 与 $2L$ 的常数比例不改变对数量级。

这一结果还表明，只限制调制带而不限制空间频率，临界时间指数处的常数必随调制带增长。若另有空间频率限制或具体非线性结构，可能取得不同端点估计，但不能未经证明把它们套用为整空间统一的上式。

## 习题

<div data-mb-exercise="ch109-ex01">

证明调制分解、$X^{0,b}$ 切片范数恒等式及 $b>1/2$ 的调制 $L^1$ 控制，求出 $C_b$ 的 Gamma 表达式。

</div>
<div data-mb-exercise="ch109-ex02">

使用 Minkowski 与第108章加权恒等式推导双线性转移，并给出空间低高频乘积的同样改善。

</div>
<div data-mb-exercise="ch109-ex03">

证明 Airy 加权双线性波在初值 $L^2$ 归一化空间缩放下的时空尺度恒等式及局部时间质量集中。

</div>
<div data-mb-exercise="ch109-ex04">

构造临界 $H^{1/2}$ 时间函数，核对范数有界与短时间 $\sqrt{\log L}$ 振幅；与上题集中结合证明双线性估计端点失败。

</div>
<div data-mb-exercise="ch109-ex05">

证明有限调制带临界 $X^{0,1/2}$ 上的对数代价界及其 $\log L$ 幂次锐性，指出为何同一反例排除所有 $b<1/2$ 的统一估计。

</div>

[本章习题解答](SOLUTIONS.md#第一百零九章)
