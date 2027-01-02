# 第一百一十二章　Hopf–Lax 半群与对数 Sobolev 不等式蕴含的运输熵界

第99章利用一维分位数函数的位移凸性建立运输熵不等式。本章采用适用于有限维紧凸域的方法：先研究 Hopf–Lax 下确界卷积及其 Hamilton–Jacobi 方程，再利用对数 Sobolev 不等式推导指数积分估计，最后通过相对熵的变分表示及 Kantorovich 对偶，建立平方 Wasserstein 距离的运输熵上界。

## 112.1 紧凸域上的 Hopf–Lax 半群

设 $K=[0,1]^d$，距离为欧氏距离。对 Lipschitz 函数 $\varphi:K\to\mathbb R$，定义
$$
Q_t\varphi(x)=\min_{y\in K}\left(\varphi(y)+\frac{|x-y|^2}{2t}\right),\quad t>0,\qquad
Q_0\varphi=\varphi .
$$
极小点的存在性来自 $K$ 紧致及目标函数连续。若 $\varphi$ 的 Lipschitz 常数为 $L_\varphi$，则对任意 $x$，取 $y=x$ 作为比较点得到上界 $Q_t\varphi(x)\le\varphi(x)$；另一方面
$$
\varphi(y)+|x-y|^2/(2t)\ge
\varphi(x)-L_\varphi|x-y|+|x-y|^2/(2t)
\ge\varphi(x)-tL_\varphi^2/2.
$$
因此
$$
\varphi-tL_\varphi^2/2\le Q_t\varphi\le\varphi,
$$
故在 $t\downarrow0$ 时一致收敛。

![绝对值势的 Hopf–Lax 下包络](assets/figures/ch112-hopf-lax-envelope.svg)

图112.1　取一维势函数 φ(y)=|y−1/2|、t=1/4 的精确例子：下包络在中间区间 [1/4,3/4] 为 2(x−1/2)²，外侧为 |x−1/2|−1/8。灰线仅表示三个固定候选点产生的抛物线，实际下包络取遍全区间的候选点。

对 $s,t>0$，下确界卷积满足 $Q_tQ_s\varphi=Q_{t+s}\varphi$。固定 $x,y$，对中间点 $z$ 最小化 $|x-z|^2/(2t)+|z-y|^2/(2s)$，无约束极小化问题的解 $z=(sx+ty)/(s+t)$ 在凸集 $K$ 中，最小值 $|x-y|^2/(2(s+t))$；进一步对 $y$ 最小化即得。从而得到半群恒等式。

当 $t$ 位于具有正下界的紧时间区间时，$Q_t\varphi$ 对空间与时间均局部 Lipschitz：每个待最小化的函数 $\varphi(y)+|x-y|^2/(2t)$ 的空间 Lipschitz 常数和时间导数绝对值分别可由 $\operatorname{diam}(K)/t$、$\operatorname{diam}(K)^2/(2t^2)$ 一致控制；对这些函数取逐点最小值后仍保持相同的 Lipschitz 界。在 $K$ 的内部对 $(x,t)$ 应用 Rademacher 定理，得到几乎处处存在全微分。

## 112.2 Hamilton–Jacobi 恒等式

在空间内点 $x$、正时间 $t$ 构成的联合可微点，任取极小点 $y_*$。函数
$$
G(x',t')=\varphi(y_*)+|x'-y_*|^2/(2t')
$$
对于所有允许的 $x',t'$ 均不小于 $Q_{t'}\varphi(x')$，且在 $(x,t)$ 取等号。由于两函数在此点可微，两函数之差在该点取得局部极小值零，故微分相等。因此（不需要在求导前假设极小点唯一；可微点上的接触等式对任意极小点成立）
$$
\nabla_x Q_t\varphi(x)=\frac{x-y_*}{t},\qquad
\partial_t Q_t\varphi(x)=-\frac{|x-y_*|^2}{2t^2},
$$
从而几乎处处
$$
\boxed{\partial_t Q_t\varphi=-\tfrac12|\nabla Q_t\varphi|^2.}
$$
即 Hamilton–Jacobi 方程。这里无需证明紧域边界上的可微性，因为下文的概率均关于 Lebesgue 测度绝对连续，边界是零测集。由上一节 Lipschitz 估计，以上导数在任意远离零时间的紧区间上一致有界，因此由 Fubini，固定几乎每个正时间，Hamilton–Jacobi 恒等式对于 $\mu$ 几乎每个空间点成立，可用于积分号下求导。

## 112.3 变参数指数积分不等式

设概率测度 $\mu$ 支撑于 $K$ 上、具有有界密度，并满足对数 Sobolev 不等式
$$
\operatorname{Ent}_\mu(f^2)\le\frac2\kappa\int|\nabla f|^2d\mu,\qquad \kappa>0
$$
对所有 Lipschitz $f$ 成立。第111章的乘积测度和其适当扰动是相应的例子。置 $a(t)=\kappa t$，并定义
$$
Z(t)=\int e^{a(t)Q_t\varphi}d\mu,\qquad
H(t)=\frac1{a(t)}\log Z(t),\quad t>0.
$$
在任意满足 $0<\delta<T$ 的紧时间区间上，$Q_t\varphi$ 关于时间和空间联合为 Lipschitz 函数且有界，在此区间参数 $a(t)$ 和 $Z(t)$ 均有严格正下界，因此 $Z,H$ 绝对连续，利用支配收敛定理及 Fubini 定理可在几乎每个 $t$ 对积分求导。令 $u_t=Q_t\varphi$，则
$$
\begin{aligned}
H'(t)&=\frac{a'}{a^2Z}\operatorname{Ent}_\mu(e^{au_t})
+\frac1Z\int e^{au_t}\partial_tu_t\,d\mu .
\end{aligned}
$$
该公式对应第110章的变指数范数导数公式。由于 $u_t$ Lipschitz，将对数 Sobolev 不等式应用于 $f=e^{au_t/2}$，得到
$$
\operatorname{Ent}_\mu(e^{au_t})
\le\frac{a^2}{2\kappa}\int e^{au_t}|\nabla u_t|^2d\mu .
$$
再用第112.2节几乎处处的 Hamilton–Jacobi 恒等式，
$$
H'(t)\le
\left(\frac{a'}{2\kappa}-\frac12\right)
\frac1Z\int e^{au_t}|\nabla u_t|^2d\mu=0.
$$
因此 $H(t)$ 非递增。因 $u_t\to\varphi$ 一致且统一有界，$Z(t)=1+\kappa t\int u_t d\mu+O(t^2)$，所以 $H(t)\to\int\varphi d\mu$ 在时间趋于零时。取 $t=1$，得到以下指数下确界卷积不等式
$$
\boxed{\int e^{\kappa Q_1\varphi}d\mu\le
\exp\left(\kappa\int\varphi\,d\mu\right).}
$$
该式也对任意连续 $\varphi$ 成立：紧立方体上的 Lipschitz 函数在一致范数下稠密，而 $Q_1$ 关于一致范数为 1-Lipschitz（每个候选值的差的绝对值不超过两函数的一致范数差），故可取一致极限（指数函数在统一有界值域上连续，积分同步收敛）。

## 112.4 由对偶推导运输熵不等式

设 $\nu$ 为 $K$ 上任意概率测度。若 $\nu$ 关于 $\mu$ 不绝对连续，或具有无穷相对熵，运输熵上界右端为无穷而自动成立；以下设 $\operatorname{Ent}(\nu|\mu)<\infty$。由第101章的相对熵变分表示，对所有连续函数 $h$，
$$
\int h\,d\nu-\log\int e^h d\mu\le\operatorname{Ent}(\nu|\mu).
$$
取 $h=\kappa Q_1\varphi$；因 $Q_1\varphi$ 连续有界，应用上一节的指数积分上界，得到
$$
\int Q_1\varphi\,d\nu-\int\varphi\,d\mu
\le\kappa^{-1}\operatorname{Ent}(\nu|\mu)
$$
对所有连续 $\varphi$ 成立。

对成本 $c(x,y)=|x-y|^2/2$，以 $x$ 为目标、$y$ 为源。Kantorovich 对偶（第83章）写作
$$
\frac12W_2(\mu,\nu)^2=
\sup_{\substack{u,v\in C(K)\\ u(x)+v(y)\le c(x,y)}}
\left(\int u\,d\nu+\int v\,d\mu\right).
$$
任取 $v=-\varphi$，逐点最大的可行势 $u$ 恰为 $Q_1\varphi$（因为每个 $y$ 均给出 $u(x)\le\varphi(y)+c(x,y)$，其下确界连续）。所以
$$
\frac12W_2(\mu,\nu)^2
=\sup_{\varphi\in C(K)}\left(\int Q_1\varphi\,d\nu-\int\varphi\,d\mu\right).
$$
结合前述对任意连续势成立的估计，得到
$$
\boxed{W_2(\mu,\nu)^2\le \frac2\kappa\operatorname{Ent}(\nu|\mu).}
$$
该 Talagrand 型运输熵不等式由对数 Sobolev 不等式推出，证明不依赖高维分位数表示。若已知 $\operatorname{Ent}_\mu(f^2)\le C\int|\nabla f|^2d\mu$ 且 $0<C<\infty$，取 $\kappa=2/C$，则常数为 $C$，即 $W_2^2\le C\operatorname{Ent}(\nu|\mu)$。

## 112.5 乘积测度及有界扰动下的运输熵界

设 $K=[0,1]^d$、$\mu=\otimes_{i=1}^d\mu_i$，$\mu_i\propto e^{-V_i}dx_i$ 且 $V_i''\ge\kappa>0$、各势函数光滑。由第111章可知乘积测度的对数 Sobolev 常数可取 $2/\kappa$，所以对于任一 $\nu$ 有
$$
W_2(\mu,\nu)^2\le2\operatorname{Ent}(\nu|\mu)/\kappa .
$$
这里运输成本为欧氏距离的平方，常数不随 $d$ 增加。若加入具有有界振荡的相互作用势 $W$ 并令 $\pi\propto e^{-W}\mu$，第111章给出对数 Sobolev 常数 $(2/\kappa)e^{\operatorname{osc}W}$。则
$$
W_2(\pi,\nu)^2\le \frac{2e^{\operatorname{osc}W}}{\kappa}\operatorname{Ent}(\nu|\pi).
$$
需要使用扰动后的参考概率作为相对熵分母；本证明不能将相对熵的参考测度替换为原乘积测度。与上一章一样，若振荡随维数增大，该上界也可能随维数增长。

## 112.6 习题

<div data-mb-exercise="ch112-ex01">

证明 Hopf–Lax 半群恒等式及 $Q_t\varphi$ 对 Lipschitz 初值的零时间一致收敛。

</div>
<div data-mb-exercise="ch112-ex02">

证明 $Q_t\varphi$ 在正时间局部 Lipschitz，并利用极小点处的微分接触关系证明 Hamilton–Jacobi 恒等式。

</div>
<div data-mb-exercise="ch112-ex03">

推导 $H(t)=(\kappa t)^{-1}\log\int e^{\kappa tQ_t\varphi}d\mu$ 的导数式，证明非递增及指数下确界卷积不等式。

</div>
<div data-mb-exercise="ch112-ex04">

利用相对熵变分和 Kantorovich 对偶从上一题推出平方 Wasserstein 距离的运输熵不等式，核对成本归一化常数。

</div>
<div data-mb-exercise="ch112-ex05">

写出具有统一正曲率的乘积概率以及其有界振荡扰动的运输熵不等式，解释维数无关性成立的条件。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十二章)
