# 第一百一十二章　Hopf–Lax 半群与对数 Sobolev 不等式蕴含的运输熵界

第99章在一维通过分位函数和位移凸性得到了运输熵界。这里使用另一种可用于有限维积空间的方法：对测试势做 Hopf–Lax 下确界卷积，利用它满足的 Hamilton–Jacobi 方程及对数 Sobolev，推导一个指数积分不等式。再通过熵变分和 Kantorovich 对偶，即可得到平方 Wasserstein 距离与相对熵的控制。

## 112.1 紧凸域上的 Hopf–Lax

设 $K=[0,1]^d$，距离为 Euclidean 距离。对 Lipschitz 势 $\varphi:K\to\mathbb R$，定义
$$
Q_t\varphi(x)=\min_{y\in K}\left(\varphi(y)+\frac{|x-y|^2}{2t}\right),\quad t>0,\qquad
Q_0\varphi=\varphi .
$$
极小点存在由 $K$ 紧致及被积函数连续。若 $\varphi$ 的 Lipschitz 常数为 $L_\varphi$，则对任意 $x$，候选 $y=x$ 给上界 $Q_t\varphi(x)\le\varphi(x)$；另一方面
$$
\varphi(y)+|x-y|^2/(2t)\ge
\varphi(x)-L_\varphi|x-y|+|x-y|^2/(2t)
\ge\varphi(x)-tL_\varphi^2/2.
$$
因此
$$
\varphi-tL_\varphi^2/2\le Q_t\varphi\le\varphi,
$$
保证 $t\downarrow0$ 时一致收敛。

对 $s,t>0$，两次极小化满足 $Q_tQ_s\varphi=Q_{t+s}\varphi$。证明：固定 $x,y$，对中间点 $z$ 最小化 $|x-z|^2/(2t)+|z-y|^2/(2s)$，无约束极小点 $z=(sx+ty)/(s+t)$ 在凸集 $K$ 中，最小值 $|x-y|^2/(2(s+t))$；再对 $y$ 最小化即得。这解释了称 Hopf–Lax 半群的原因。

固定 $t$ 在正下界之外时，$Q_t\varphi$ 对空间与时间均局部 Lipschitz：每个候选函数 $\varphi(y)+|x-y|^2/(2t)$ 的空间 Lipschitz 常数和时间导数绝对值分别可由 $\operatorname{diam}(K)/t$、$\operatorname{diam}(K)^2/(2t^2)$ 一致控制；取最小仍保相同界。可在 $K$ 的内部对 $(x,t)$ 用 Rademacher 定理，知几乎处处存在全微分。

## 112.2 Hamilton–Jacobi 恒等式

在一个空间内点 $x$、正时间 $t$ 的可微点，选一个极小点 $y_*$。函数
$$
G(x',t')=\varphi(y_*)+|x'-y_*|^2/(2t')
$$
对所有 $x',t'$ 大于等于 $Q_{t'}\varphi(x')$，且在 $(x,t)$ 取等号。由于两函数在此点可微，差函数有局部极小零，故微分相等。因此（不必假设极小点唯一）
$$
\nabla_x Q_t\varphi(x)=\frac{x-y_*}{t},\qquad
\partial_t Q_t\varphi(x)=-\frac{|x-y_*|^2}{2t^2},
$$
从而几乎处处
$$
\boxed{\partial_t Q_t\varphi=-\tfrac12|\nabla Q_t\varphi|^2.}
$$
即 Hamilton–Jacobi 方程。紧域边界上的一般可微性不需要，因为下文的概率均绝对连续于 Lebesgue，边界是零测集。由上一节 Lipschitz 估计，以上导数在任意远离零时间的紧区间上一致有界，便于积分下微分。

## 112.3 变参数指数积分

设概率 $\mu$ 位于 $K$ 上、具有有界密度，且满足 LSI
$$
\operatorname{Ent}_\mu(f^2)\le\frac2\kappa\int|\nabla f|^2d\mu,\qquad \kappa>0
$$
对所有 Lipschitz $f$ 成立。第111章的乘积测度和其适当扰动是具体实例。置 $a(t)=\kappa t$，并定义
$$
Z(t)=\int e^{a(t)Q_t\varphi}d\mu,\qquad
H(t)=\frac1{a(t)}\log Z(t),\quad t>0.
$$
在任意 $0<\delta<T$ 上，$Q_t\varphi$ 联合 Lipschitz 且有界，故 $Z,H$ 绝对连续，由支配及 Fubini 在几乎每个 $t$ 可微分。令 $u_t=Q_t\varphi$，则
$$
\begin{aligned}
H'(t)&=\frac{a'}{a^2Z}\operatorname{Ent}_\mu(e^{au_t})
+\frac1Z\int e^{au_t}\partial_tu_t\,d\mu .
\end{aligned}
$$
这是第110章变指数公式的另一形式。由于 $u_t$ Lipschitz，对数 Sobolev 可用于 $f=e^{au_t/2}$，给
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
因此 $H(t)$ 非递增。因 $u_t\to\varphi$ 一致且统一有界，$Z(t)=1+\kappa t\int u_t d\mu+O(t^2)$，所以 $H(t)\to\int\varphi d\mu$ 于零端。取 $t=1$，得到指数下确界卷积不等式
$$
\boxed{\int e^{\kappa Q_1\varphi}d\mu\le
\exp\left(\kappa\int\varphi\,d\mu\right).}
$$
该式也对任意连续 $\varphi$ 成立：紧立方体上的 Lipschitz 函数一致稠密，而 $Q_1$ 关于一致范数为 1-Lipschitz（候选值的一致差不超过势函数最大差），故取一致极限即可。

## 112.4 运输熵界的对偶导出

设 $\nu$ 为 $K$ 上任意概率。若 $\nu$ 不绝对连续于 $\mu$ 或相对熵无穷，运输熵上界右端为无穷而自动成立；以下设 $\operatorname{Ent}(\nu|\mu)<\infty$。第101章的熵变分给对所有连续 $h$，
$$
\int h\,d\nu-\log\int e^h d\mu\le\operatorname{Ent}(\nu|\mu).
$$
取 $h=\kappa Q_1\varphi$；因 $Q_1\varphi$ 连续有界，且上一节控制指数积分，所以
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
给任意 $v=-\varphi$，最大可行 $u$ 恰为 $Q_1\varphi$（因每个 $y$ 都给 $u(x)\le\varphi(y)+c(x,y)$，其下确界连续）。所以
$$
\frac12W_2(\mu,\nu)^2
=\sup_{\varphi\in C(K)}\left(\int Q_1\varphi\,d\nu-\int\varphi\,d\mu\right).
$$
结合之前的统一界，得到
$$
\boxed{W_2(\mu,\nu)^2\le \frac2\kappa\operatorname{Ent}(\nu|\mu).}
$$
这条 Talagrand 型运输熵不等式从 LSI 推出，不需要在高维情形建立一维分位函数式。若只知道 $\operatorname{Ent}_\mu(f^2)\le C\int|\nabla f|^2d\mu$，取 $\kappa=2/C$，则常数为 $C$，即 $W_2^2\le C\operatorname{Ent}(\nu|\mu)$。

## 112.5 乘积和有界作用的证书

设 $K=[0,1]^d$、$\mu=\otimes_{i=1}^d\mu_i$，$\mu_i\propto e^{-V_i}dx_i$ 且 $V_i''\ge\kappa>0$、各势光滑。第111章给积测度 LSI 常数 $2/\kappa$，所以对于任一 $\nu$ 有
$$
W_2(\mu,\nu)^2\le2\operatorname{Ent}(\nu|\mu)/\kappa .
$$
这里运输成本为 Euclidean 距离平方，常数没有随 $d$ 增加。若加入有界振荡作用 $W$ 并令 $\pi\propto e^{-W}\mu$，第111章给 LSI 常数 $(2/\kappa)e^{\operatorname{osc}W}$。则
$$
W_2(\pi,\nu)^2\le \frac{2e^{\operatorname{osc}W}}{\kappa}\operatorname{Ent}(\nu|\pi).
$$
需要使用扰动后的参考概率作为相对熵分母；将熵误写回原乘积参考概率并不由当前证明推出。与上一章一样，若振荡随维数增大，所得证书也会损失维数独立性。

## 习题

<div data-mb-exercise="ch112-ex01">

证明 Hopf–Lax 半群恒等式及 $Q_t\varphi$ 对 Lipschitz 初值的零时间一致收敛。

</div>
<div data-mb-exercise="ch112-ex02">

证明 $Q_t\varphi$ 在正时间局部 Lipschitz，并利用微分接触论证 Hamilton–Jacobi 恒等式。

</div>
<div data-mb-exercise="ch112-ex03">

推导 $H(t)=(\kappa t)^{-1}\log\int e^{\kappa tQ_t\varphi}d\mu$ 的导数式，证明非递增及指数下确界卷积不等式。

</div>
<div data-mb-exercise="ch112-ex04">

利用相对熵变分和 Kantorovich 对偶从上一题推出平方 Wasserstein 的运输熵界，核对成本归一化常数。

</div>
<div data-mb-exercise="ch112-ex05">

写出具有统一正曲率的乘积概率以及其有界振荡扰动的运输熵证书，解释维数独立性成立的条件。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十二章)
