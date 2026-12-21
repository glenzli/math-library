# 第九章　Sobolev 嵌入与 Poincaré 不等式

在两端固定的弦上，斜率的平方积分足以控制位移的平方积分。把弦换成一片边缘固定的薄膜，还能只靠一阶导数控制位移吗？如果薄膜上的位移集中到一个很小的区域里，平方积分可能不大，峰值却已经很高。这时还可以问得细一点：一阶导数控制了比平方更高的哪些幂次，又从哪一个指数开始控制不了？

两类估计回答不同的问题。零边界 Poincaré 不等式用几何宽度控制原来的 $L^p$ 范数；全空间 Sobolev 不等式通过多个方向的导数得到更高的可积指数。把两者的前提分开，才能知道什么时候可以在弱方程中只用梯度范数。

## 9.1 零边界如何变成梯度界

沿用[第八章](08_weak_derivatives_and_sobolev_spaces.md)的记号。对非空开集 $\Omega\subseteq\mathbb R^d$ 和 $1\le p<\infty$，记
$$
G_p(u;\Omega)=\left(\sum_{j=1}^d\|D_j u\|_{L^p(\Omega)}^p\right)^{1/p}.
$$
它是各弱偏导的合并范数，与 $\|u\|_{W^{1,p}}^p=\|u\|_p^p+G_p(u;\Omega)^p$ 的约定一致。$p=2$ 时，$G_2(u;\Omega)^2=\int_\Omega|\nabla u|^2$。以下省略范数下标中的域，只在需要区分时写出。

**引理 9.1（零边界空间的零延拓）。** 若 $u\in W^{1,p}_0(\Omega)$，则在 $\mathbb R^d\setminus\Omega$ 上取零的延拓 $\widetilde u$ 属于 $W^{1,p}(\mathbb R^d)$，其弱偏导数是各 $D_j u$ 的零延拓。因而零延拓保持函数和梯度的范数。

**证明。** 由 $W^{1,p}_0(\Omega)$ 的定义，取 $\varphi_n\in C_c^\infty(\Omega)$ 收敛到 $u$ 于 $W^{1,p}(\Omega)$。每个 $\varphi_n$ 的支撑紧且留在 $\Omega$ 内，它的零延拓在全空间仍光滑，偏导也恰好是原偏导的零延拓。它们在全空间的 $W^{1,p}$ 范数下构成 Cauchy 列，因为对差函数这个范数与在 $\Omega$ 上相同。由定理 8.6 完备性，极限 $U$ 属于 $W^{1,p}(\mathbb R^d)$。它在 $L^p$ 中等于 $\widetilde u$，而各导数极限在 $L^p$ 中等于 $D_j u$ 的零延拓。证毕。

**定理 9.2（有宽度限制的零边界 Poincaré 不等式）。** 若 $\Omega\subseteq\{x\in\mathbb R^d:a<x_1<b\}$，$-\infty<a<b<\infty$，令 $\ell=b-a$。则对每个 $u\in W^{1,p}_0(\Omega)$，
$$
\|u\|_{L^p(\Omega)}
\le \ell\|D_1u\|_{L^p(\Omega)}
\le \ell G_p(u;\Omega).
$$
这里不要求域在其他方向有界。

**证明。** 先取 $\varphi\in C_c^\infty(\Omega)$，用同一记号表示其全空间零延拓。固定其余坐标 $x'=(x_2,\ldots,x_d)$，有 $\varphi(a,x')=0$，故
$$
|\varphi(x_1,x')|
\le\int_a^b|\partial_1\varphi(t,x')|\,dt
\le\ell^{1-1/p}\left(\int_a^b|\partial_1\varphi(t,x')|^p\,dt\right)^{1/p}.
$$
第一步是沿直线的微积分基本定理，第二步是 Hölder，$p=1$ 时就是前一步。取 $p$ 次幂，先沿 $x_1\in(a,b)$ 积分，再对 $x'$ 积分，得到 $\|\varphi\|_p^p\le\ell^p\|\partial_1\varphi\|_p^p$。延拓在 $\Omega$ 外的各项都为零，所以两边可在 $\Omega$ 上计算；$d=1$ 时没有第二次坐标积分。最后用 $C_c^\infty(\Omega)$ 中的列收敛到 $u$ 于 $W^{1,p}$，在不等式中取极限即得结论。

这把第六章在有界区间上的估计推广到了高维。对于有限宽度的域，$G_2$ 在 $H_0^1(\Omega)$ 上与完整的 $H^1$ 范数等价，从而内积 $\int_\Omega\nabla u\cdot\nabla v$ 也使其成为 Hilbert 空间。这是能量方法能只用梯度的一项理由。若不加零边界条件，常函数在有界非空域上就能否定此式，不能把它和减去平均值以后的另一类 Poincaré 不等式混用。

## 9.2 每个方向各给一次控制

现在取 $d\ge2$，先不限制定义域的宽度。有界支撑函数可以沿每个坐标方向从远处积分到当前位置。不同方向得到的是不同的估计；难点是如何在积分时把它们合在一起，而不是只保留其中一个。

对 $x=(x_1,\ldots,x_d)$，记 $\widehat x_j$ 为删去第 $j$ 个坐标后得到的向量。

**引理 9.3（逐坐标的乘积估计）。** 设 $g_j\ge0$ 是 $\mathbb R^{d-1}$ 上的可积函数，使用 $g_j(\widehat x_j)$ 将它视为不依赖 $x_j$ 的函数。则
$$
\int_{\mathbb R^d}\prod_{j=1}^d g_j(\widehat x_j)^{1/(d-1)}\,dx
\le
\prod_{j=1}^d\left(\int_{\mathbb R^{d-1}}g_j\right)^{1/(d-1)}.
$$

**证明。** $d=2$ 时，被积函数是 $g_1(x_2)g_2(x_1)$，两变量的积分直接分开。对 $d\ge3$ 假设较低一维的结论成立，记 $x'=(x_1,\ldots,x_{d-1})$。先在 $x_d$ 中积分；$g_d(x')$ 无须参与这次积分，其余 $d-1$ 项用同一指数 $d-1$ 的 Hölder 不等式，得到
$$
\int_{\mathbb R}\prod_{j<d}g_j(\widehat x_j)^{1/(d-1)}\,dx_d
\le \prod_{j<d}G_j(\widehat{x'}_j)^{1/(d-1)},
\quad
G_j(\widehat{x'}_j)=\int_{\mathbb R}g_j(\widehat x_j)\,dx_d.
$$
由 Tonelli，$G_j$ 在 $\mathbb R^{d-2}$ 上可积，且 $\int G_j=\int g_j$。再在 $x'$ 中对 $g_d^{1/(d-1)}$ 和上面这个乘积用共轭指数 $d-1,(d-1)/(d-2)$ 的 Hölder，得到
$$
\left(\int g_d\right)^{1/(d-1)}
\left(\int_{\mathbb R^{d-1}}
          \prod_{j<d}G_j(\widehat{x'}_j)^{1/(d-2)}\,dx'\right)^{(d-2)/(d-1)}.
$$
括号内正是低一维的同一情形，归纳假设将它控制为 $\prod_{j<d}(\int G_j)^{1/(d-2)}$。代回并化简幂次，即得结论。证毕。

**命题 9.4（$p=1$ 的 Sobolev 界）。** 若 $u\in C_c^1(\mathbb R^d)$、$d\ge2$，则
$$
\|u\|_{L^{d/(d-1)}(\mathbb R^d)}
\le \prod_{j=1}^d\|\partial_j u\|_{L^1(\mathbb R^d)}^{1/d}
\le \frac1d G_1(u;\mathbb R^d).
$$

**证明。** 固定 $\widehat x_j$，沿第 $j$ 个坐标从足够远的地方积分。紧支撑使起点值为零，所以
$$
|u(x)|\le g_j(\widehat x_j),
\qquad
g_j(\widehat x_j)=\int_{\mathbb R}|\partial_j u(x_1,\ldots,t,\ldots,x_d)|\,dt.
$$
这对每个 $j$ 都成立。将 $d$ 个估计相乘后取 $1/(d-1)$ 次幂，得到 $|u(x)|^{d/(d-1)}\le\prod_j g_j(\widehat x_j)^{1/(d-1)}$。对全空间积分，用引理 9.3，再取 $(d-1)/d$ 次幂，就得到第一个不等式。这里 $\int g_j=\|\partial_j u\|_1$，由 Tonelli 保证。第二个不等式是几何平均不超过算术平均。

## 9.3 从一阶积分到临界指数

**定理 9.5（全空间的 Sobolev 嵌入）。** 设 $d\ge2$、$1\le p<d$。令
$$
p^*=\frac{dp}{d-p},\qquad \gamma=\frac{p(d-1)}{d-p},\qquad
C_{d,p}=\gamma d^{-1/p}.
$$
则对每个 $u\in W^{1,p}(\mathbb R^d)$，
$$
\|u\|_{L^{p^*}(\mathbb R^d)}\le C_{d,p}\,G_p(u;\mathbb R^d).
$$

**证明。** 先取 $u\in C_c^\infty(\mathbb R^d)$。若 $p=1$，这就是命题 9.4，因为 $\gamma=1$。设 $1<p<d$，令 $p'=p/(p-1)$。此时 $\gamma>1$，所以 $v=|u|^\gamma$ 为 $C_c^1$，在 $u=0$ 处也可使用链式法则，导数为零。由
$$
\frac{\gamma d}{d-1}=p^*,\qquad
(\gamma-1)p'=p^*
$$
及 Hölder 不等式，有
$$
\|v\|_{d/(d-1)}=\|u\|_{p^*}^{\gamma},\qquad
\|\partial_j v\|_1
\le\gamma\,\|u\|_{p^*}^{\gamma-1}\|\partial_j u\|_p.
$$
将这两个关系代入命题 9.4 的求和上界，得
$$
\|u\|_{p^*}^\gamma
\le \frac{\gamma}{d}\|u\|_{p^*}^{\gamma-1}
      \sum_{j=1}^d\|\partial_j u\|_p.
$$
若 $\|u\|_{p^*}=0$，结论即成立；否则约去其 $\gamma-1$ 次幂。再把有限求和用 Hölder 控制为 $d^{1-1/p}G_p(u;\mathbb R^d)$，得到所需的常数。

对一般 $u\in W^{1,p}(\mathbb R^d)$，由命题 8.7 取 $u_n\in C_c^\infty(\mathbb R^d)$ 在 $W^{1,p}$ 中收敛到 $u$。把刚证明的不等式用在 $u_n-u_m$ 上，可知 $(u_n)$ 在 $L^{p^*}$ 中也是 Cauchy 列，设其极限为 $v$。对每个有界球 $B$，由 $p^*>p$ 和 Hölder，$L^{p^*}(B)$ 收敛蕴含 $L^p(B)$ 收敛；故 $u_n$ 在 $B$ 上的 $L^p$ 极限既是 $u$ 又是 $v$。用可数个球覆盖全空间，得到 $u=v$ 几乎处处。最后在已有的不等式中取极限，得到结论。

这个指数可以用尺度核对。若 $u_\lambda(x)=u(\lambda x)$（$\lambda>0$），则对有限 $q\ge1$，
$$
\|u_\lambda\|_q=\lambda^{-d/q}\|u\|_q,\qquad
G_p(u_\lambda;\mathbb R^d)=\lambda^{1-d/p}G_p(u;\mathbb R^d).
$$
若想在全空间对所有紧支撑光滑函数都用同一个常数作 $\|u\|_q\le C G_p(u;\mathbb R^d)$ 的估计，左右两个指数必须相等，否则固定一个非零函数，仅让 $\lambda$ 向零或无穷移动就会违背估计。解得 $1/q=1/p-1/d$。尺度只能检验哪个指数可能成立；在这个指数上真的有界，仍需以上证明。

## 9.4 放回有边界的域

**推论 9.6（零边界的 Sobolev 与有限体积估计）。** 设 $\Omega\subseteq\mathbb R^d$ 非空开、$d\ge2$、$1\le p<d$。对每个 $u\in W^{1,p}_0(\Omega)$，
$$
\|u\|_{L^{p^*}(\Omega)}\le C_{d,p}\,G_p(u;\Omega).
$$
若还满足 $|\Omega|<\infty$，则
$$
\|u\|_{L^p(\Omega)}\le C_{d,p}|\Omega|^{1/d}\,G_p(u;\Omega).
$$

**证明。** 由引理 9.1 将 $u$ 零延拓到全空间，并对其使用定理 9.5。它的 $L^{p^*}$ 范数和梯度范数分别等于 $\Omega$ 上的对应范数，由此得到第一式。对有限体积域再用 Hölder 得 $\|u\|_p\le|\Omega|^{1/p-1/p^*}\|u\|_{p^*}$，而 $1/p-1/p^*=1/d$，所以第二式成立。

例如在 $\mathbb R^3$，平方可积的弱梯度在零边界条件下控制了 $u$ 的 $L^6$ 范数。这与 Poincaré 控制 $L^2$ 不是同一件事：前者可以和不必平方可积的载荷作积分配对，见练习 9.5。

这里有两条不能省略的限制。第一，推论 9.6 用的是 $W^{1,p}_0(\Omega)$ 的零延拓，不能只因域有界就把它改成任意 $W^{1,p}(\Omega)$；练习 9.4 给出反例。第二，定理只处理 $p<d$。当 $p=d$ 时，不能把 $p^*$ 形式上换成 $\infty$ 并断言所有 $W^{1,d}$ 函数都有界；练习 9.3 在一个圆球内否定了这种推断。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1（宽度的量级不能去掉）。** 设 $d\ge2$、$\ell>0$，$\Omega=(0,\ell)\times\mathbb R^{d-1}$。取非零 $\eta\in C_c^\infty(\mathbb R^{d-1})$，定义 $u(x_1,x')=x_1(\ell-x_1)\eta(x')$。证明 $u\in H_0^1(\Omega)$，并算出 $\|u\|_2/\|D_1u\|_2$。据此说明定理 9.2 的宽度因子在量级上必要，即使这个域的体积是无穷的。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2（连加上函数范数，也不能跨过 $p^*$）。** 设 $d\ge2$、$1\le p<d$，且非空开集 $\Omega$ 含有一个开球。对任意 $q>p^*$（含 $q=\infty$），构造 $u_\lambda\in C_c^\infty(\Omega)$（$\lambda\to\infty$），使 $\|u_\lambda\|_{W^{1,p}(\Omega)}$ 有统一上界，而 $\|u_\lambda\|_{L^q(\Omega)}\to\infty$。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3（临界指数不等于有界）。** 设 $d\ge2$，取 $\eta\in C_c^\infty(B(0,1/2))$，在原点附近等于 $1$。在开单位球 $B$ 上令 $u(x)=\eta(x)\log\log(e/|x|)$（$x\ne0$），在原点任赋有限值。证明 $u\in W^{1,d}_0(B)$，但 $u\notin L^\infty(B)$。提示：先在去掉半径 $\varepsilon$ 小球的区域中做分部积分，检查内球面的项。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4（为什么有界域还不够）。** 设 $d\ge2$、$1\le p<d$。令 $B_j=B(2^{-j}e_1,2^{-j-3})$（$j\ge1$，$e_1$ 是第一坐标单位向量），$\Omega=\bigcup_j B_j$。这些球不相交。记 $m_j=|B_j|$，令 $u=m_j^{-1/p^*}$ 于 $B_j$。证明 $u\in W^{1,p}(\Omega)$、$\nabla u=0$ 几乎处处，但 $u\notin L^{p^*}(\Omega)$。说明这不矛盾于推论 9.6。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5（更粗糙的载荷也能作弱解右端）。** 设 $d\ge3$，$\Omega$ 为非空有界开集，$f\in L^{2d/(d+2)}(\Omega)$。证明存在唯一 $u\in H_0^1(\Omega)$，使
$$
\int_\Omega\nabla u\cdot\nabla v=\int_\Omega fv
\qquad(v\in H_0^1(\Omega)).
$$
给出 $G_2(u;\Omega)$ 只用 $\|f\|_{2d/(d+2)}$ 的上界。可使用《泛函分析》第六章的 Riesz 表示定理。

</div>
