# 第五十一章　尖点的曲率没有消失：Monge–Ampère 测度与比较

在一个光滑凸面上，Hessian 的行列式记录附近的梯度展开了多大体积。换成一只凸锥以后，除了尖点，光滑处的这个行列式反而全为零；若把它直接当作普通函数积分，就会错判整只锥没有质量。尖点上同时贴着许多支撑平面，所有斜率加起来填出一整个体积。把这件事做成测度，就能比较没有二阶导数的凸解，还能看见靠近边界时峰深所受的限制。

## 51.1 用支撑斜率给凸面定义测度

设 $\Omega\subset\mathbb R^n$ 有界、开且凸，$u\in C(\overline\Omega)$ 在 $\Omega$ 凸。对 $x\in\Omega$，定义
$$
 \partial u(x)=\{p:\ u(y)\ge u(x)+p\cdot(y-x)
                          \text{ 对每个 }y\in\overline\Omega\},\qquad
 \partial u(E)=\bigcup_{x\in E}\partial u(x).
 \tag{51.1}
$$
它是从下方支撑的斜率；上一章对任意函数从上方压平面，在这里改成顺着凸性的方向从下方支撑。

**定理 51.1（Aleksandrov 测度及其稳定性）。** 对 Borel 集 $E\subset\Omega$，
$$
                              \mu_u(E)=|\partial u(E)|
 \tag{51.2}
$$
定义了一个局部有限 Borel 测度。若 $u\in C^2(\Omega)$，则
$d\mu_u=\det(D^2u)\,dx$。若凸函数 $u_j$ 在 $\Omega$ 局部一致趋于 $u$，则 $\mu_{u_j}$ 在 $\Omega$ 内对紧支连续函数弱收敛到 $\mu_u$。

**证明。** 先证明定义无歧义。令 $u^*(p)=\max_{x\in\overline\Omega}(p\cdot x-u(x))$，它是全空间上的凸 Lipschitz 函数，几乎处处可微。在可微点 $p$，每个最大点都是 $u^*$ 在 $p$ 的次梯度：固定该最大点和任意另一个斜率比较函数值即可。所以最大点唯一，等于 $\nabla u^*(p)$。因此除去一个斜率的零测集，$p\in\partial u(E)$ 等价于 $\nabla u^*(p)\in E$；右边可测，因为凸函数梯度在可微集上是 Borel 映射。体积因而给出可数可加的 Borel 测度，而不是将各点的次梯度体积逐点相加。若 $x$ 在内部紧集 $K$ 上，选固定 $\delta>0$ 使 $x\pm\delta e\in\Omega$ 对任何单位向量 $e$ 成立。将 $e$ 取为 $p/|p|$ 即可由 (51.1) 上界 $|p|$，所以 $\mu_u(K)$ 有限。

若 $u$ 光滑到二阶，次梯度是唯一的梯度。梯度映射的面积公式给出局部体积；多重原像对应 $u^*$ 的不可微斜率，故在体积中没有额外重数，得到密度公式。

最后看局部一致收敛。对一个紧支连续测试函数，可先把 $\Omega$ 缩到包含其支集的紧内凸开子域，例如取距离边界大于一个足够小的正数的内缩集。对内点而言，支撑不等式只须在邻域成立：若它在远处失效，沿线段靠近该内点时也会失效；因此更换到这个子域不改变需要测试的次梯度。现在各函数在其闭包一致收敛，对几乎每个共同可微斜率 $p$，最大点 $x_j(p)$ 的每个极限点均最大化 $p\cdot x-u(x)$，而后者最大点唯一，所以 $x_j(p)\to x(p)$。同时只要测试函数在 $x_j(p)$ 处非零，$p$ 就由紧集上的统一振幅界限制在固定球内。对斜率积分用支配收敛即得所述弱收敛。$\square$

例如 $u(x)=|x|-R$ 在球 $B_R(0)$ 上边界为零；原点的次梯度是单位闭球，其余点的梯度都在单位球面上，因此 $\mu_u=\omega_n\delta_0$。这正是光滑 Hessian 密度公式无法直接读取的原子部分。

## 51.2 较大的测度压向较低的凸面

**定理 51.2（比较与边值唯一性）。** 若 $u,v$ 按上节假设为凸连续函数，$u\ge v$ 在 $\partial\Omega$ 成立，且在 $\Omega$ 内有测度不等式 $\mu_u\le\mu_v$，那么 $u\ge v$ 在整个 $\Omega$ 成立。因此同测度、同边值的这类解至多一个。

**证明。** 先指出一个严格化工具。对 $c>0$，
$$
             \mu_{v+c|x|^2}\ge\mu_v+(2c)^n\,dx .
 \tag{51.3}
$$
若 $v$ 光滑，逐个 Hessian 特征值相加，有
$\prod_i(\lambda_i+2c)\ge\prod_i\lambda_i+(2c)^n$，因为各 $\lambda_i\ge0$。一般情形在内缩区域对 $v$ 卷积磨光，再由定理 51.1 对非负紧支连续函数取极限，得 (51.3)。

现在取 $R>\sup_{\overline\Omega}|x|$ 并设 $v_c=v+c(|x|^2-R^2)$，它在边界严格低于 $u$。若结论不对，取足够小的 $c$，非空开集 $E=\{u<v_c\}$ 的闭包在 $\Omega$ 内。对任意 $p\in\partial v_c(x)$、$x\in E$，令 $\ell$ 为对应支撑平面。在 $x$ 处 $u-\ell<0$，而在 $\partial E$ 上 $u=v_c\ge\ell$，所以 $u-\ell$ 在 $E$ 里取到局部最小值。由凸性，这给出 $u$ 的一个斜率为 $p$ 的全局支撑平面，即 $\partial v_c(E)\subset\partial u(E)$。据此及 (51.3)，
$$
               \mu_v(E)+(2c)^n|E|\le \mu_{v_c}(E)
                    \le\mu_u(E)\le\mu_v(E).
$$
这些量有限，因为 $E$ 有紧闭包；又 $E$ 非空且开，故矛盾。等测度等边值时，把 $u,v$ 的角色互换即得唯一性。$\square$

比较的方向并不反直觉：同一个边界下，球中更弯曲的凸面向下陷得更深。经典正则性需要更多条件；例如 [Cheng–Yau 的正则性研究](https://doi.org/10.1002/cpa.3160300104) 所问的已不只是这条比较不等式。

## 51.3 到边界的距离在哪一维起作用

**定理 51.3（Aleksandrov 的边界深度估计）。** 若 $u=0$ 在 $\partial\Omega$，置 $D=\operatorname{diam}\Omega$。对 $x_0\in\Omega$ 令 $d=\operatorname{dist}(x_0,\partial\Omega)$，则
$$
 |u(x_0)|^n
    \le \frac{2^n}{\omega_{n-1}}\,dD^{n-1}\mu_u(\Omega),
 \tag{51.4}
$$
其中 $\omega_{n-1}$ 为单位 $(n-1)$ 维球体积，$\omega_0=1$。

**证明。** 凸性与零边值给 $u\le0$。设 $M=-u(x_0)>0$。若斜率满足 $p\cdot(y-x_0)<M$ 对所有 $y\in\overline\Omega$，则 $u(y)-p\cdot(y-x_0)$ 在边界严格高于其在 $x_0$ 处的值，因此有内部最小点，$p\in\partial u(\Omega)$。取最近边界点 $z$，令 $e=(z-x_0)/d$。在 $z$ 取闭凸集的任一支撑超平面；它也支撑内切球 $\overline B_d(x_0)$，所以外法向只能是 $e$。因此 $e\cdot(y-x_0)\le d$。对
$$
    p=t e+q,\qquad 0<t<M/(2d),\qquad q\perp e,\quad |q|<M/(2D),
$$
有 $p\cdot(y-x_0)\le td+|q|D<M$。这根斜率圆柱完全落在 $\partial u(\Omega)$，体积是 $\omega_{n-1}M^n/(2^n dD^{n-1})$，故得结论。$\square$

只沿最近边界的法线用 $d$，其余方向用区域直径，因而没有错误地用 $d^n$ 替换整个域的几何。

## 习题

<div data-mb-exercise="ch51-ex01">

**51.1** 证明对仿射函数 $\ell(x)=a\cdot x+b$ 有 $\mu_{u+\ell}=\mu_u$；对 $t>0$ 有 $\mu_{tu}=t^n\mu_u$。说明为什么给高度加一个常数不会改变测度。

</div>

<div data-mb-exercise="ch51-ex02">

**51.2** 在球 $B_R(0)$ 上取 $u_\varepsilon(x)=\sqrt{|x|^2+\varepsilon^2}-\sqrt{R^2+\varepsilon^2}$。求其 Hessian 行列式及任意内部同心球的测度，说明质量怎样集中到原点。

</div>

<div data-mb-exercise="ch51-ex03">

**51.3** 在一维开区间 $(0,L)$ 上，说明 $\mu_u$ 等于凸函数的分布二阶导数。利用斜率的左右极限给出在一点的原子质量。

</div>

<div data-mb-exercise="ch51-ex04">

**51.4** 在开方体 $(-1,1)^n$ 上求 $u(x)=\|x\|_\infty-1$ 的 Aleksandrov 测度。提示：在原点，斜率的可行域是一个 $1$-范数的球。

</div>

<div data-mb-exercise="ch51-ex05">

**51.5** 在球 $B_R(0)$ 上，给出 $u=0$ 边值、$\mu_u=c\,dx$（$c\ge0$）的显式凸解，并证明唯一。顺便说明这个例子中 (51.4) 两边随 $c$ 的缩放是否相同。

</div>

[本章习题解答](SOLUTIONS.md#第五十一章)
