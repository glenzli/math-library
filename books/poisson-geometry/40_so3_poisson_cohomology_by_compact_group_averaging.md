# 第四十章　把所有旋转平均一遍，球面线性 Poisson 括号的上同调为什么变得很少

Heisenberg 线性括号的零平面留下了大量一阶和二阶上同调，所以有些非线性改动无法被坐标变化消掉。紧旋转群的线性括号却有截然不同的结构：沿半径之外的方向，群作用使我们可以把余循环平均成旋转不变的代表，而平均不会丢掉上同调类。在三维时，叉积又把二次不变余链和一次不变余链精确地配成对。我们将利用这两个事实完整计算多项式和光滑 Poisson 上同调，并说明形式线性化的结论及其边界。

## 40.1 线性 Poisson 复形与旋转群

采用[第一章](01_introduction_to_poisson_geometry.md)的三重积括号

$$
\{f,g\}_0(x)=x\cdot(\nabla f\times\nabla g),\qquad
\{x_i,x_j\}_0=\sum_k\epsilon_{ijk}x_k.
$$

其中 $\epsilon_{ijk}$ 是标准定向的交错符号。对应李代数 $\mathfrak g=\mathbb R^3$，括号为 $[a,b]=a\times b$，即 $\mathfrak{so}(3)$。令系数空间 $M$ 为 $P=\mathbb R[x_1,x_2,x_3]$，也可为 $C^\infty(\mathbb R^3)$。取线性函数 $\ell_a=a\cdot x$，按[第二十章](20_formal_poisson_linearization_and_cohomological_obstruction.md)的约定系数作用

$$
\rho_a f=\{\ell_a,f\}_0=(x\times a)\cdot\nabla f.
$$

这是旋转群 $G=\operatorname{SO}(3)$ 在系数上作用 $(g\cdot f)(x)=f(g^{-1}x)$ 的导数（$a$ 对应叉积矩阵 $v\mapsto a\times v$）。Poisson 多向量复形可识别为 Chevalley–Eilenberg 余链 $C^k(\mathfrak g,M)=\operatorname{Hom}(\bigwedge^k\mathfrak g,M)$：把多向量作用在常坐标微分 $d\ell_{a_i}$ 上获得余链。微分是 CE 微分，可能按 Poisson Schouten 括号记号有各次数统一符号，核与像不变。群在余链上的作用为

$$
(g\cdot c)(a_1,\ldots,a_k)=
g\cdot\big(c(g^{-1}a_1,\ldots,g^{-1}a_k)\big).
\tag{40.1}
$$

因为旋转保持叉积并且与系数作用相容，这个作用保持 CE 微分 $d$。

## 40.2 紧连通群平均为什么没有损失上同调

记归一化 Haar 测度为 $dg$，令 $\mathcal P c=\int_G g\cdot c\,dg$。它是一张从全部余链到群不变余链的投影，且 $d\mathcal P=\mathcal P d$。多项式平均保留每个齐次次数，仍是多项式；光滑余链的平均可在任意紧空间坐标集上逐阶微分，故光滑。关键是它在上同调上作用为恒等。我们给出能够同时处理这两种系数的链同伦，而不是直接假定无限维商空间有某种闭性。

对 $a\in\mathfrak g$，定义插入算子 $\iota_a$，即 $(\iota_a c)(a_1,\ldots,a_{k-1})=c(a,a_1,\ldots,a_{k-1})$。对 (40.1) 求无穷小导数得到

$$
(\mathcal L_a c)(a_1,\ldots,a_k)
=\rho_a c(a_1,\ldots,a_k)-\sum_{j=1}^k
c(a_1,\ldots,[a,a_j],\ldots,a_k).
$$

CE 的 Cartan 恒等式为 $\mathcal L_a=d\iota_a+\iota_a d$，可由 CE 微分逐项展开：两个含 $a$ 的项留下上式中的系数作用和李括号，其他项成对相消。若 $g_t$ 是从恒等到 $g$ 的分段光滑群路径，写 $\dot g_t=g_t a_t$（左平移识别速度），则

$$
\frac d{dt}(g_t\cdot c)=g_t\cdot\mathcal L_{a_t}c
=d(g_t\cdot\iota_{a_t} c)+g_t\cdot\iota_{a_t}dc.
$$

对 $t$ 积分给 $g\cdot c-c=dK_gc+K_gdc$，其中 $K_g$ 降一次余链次数。这样每个固定群元素作用与恒等链同伦。

为了平均后也有具体同伦，可以在群上取有限个指数坐标邻域 $g_\alpha\exp U_\alpha$，先沿固定路径从单位元到 $g_\alpha$（群连通），再沿 $t\mapsto g_\alpha\exp(t\log(g_\alpha^{-1}g))$ 到局部目标 $g$。每一邻域都得到随 $g$ 光滑变化的分段路径同伦 $K_{\alpha,g}$。取从属有限光滑单位分解 $\chi_\alpha$，再令

$$
Kc=\int_G\sum_\alpha\chi_\alpha(g)K_{\alpha,g}c\,dg.
$$

所有积分在系数空间逐坐标完成，对光滑性也可在紧集上一致微分。由于 $\sum_\alpha\chi_\alpha=1$，有

$$
\boxed{\mathcal P-I=dK+Kd.}
\tag{40.2}
$$

于是每个余循环和其平均值相差余边界；若一个不变余循环在全复形中是余边界，平均其原像便得到不变余链原像。因此不变余链子复形的包含诱导上同调同构。这是由群作用本身链同伦于恒等、而不仅依靠平均为投影所得的结论。

## 40.3 不变余链的中间两阶精确配对

在三维，旋转保持体积元，且叉积给 $\bigwedge^2\mathfrak g\cong\mathfrak g$ 的等变同构，所以不变余链空间分别是

$$
\begin{aligned}
(C^0)^G&=M^G,\qquad &(C^1)^G&=\operatorname{Hom}_G(\mathfrak g,M),\\
(C^2)^G&=\operatorname{Hom}_G(\bigwedge^2\mathfrak g,M),\qquad
&(C^3)^G&=M^G .
\end{aligned}
$$

最后一个同构用有向正交基的三重交替体积函数。对 $f\in M^G$，所有 $\rho_a f=0$，故 $d_0f=0$。对于等变一次余链 $c$，无穷小等变关系是 $\rho_a c(b)=c([a,b])$。所以

$$
\begin{aligned}
(dc)(a,b)
&=\rho_a c(b)-\rho_b c(a)-c([a,b])\\
&=c([a,b])-c([b,a])-c([a,b])\\
&=c(a\times b).
\end{aligned}
\tag{40.3}
$$

因叉积是 $\bigwedge^2\mathfrak g\to\mathfrak g$ 的等变同构，(40.3) 正好是不变一次和二次余链间的同构。因此 $d_1$ 为双射，$d_2d_1=0$ 又使不变复形中的 $d_2$ 恒零。中间两个次数没有任何未配对的余循环。结合 (40.2) 得

$$
\boxed{H^0_\pi=M^G,\quad H^1_\pi=0,\quad H^2_\pi=0,\quad H^3_\pi=M^G.}
\tag{40.4}
$$

此式对多项式系数及全 $\mathbb R^3$ 上光滑系数都成立；后者使用的是已经明确构造的光滑余链平均。对于不变的原点邻域开球，同样的旋转路径与平均论证适用，因为它们保持定义域。

## 40.4 不变函数、整张球面和原点的光滑性

令 $s=x_1^2+x_2^2+x_3^2$。旋转不变多项式是 $\mathbb R[s]$：每点可转到 $(r,0,0)$，其中 $r=|x|$；限制到第一坐标轴是偶多项式，因为有旋转将 $r$ 送到 $-r$。它可以写成 $s$ 的多项式，随旋转推广到整空间。

光滑不变函数同理只取决于 $s$，但需要说明在 $s=0$ 的光滑性。设轴上限制为偶光滑函数 $\varphi(r)$。对 $r\ne0$，

$$
\frac{\varphi'(r)}{2r}=\frac12\int_0^1\varphi''(tr)\,dt
$$

右边向 $r=0$ 光滑延拓为偶函数。若定义 $F(s)=\varphi(\sqrt{s})$（$s\ge0$），该式给 $F'$（先在 $s>0$）的偶光滑轴表示；迭代相同运算，得到 $F$ 的各阶导数都连续延拓到半线端点。由基本微积分，这些延拓确为相应的单侧导数。因此 $F$ 在闭半线上光滑（指各阶单侧导连续延拓）。反过来这样的 $F$ 与 $s=|x|^2$ 复合在整空间光滑；可用单侧 Taylor 公式和链式法则在原点核对（或使用一维光滑半线延拓定理）。于是 $M^G=C^\infty([0,\infty))$ 以 $F(s)$ 的形式理解。

多项式共分次上同调的乘法结构可写为

$$
H^\bullet_\pi(P)\cong\mathbb R[s]\otimes\bigwedge(\nu),\qquad
|\nu|_{\rm cohom}=3,\quad
\nu=[\partial_{x_1}\wedge\partial_{x_2}\wedge\partial_{x_3}].
\tag{40.5}
$$

由 (40.4)，每个三次类恰由唯一的旋转不变系数乘 $\nu$ 表示；零阶类乘三阶类给通常径向函数乘法，两个三阶类乘积为零因为没有六次多向量。光滑上同调环有完全相同的外代数形式，只需将 $\mathbb R[s]$ 替换为上述光滑径向函数环。若只看系数齐次次数 $m$ 的多项式复形，则 $H^0_m,H^3_m$ 在偶数 $m$ 各一维、奇数 $m$ 均零，$H^1_m,H^2_m$ 总为零。这是与 Heisenberg 例中多份高维中间上同调的根本区别。

## 40.5 对坐标变换与形变的含义

$H_\pi^1=0$ 意味在整个线性 $\mathbb R^3$（或者以原点为中心的开球）上的每个 Poisson 向量场均为一个 Hamilton 场（符号取决于 $d$ 与 Hamilton 导数约定，不影响此结论）。这里没有因球面上的单叶正则性而遗漏穿过原点的光滑问题；所用系数空间就是整体光滑空间。

$H^2_\pi=0$ 则说明每个线性化 Jacobi 条件下的无穷小双向量形变为余边界。尤其所有齐次 $H^2_m$ 都零，由第二十章的逐阶线性化判据，以这个旋转线性括号为一次项的任意形式 Poisson 级数，都能由切于恒等的形式坐标改动化为其线性项。这并不自行建立级数收敛、或一般光滑 Poisson 结构的实际线性化。后一问题需要另外的分析控制（例如关于紧型半单线性部分的光滑线性化定理），不能从形式逐阶消元直接得出。下一章将对旋转不变的非线性括号直接构造实际光滑坐标，不依赖从一般形式坐标推测收敛。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 令 $s=|x|^2$、$c(a)=s^j\ell_a$（$j\ge0$）。证明 $c$ 是等变一次余链，求其微分在任意 $(a,b)$ 上的值。它是否为余循环？

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 对任意群不变三次余链 $f(s)\nu$，证明若它是全复形中的余边界，则 $f=0$。为什么不需要假设在全复形中 $d_2$ 恒为零？

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 求多项式系数次数 $m=0,1,2,3$ 时全部四个上同调群的秩，并由 Euler 交错和核对。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 证明对任意线性余链 $c(a)=\ell_{B^{\mathsf T}a}$，其中 $B$ 为实三乘三矩阵，其旋转平均是 $c_{\rm av}(a)=\frac{\operatorname{tr}B}{3}\ell_a$。据此说明平均本身不是将每个一次余链都变成零。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 在光滑系数下，设一个径向光滑函数限制在轴上为 $\varphi(r)=e^{-r^2}$。求对应半线函数 $F(s)$，并计算本章余循环条件下三次多向量 $F(s)\nu$ 是否为非零类。若改用 $F(s)=s^2$，其多项式分次的系数次数及对应上同调次数是什么？

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
