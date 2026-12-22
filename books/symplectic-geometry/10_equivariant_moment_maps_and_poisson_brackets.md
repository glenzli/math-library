# 第十章　非交换对称的动量：每个方向都可读，还要能一起变换

第七章只有一个圆形对称方向，一个数就能记录动量。换成空间旋转，就有三种独立的瞬时转动：沿不同轴转动的先后次序一般不能交换。给每个方向各找一个哈密顿函数，还不足以保证这几份读数在转过坐标轴后互相匹配。本章把读数放进李代数的对偶空间，用 Poisson 括号检查它们是否正确地记住转动次序。若检查只差常数，我们会说明哪些常数能通过重选零点消去，以及为什么紧群可以用平均法同时处理所有方向。

## 10.1 从生成场读到对偶空间

取李群 $G$ 光滑地左作用在连通辛流形 $(M,\omega)$ 上，并假定每个作用映射 $a_g:p\mapsto g\cdot p$ 保辛。对李代数 $\mathfrak g$ 中的方向 $\xi$，约定
$$
\xi_M(p)=\left.\frac d{dt}\right|_{t=0}\exp(t\xi)\cdot p,\qquad
\operatorname{Ad}_g^*\lambda(\xi):=\lambda(\operatorname{Ad}_{g^{-1}}\xi).
\tag{10.1}
$$
第二式定义余伴随作用；逆元使它是 $G$ 的左作用。它说明：在换了参考位置后读一个方向，要先把读数方向转回旧参考系。

若光滑映射 $\mu:M\to\mathfrak g^*$ 满足
$$
\mu^\xi(p):=\langle\mu(p),\xi\rangle,\qquad
d\mu^\xi=\iota_{\xi_M}\omega
\quad (\xi\in\mathfrak g),
\tag{10.2}
$$
称为动量映射。称它**等变**，若 $\mu(g\cdot p)=\operatorname{Ad}_g^*\mu(p)$。这里先把动量方程与等变性分开，这样可以讨论两者何时匹配。沿用第二、三章的正号约定 $\iota_{X_f}\omega=df$ 和 $\{f,h\}=df(X_h)$。

每个 $\iota_{\xi_M}\omega$ 都是闭的：$a_{\exp(t\xi)}$ 保辛，在零时刻求导得到 $\mathcal L_{\xi_M}\omega=0$，由 Cartan 公式而得。若这些一形式都正合，只要选定一组李代数基，为每个基方向选一个原函数，再对 $\xi$ 线性延伸，即得到一份 $\mu_0$ 满足 (10.2)。因为 $M$ 连通，任意两份 $\mu$ 的差是一份常量 $\lambda\in\mathfrak g^*$。等变性是否也能通过选择这份常量实现，是下面要解决的问题。

## 10.2 两次反序使括号的符号恢复为正

先记录两个容易混淆的号数。对左作用、且使用 (10.1) 的生成场约定，
$$
(a_g)_*\xi_M=(\operatorname{Ad}_g\xi)_M,\qquad
[\xi_M,\eta_M]=-[\xi,\eta]_M.
\tag{10.3}
$$
第一个等式来自 $g\exp(t\xi)g^{-1}=\exp(t\operatorname{Ad}_g\xi)$。对第二个，用生成场 $\xi_M$ 的流 $a_{\exp(t\xi)}$：Lie 括号是把 $\eta_M$ 经逆时刻的流推前，再在 $t=0$ 求导所得。由第一个式子，这就对 $\operatorname{Ad}_{\exp(-t\xi)}\eta$ 求导，得负号。另一方面
$$
[X_f,X_h]=-X_{\{f,h\}}.
\tag{10.4}
$$
确实，哈密顿流保持 $\omega$，且 $\iota_{X_h}\omega=dh$，所以 $\iota_{[X_f,X_h]}\omega=\mathcal L_{X_f}(dh)=d(dh(X_f))=-d\{f,h\}$。非退化性给 (10.4)。

**定理 10.1（等变性与 Poisson 读数的相容性）。** 等变动量映射满足
$$
\{\mu^\xi,\mu^\eta\}=\mu^{[\xi,\eta]}\qquad(\xi,\eta\in\mathfrak g).
\tag{10.5}
$$
反过来，若 $G$ 连通，则一份满足 (10.2) 的动量映射只要满足 (10.5)，就已经等变。

**证明。** 若 $\mu$ 等变，把等变式与 $\xi$ 配对，在 $g=\exp(t\eta)$ 的零时刻求导。左边为 $d\mu^\xi(\eta_M)=\{\mu^\xi,\mu^\eta\}$，右边为 $\mu^{-[\eta,\xi]}=\mu^{[\xi,\eta]}$。反之，设 $\lambda(t)=\mu(\exp(t\eta)\cdot p)$。从 (10.2) 与 (10.5)，对所有 $\xi$ 都有
$$
\frac d{dt}\lambda(t)(\xi)=\lambda(t)([\xi,\eta]).
$$
余伴随轨道 $t\mapsto\operatorname{Ad}_{\exp(t\eta)}^*\mu(p)$ 满足同一线性方程，初值也相同，故相等。指数映射的像包含单位元的一个邻域；由此生成的子群开，其他陪集也开，所以连通性保证它是全群。对指数元素逐个用等式，即得整个 $G$ 上的等变性。若群不连通，(10.5) 一般只检测到单位连通分支。

**命题 10.2（常数缺口）。** 对满足 (10.2) 的任意动量映射，令
$$
c(\xi,\eta)=\{\mu^\xi,\mu^\eta\}-\mu^{[\xi,\eta]}.
\tag{10.6}
$$
这是一个不依赖点 $p$ 的交替双线性函数，而且
$$
c([\xi,\eta],\zeta)+c([\eta,\zeta],\xi)+c([\zeta,\xi],\eta)=0.
\tag{10.7}
$$
若将 $\mu$ 改成 $\mu+\lambda$，新的缺口为 $c(\xi,\eta)-\lambda([\xi,\eta])$。特别地，在 $G$ 连通时，能否把现有动量映射改成等变的，恰看能否用一份 $\lambda$ 同时消掉这些缺口。

**证明。** 由 (10.2)，$X_{\mu^\xi}=\xi_M$。结合 (10.3) 与 (10.4)，有 $X_{\{\mu^\xi,\mu^\eta\}}=X_{\mu^{[\xi,\eta]}}$，故差的微分为零；连通性给常数性。交替和双线性直接由定义得到。再将 $\{\mu^\xi,\mu^\eta\}=\mu^{[\xi,\eta]}+c(\xi,\eta)$ 代入第三章的 Jacobi 恒等式，常量的括号为零，嵌套的李括号项也因李代数的 Jacobi 恒等式相消，剩 (10.7)。平移 $\mu$ 不改两个函数的括号，只改 $\mu^{[\xi,\eta]}$ 的常量部分，得所述公式。最后用定理 10.1。

例如，$\mathbb R^2$ 在 $(q,p)$ 平面上平移，各方向确实有哈密顿函数：在 $\omega=dq\wedge dp$ 下，$q$ 方向读 $p$，$p$ 方向读 $-q$。但 $\{p,-q\}=1$，而平移李代数的两方向括号为零。因此 $c$ 不能通过平移读数的零点消去；存在分量读数并不等于存在等变动量映射。

## 10.3 紧群如何给所有读数选择一致零点

**命题 10.3（平均得到等变动量）。** 若 $G$ 紧，且已存在 $\mu_0$ 满足 (10.2)，则存在等变动量映射：
$$
\bar\mu(p)=\int_G\operatorname{Ad}_{g^{-1}}^*\mu_0(g\cdot p)\,dg ,
\tag{10.8}
$$
其中 $dg$ 是归一化的左右不变体积测度。

**证明。** 所需测度可由单位元处任一内积左移成一份度量，取相应体积密度后归一化。任意右乘与左乘交换，因而将左不变密度拉回成另一份左不变密度，后者只差常数；右乘保持总质量，故常数为一。于是也可作右乘换元。

对每个 $g$，被积映射与 $\xi$ 配对等于 $\mu_0^{\operatorname{Ad}_g\xi}(g\cdot p)$。取微分，用 (10.3) 及 $a_g$ 保辛，得到 $a_g^*(\iota_{(\operatorname{Ad}_g\xi)_M}\omega)=\iota_{\xi_M}\omega$。所以每份被积映射均满足动量方程，平均亦然；紧群上的光滑被积函数可对底点求导。最后在 $\bar\mu(h\cdot p)$ 中令 $k=gh$，右不变性给 $dk=dg$，并把 $\operatorname{Ad}_{g^{-1}}^*$ 改写为 $\operatorname{Ad}_{h}^*\operatorname{Ad}_{k^{-1}}^*$，得 $\bar\mu(h\cdot p)=\operatorname{Ad}_h^*\bar\mu(p)$。即使 $G$ 有多个连通分支，这个平均也直接给整个群的等变性。

## 10.4 两处可以直接量到的动量

**例题 10.4（余切提升）。** 设 $G$ 作用于流形 $Q$，在 $T^*Q$ 上取第五章的典范一形式 $\theta$ 和 $\omega=-d\theta$，并对底空间作用作余切提升。由命题 5.4，$\theta$ 保持不变。令 $\xi_{T^*Q}$ 为提升作用的生成场，则
$$
\iota_{\xi_{T^*Q}}\omega=d(\iota_{\xi_{T^*Q}}\theta),\qquad
\mu(q,p)(\xi)=p(\xi_Q(q)).
$$
第一式由 $\mathcal L_{\xi_{T^*Q}}\theta=0$ 和 Cartan 公式得到，第二式是典范一形式的定义。它是等变的：将 $\xi_{T^*Q}$ 经 $a_{g^{-1}}$ 的微分拉回恰成为 $(\operatorname{Ad}_{g^{-1}}\xi)_{T^*Q}$，而 $\theta$ 的读数不改。

**例题 10.5（一个旋转球面）。** 在半径 $r>0$ 的球面 $S^2_r$ 上取
$$
\omega_x(u,w)=r^{-2}x\cdot(u\times w),\qquad
u,w\in T_xS^2_r.
\tag{10.9}
$$
此二形式是标准外向面积形式的正的常数倍 $1/r$，所以闭且非退化。$SO(3)$ 的保定向旋转保持它。以 $[\xi,\eta]=\xi\times\eta$ 将 $\mathfrak{so}(3)$ 识别为 $\mathbb R^3$，再用欧氏点积识别对偶，生成场是 $\xi\times x$，余伴随作用是通常旋转。因此
$$
\omega_x(\xi\times x,u)
=r^{-2}x\cdot\big((\xi\times x)\times u\big)=\xi\cdot u
$$
（用 $x\cdot u=0$）。所以 $\mu(x)=x$ 是等变动量映射。这将下一章的对角旋转问题变成了「边向量之和是多少」的问题。

动量映射与对称约化的来源可参看 [Marsden 与 Weinstein, *Reduction of symplectic manifolds with symmetry*](https://authors.library.caltech.edu/records/8k5v6-4pa21)。这里的 Poisson 符号始终使用本书的 (10.2)，更换符号时生成场及括号要一起检查。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 对 (10.9) 求辛面积，并用 $X_{x_2}$ 的实际转动方向计算 $\{x_1,x_2\}$。再用定理 10.1 核对符号。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 在 $(\mathbb R^2,dq\wedge dp)$ 上取平移作用，为方向 $(a,b)$ 写出线性动量函数。对另一个方向 $(u,w)$ 显式计算缺口 (10.6)，说明如何由它的值排除任何等变动量映射。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 在 $T^*\mathbb R^3$ 对底空间转动作余切提升。以欧氏度量记协向量 $p$，求等变动量映射，并直接用标准坐标的 Poisson 括号核对 $\{\mu_1,\mu_2\}=\mu_3$。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 已知连通辛流形上的紧群作用有一份等变动量映射。证明其他等变动量映射恰是它加上余伴随作用的不动常量。对 $SO(3)$ 和紧环面分别给出允许加上的常量空间。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 设线性作用 $\rho:G\to Sp(V,\omega)$ 保持辛向量空间 $(V,\omega)$ 的常系数二形式。记 $A_\xi=D\rho_e(\xi)$。证明
$$
\mu(v)(\xi)=\tfrac12\omega(A_\xi v,v)
$$
是一份等变动量映射。指出微分时为何会出现两项相同的贡献而不是互相抵消。

</div>
