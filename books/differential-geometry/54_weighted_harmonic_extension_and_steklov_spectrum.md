# 第五十四章　加权调和延拓与 Steklov 谱

加权 Steklov 特征值问题以边界数据及其调和延拓的外法向导数为研究对象。当外法向导数与边界数据成比例时，比例系数定义相应的特征值，归一化在边界的加权平方可积函数空间中进行。本章建立调和延拓的变分表述、边界谱的极小极大原理及几何下界。

## 54.1 调和延拓的最小能量原理

沿用第五十三章的约定：$(M^n,g)$ 为紧连通光滑黎曼流形，$n\ge2$，边界 $\Sigma=\partial M$ 非空且光滑，不必连通；$f\in C^\infty(M)$ 光滑至边界。记 $d\mu=e^{-f}dV_g$、$d\sigma_f=e^{-f}dS_g$，$\nu$ 为外法向，$L_f=\Delta-\langle\nabla f,\nabla\cdot\rangle$。使用实值函数，边界 $L^2$ 内积写作 $(\cdot,\cdot)_\Sigma$。

在无权 Euclidean 半空间模型中，令 $t\ge0$ 为内法向坐标，$x$ 为切向坐标。边界模式 $\cos(\xi\cdot x)$（$\xi\ne0$）存在有界调和延拓 $e^{-|\xi|t}\cos(\xi\cdot x)$：法向二阶导数贡献 $|\xi|^2$，与切向 Laplace 算子的贡献相消。由于 $\partial_\nu=-\partial_t$，外法向导数为 $|\xi|\cos(\xi\cdot x)$。一般紧流形上的相应算子也可由非负能量型确定。

使用标准 Sobolev 迹定理与椭圆正则性，其版本见[来源说明](SOURCES.md#第五十四与五十五章)。写 $\operatorname{Tr}:H^1(M)\to H^{1/2}(\Sigma)$ 为光滑限制的连续延拓；空间以局部坐标的 Sobolev 范数和分割统一定义，采用光滑正权不改变这些空间。迹满射，有有界右逆，核为 $H^1_0(M)$。此外存在常数 $C$ 使
$$
 \|u\|_{L^2(M,d\mu)}
 \le C\bigl(\|\nabla u\|_{L^2(M,d\mu)}+\|\operatorname{Tr}u\|_{L^2(\Sigma,d\sigma_f)}\bigr).
 \tag{54.1}
$$
否则可取左边为 $1$、右边括号趋于 $0$ 的函数列。由 Rellich 紧嵌入，某子列在 $L^2(M)$ 强收敛，而梯度趋于零，故极限的弱梯度为零，且子列在 $H^1(M)$ 也强收敛。连通性使极限为常数，迹的连续性使这个常数为零，和其 $L^2$ 范数为 $1$ 矛盾。

对 $z\in H^{1/2}(\Sigma)$，令 $U_z$ 为迹等于 $z$ 且使 $E(u)=\int_M|\nabla u|^2\,d\mu$ 最小的函数。取迹的一个延拓 $u_0$，在 $u_0+H^1_0(M)$ 中求解：由 (54.1)，梯度内积给 $H^1_0(M)$ 一个等价的 Hilbert 范数，Riesz 表示定理唯一给出 $U_z-u_0$，使

具体地，Riesz 表示的右端为 $\varphi\mapsto-\int_M\langle\nabla u_0,\nabla\varphi\rangle\,d\mu$，相对于梯度范数有界。即使边界不连通，(54.1) 仍利用 $M$ 连通及边界非空，故零迹空间上的范数等价成立。
$$
 \int_M\langle\nabla U_z,\nabla\varphi\rangle\,d\mu=0
 \qquad(\varphi\in H^1_0(M)).
$$
这是 $L_f U_z=0$ 的弱形式。对任意具有相同迹的 $u$，梯度能量的交叉项为零，故
$$
 E(u)=E(U_z)+E(u-U_z).
 \tag{54.2}
$$
零迹函数的能量为零当且仅当函数为零。因此极小元存在且唯一；由方程的线性与解的唯一性，映射 $z\mapsto U_z$ 为线性。对于光滑的 $z$，Dirichlet 正则性保证 $U_z$ 光滑至边界。

## 54.2 Dirichlet–Neumann 算子与谱的变分表述

定义对称双线性型
$$
 q(z,w)=\int_M\langle\nabla U_z,\nabla U_w\rangle\,d\mu
 \qquad (z,w\in H^{1/2}(\Sigma)).
$$
它在 $H^{1/2}(\Sigma)$ 上有界：由有界迹右逆及最小性，$q(z,z)\le C_1\|z\|_{H^{1/2}}^2$，再用 Cauchy–Schwarz。因而定义 Dirichlet 到 Neumann 算子 $T_f:H^{1/2}(\Sigma)\to H^{-1/2}(\Sigma)$，由对偶配对 $\langle T_fz,w\rangle=q(z,w)$ 给出（用 $d\sigma_f$ 识别光滑函数与对偶元）。对任意 $\psi\in H^1(M)$，由 $\psi-U_{\operatorname{Tr}\psi}$ 为零迹，$\langle T_fz,\operatorname{Tr}\psi\rangle=\int_M\langle\nabla U_z,\nabla\psi\rangle\,d\mu$，这就是弱 Neumann 数据的含义。若 $z$ 光滑，以 Green 公式即得 $T_fz=\partial_\nu U_z$。此处对偶积分使用的测度已经含权重，不再给 $\partial_\nu U_z$ 额外乘 $e^{-f}$。

设 $\Sigma$ 含多个连通分支。若 $q(z,z)=0$，则 $U_z$ 在连通的 $M$ 上为常数，故各分支上的迹必须是同一常数。这与分别计算各分支切向能量所对应的算子不同。

**命题。** 存在以边界 $L^2(\Sigma,d\sigma_f)$ 归一的实光滑特征函数系，构成该空间的正交基。相应加权 Steklov 特征值按重数排列为 $0=\sigma_0<\sigma_1\le\sigma_2\le\cdots$，趋于无穷，满足
$$
 \sigma_k
 =\min_{\substack{V\subset H^{1/2}(\Sigma)\\ \dim V=k+1}}
       \ \max_{0\ne z\in V}\frac{q(z,z)}{\|z\|_\Sigma^2}.
 \tag{54.3}
$$
特别地，
$$
 \sigma_1
 =\min_{\substack{0\ne z\in H^{1/2}(\Sigma)\\ (z,1)_\Sigma=0}}
        \frac{q(z,z)}{\|z\|_\Sigma^2}.
 \tag{54.4}
$$

**证明。** 型 $a(z,w)=q(z,w)+(z,w)_\Sigma$ 的范数等价于 $H^{1/2}$ 范数：一个方向已由迹右逆给出，另一个由 (54.1) 控制调和延拓的 $H^1$ 范数，再应用迹的连续性。对 $h\in L^2(\Sigma,d\sigma_f)$，令 $Rh\in H^{1/2}(\Sigma)$ 由 $a(Rh,w)=(h,w)_\Sigma$ 给出。取 $w=Rh$，可见 $\|Rh\|_a\le\|h\|_\Sigma$，其中 $\|z\|_a^2=a(z,z)$。把 $Rh$ 视为 $L^2$ 元素时，$R$ 是紧算子（用了 $H^{1/2}\hookrightarrow L^2$ 的紧性）；对 $h,k\in L^2$ 有 $(h,Rk)_\Sigma=a(Rh,Rk)$，故自伴且非负。光滑函数在 $L^2$ 稠密，故 $Rh=0$ 必有 $h=0$。

由迹定理，$\|z\|_{H^{1/2}}\le C_2\|U_z\|_{H^1}$；再由 (54.1)，$\|U_z\|_{H^1}^2\le C_3(E(U_z)+\|z\|_\Sigma^2)=C_3 a(z,z)$。上述两向估计说明 $a$ 完备，且其对应的闭二次型在稠密子空间 $H^{1/2}(\Sigma)$ 上定义。

由紧自伴谱定理，取 $L^2$ 正交基 $e_j$，$Re_j=r_je_j$，其中 $r_j>0$ 按降序趋于 $0$。于是 $q(e_j,w)=(r_j^{-1}-1)(e_j,w)_\Sigma$，故 $\sigma_j=r_j^{-1}-1$，零空间由前述能量判别确定。弱等式给出 $U_{e_j}$ 的 Neumann 数据 $\sigma_je_j\in H^{1/2}$，因而 $U_{e_j}\in H^2(M)$；再取迹并迭代 Neumann 正则性，$U_{e_j}$ 属于每个整数阶 Sobolev 空间，因而光滑。最后，$e_j/\sqrt{1+\sigma_j}$ 也是型 $a$ 的正交规范基：若 $a(z,e_j)=0$ 对每个 $j$，则 $(z,e_j)_\Sigma=0$ 对每个 $j$，从而 $z=0$。按这套基展开 $q$，在前 $k+1$ 项张成的空间上商不超过 $\sigma_k$；任意其他 $k+1$ 维子空间有非零向量与前 $k$ 项正交，其商不小于 $\sigma_k$。同样，在常数的正交补上取第一项即得 (54.4)。

因 $n\ge2$，边界具有正维数，故其 $L^2$ 空间无限维；紧自伴单射 $R$ 具有趋零的无限正特征值列。由 $\|Rh\|_a\le\|h\|_\Sigma$ 以及 $\|z\|_\Sigma\le\|z\|_a$，可知 $0<r_j\le1$。对于弱 Neumann 方程，其相容条件由 $w=1$ 时的型恒等式保证；逐阶迭代所用的边界数据来自 $e_j=\operatorname{Tr}U_{e_j}$，每次获得的体 Sobolev 正则性相应提升下一次的边界正则性。

相应的经典边值方程是 $L_f U_z=0$、$\partial_\nu U_z=\sigma z$；$\sigma$ 不出现在内部方程。由 (54.2)，也可在所有平均迹为零且迹非零的 $u\in H^1(M)$ 上用 $E(u)/\|\operatorname{Tr}u\|_\Sigma^2$ 求 (54.4)；此时无需事先解出延拓，任一试探函数就给上界。

## 54.3 球的 Steklov 谱与几何下界

在无权 Euclidean 球 $B_R\subset\mathbb R^n$ 中，取 $Y_\ell$ 为对应于 $\ell$ 次齐次调和多项式的球面函数。在 $r=R$ 令 $z(R\theta)=Y_\ell(\theta)$，则 $U_z(r\theta)=(r/R)^\ell Y_\ell(\theta)$。它是调和多项式的常数倍，故在原点也光滑；在边界求径向导数得到 $T_0z=(\ell/R)z$。第三十九章的球谐分解表明，各阶 $Y_\ell$ 在边界 $L^2$ 中构成完备的球谐系，故球的 Steklov 谱为 $\ell/R$，$\ell=0,1,\ldots$，重数为相应球谐空间的维数。特别地，$\sigma_1=1/R$。与边界 Laplace 特征值 $\ell(\ell+n-2)/R^2$ 相比，Steklov 特征值随球谐次数线性增长。

![单位圆盘中次数一、二、四的调和模式以及径向衰减](figures/54_disk_harmonic_steklov_modes.svg)

取单位圆盘及边界值 $z(\theta)=\cos(\ell\theta)$。其解析延拓为 $U(r,\theta)=r^\ell\cos(\ell\theta)$，边界上的外法向导数为 $\ell z$，因此 Steklov 特征值为 $\ell$。上图沿 $\theta=0$ 的射线绘制三个相应振幅，下图以各小扇环的中点值着色，展示调和延拓在圆盘内部的正负振荡。图中的色块仅为解析函数的离散绘制，不代表调和函数本身的分段常值近似定义。

离开球之后，可改用第五十三章的边界恒等式。若内部 $\operatorname{Ric}_f^\infty\ge0$，边界 $\mathrm{II}\ge c g_\Sigma$ 且 $H_f\ge h$，其中 $c,h>0$，则对任一正 Steklov 特征值 $\sigma$，将 $L_f U_z=0$、$v=\sigma z$ 代入 (53.2)，并在边界分部积分，得到

代入 (53.2)，左端为 $-\int_M(|\nabla^2U_z|^2+\operatorname{Ric}_f^\infty(\nabla U_z,\nabla U_z))\,d\mu\le0$。右端的混合项 $2\sigma\int_\Sigma z L_f^\Sigma z\,d\sigma_f=-2\sigma\int_\Sigma|\nabla_\Sigma z|^2\,d\sigma_f$，其余两项分别由 $H_f$ 和 $\mathrm{II}$ 的下界控制。
$$
 0\ge h\sigma^2\|z\|_\Sigma^2+
             (c-2\sigma)\int_\Sigma|\nabla_\Sigma z|^2\,d\sigma_f .
 \tag{54.5}
$$
若 $\sigma\le c/2$，右边的第一项为正、第二项非负，矛盾；所以 $\sigma_1>c/2$。这一论证只给出这条下界，并不把系数 $1/2$ 提升为 $1$；无权球的 $\sigma_1=c$ 正好说明还有距离。这里第二基本形式给切向梯度一个正项；下一章会直接把切向梯度的能量加入特征值问题。

## 习题

<div data-mb-exercise="ch54-ex01">

**练习 54.1。** 将 $f$ 改为 $f+b$（$b$ 为实常数），或将 $g$ 改为 $s^2g$（$s>0$、固定 $f$）。分别计算 $L_f$、$T_f$、Rayleigh 商和 $\sigma_k$ 的变化。

</div>

<div data-mb-exercise="ch54-ex02">

**练习 54.2。** 在 Euclidean 球 $B_R\subset\mathbb R^n$ 上令 $f=b|x|^2/2$、$b<0$。以坐标 $x_1$ 为试探函数，证明 $\sigma_1<1/R$，并说明 $x_1$ 本身是不是加权调和延拓。

</div>

<div data-mb-exercise="ch54-ex03">

**练习 54.3。** 令 $M=[0,a]\times Y$（$a>0$），$Y$ 为连通闭黎曼流形且维数至少一，取积度量、$f(t,y)=bt$。考虑在各边界分支上分别为常数的迹，求相应二维不变子空间上 $T_f$ 的两个特征值，并验证 $b\to0$ 时的极限。所得正特征值不一定是整个边界谱中的首个正值。

</div>

<div data-mb-exercise="ch54-ex04">

**练习 54.4。** 在 (54.5) 的曲率假设下，令 $z$ 为 $-L_f^\Sigma$ 的光滑正特征值 $\lambda$ 的特征函数；$L_f^\Sigma$ 是 $\Sigma$ 的加权 Laplace 算子。设 $U_z$ 为调和延拓，证明 $\lambda\ge hc$。核对无权球的首个正边界 Laplace 特征值取等。

</div>

<div data-mb-exercise="ch54-ex05">

**练习 54.5。** 加强 (54.5) 的内部条件为 $\operatorname{Ric}_f^\infty\ge Kg$（$K\ge0$）。对正 Steklov 特征值 $\sigma$，证明其边界迹的切向能量与平方范数之比不小于 $(K\sigma+h\sigma^2)/(2\sigma-c)$，并用无权球的一次坐标模式核对该式。

</div>

[查看本章题解](SOLUTIONS.md#第五十四章)
