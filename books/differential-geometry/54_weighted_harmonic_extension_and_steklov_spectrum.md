# 第五十四章　固定边界温度后，向外的通量会有哪些特征值

把一块圆盘的边缘温度设成一圈正弦波，内部达到平衡时，温度会向圆心逐渐变平。边缘越快地冷热交替，维持这种分布通常需要越大的通量。这里要比较的不是内部温度和内部热源，而是边界温度和它造成的法向通量。两者恰成比例时，比例数便成为一种只在边界上归一化的特征值。

## 54.1 边界值决定内部的最小能量

沿用第五十三章的约定：$(M^n,g)$ 为紧连通光滑黎曼流形，$n\ge2$，边界 $\Sigma=\partial M$ 非空且光滑，不必连通；$f\in C^\infty(M)$ 光滑至边界。记 $d\mu=e^{-f}dV_g$、$d\sigma_f=e^{-f}dS_g$，$\nu$ 为外法向，$L_f=\Delta-\langle\nabla f,\nabla\cdot\rangle$。使用实值函数，边界 $L^2$ 内积写作 $(\cdot,\cdot)_\Sigma$。

在 Euclidean 半空间的局部模型中，令 $t\ge0$ 向内部，$x$ 为切向坐标。边界模式 $\cos(\xi\cdot x)$（$\xi\ne0$）有有界调和延拓 $e^{-|\xi|t}\cos(\xi\cdot x)$：法向二阶导数乘 $|\xi|^2$，恰好抵消切向 Laplace 算子。因为 $\partial_\nu=-\partial_t$，外法向导数为 $|\xi|\cos(\xi\cdot x)$，符号为正。紧流形上不必有这些坐标模式，但这个正号仍来自能量。

使用标准 Sobolev 迹定理与椭圆正则性，其版本见[来源说明](SOURCES.md#第五十四与五十五章)。写 $\operatorname{Tr}:H^1(M)\to H^{1/2}(\Sigma)$ 为光滑限制的连续延拓；空间以局部坐标的 Sobolev 范数和分割统一定义，采用光滑正权不改变这些空间。迹满射，有有界右逆，核为 $H^1_0(M)$。此外存在常数 $C$ 使
$$
 \|u\|_{L^2(M,d\mu)}
 \le C\bigl(\|\nabla u\|_{L^2(M,d\mu)}+\|\operatorname{Tr}u\|_{L^2(\Sigma,d\sigma_f)}\bigr).
 \tag{54.1}
$$
否则可取左边为 $1$、右边括号趋于 $0$ 的函数列。由 Rellich 紧嵌入，某子列在 $L^2(M)$ 强收敛，而梯度趋于零，故极限的弱梯度为零，且子列在 $H^1(M)$ 也强收敛。连通性使极限为常数，迹的连续性使这个常数为零，和其 $L^2$ 范数为 $1$ 矛盾。

对 $z\in H^{1/2}(\Sigma)$，令 $U_z$ 为迹等于 $z$ 且使 $E(u)=\int_M|\nabla u|^2\,d\mu$ 最小的函数。取迹的一个延拓 $u_0$，在 $u_0+H^1_0(M)$ 中求解：由 (54.1)，梯度内积给 $H^1_0(M)$ 一个等价的 Hilbert 范数，Riesz 表示定理唯一给出 $U_z-u_0$，使
$$
 \int_M\langle\nabla U_z,\nabla\varphi\rangle\,d\mu=0
 \qquad(\varphi\in H^1_0(M)).
$$
这是 $L_f U_z=0$ 的弱形式。对任一同迹的 $u$，交叉项为零，故
$$
 E(u)=E(U_z)+E(u-U_z).
 \tag{54.2}
$$
零迹函数仅在本身为零时能量为零。因此最小者存在且唯一；方程的线性与唯一性也给出 $z\mapsto U_z$ 线性。对光滑 $z$，Dirichlet 正则性给 $U_z$ 光滑至边界。

## 54.2 从二次型读出边界谱

定义对称双线性型
$$
 q(z,w)=\int_M\langle\nabla U_z,\nabla U_w\rangle\,d\mu
 \qquad (z,w\in H^{1/2}(\Sigma)).
$$
它在 $H^{1/2}(\Sigma)$ 上有界：由有界迹右逆及最小性，$q(z,z)\le C_1\|z\|_{H^{1/2}}^2$，再用 Cauchy–Schwarz。因而定义 Dirichlet 到 Neumann 算子 $T_f:H^{1/2}(\Sigma)\to H^{-1/2}(\Sigma)$，由对偶配对 $\langle T_fz,w\rangle=q(z,w)$ 给出（用 $d\sigma_f$ 识别光滑函数与对偶元）。对任意 $\psi\in H^1(M)$，由 $\psi-U_{\operatorname{Tr}\psi}$ 为零迹，$\langle T_fz,\operatorname{Tr}\psi\rangle=\int_M\langle\nabla U_z,\nabla\psi\rangle\,d\mu$，这就是弱 Neumann 数据的含义。若 $z$ 光滑，以 Green 公式即得 $T_fz=\partial_\nu U_z$。此处对偶积分使用的测度已经含权重，不再给 $\partial_\nu U_z$ 额外乘 $e^{-f}$。

设 $\Sigma$ 含多个分支。若 $q(z,z)=0$，则 $U_z$ 在连通的 $M$ 上为一个常数，所以所有分支都必须取同一个常值。这和只在各分支内部测量切向变化的算子不同。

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

由紧自伴谱定理，取 $L^2$ 正交基 $e_j$，$Re_j=r_je_j$，其中 $r_j>0$ 按降序趋于 $0$。于是 $q(e_j,w)=(r_j^{-1}-1)(e_j,w)_\Sigma$，故 $\sigma_j=r_j^{-1}-1$，零空间由前述能量判别确定。弱等式给出 $U_{e_j}$ 的 Neumann 数据 $\sigma_je_j\in H^{1/2}$，因而 $U_{e_j}\in H^2(M)$；再取迹并迭代 Neumann 正则性，$U_{e_j}$ 属于每个整数阶 Sobolev 空间，因而光滑。最后，$e_j/\sqrt{1+\sigma_j}$ 也是型 $a$ 的正交规范基：若 $a(z,e_j)=0$ 对每个 $j$，则 $(z,e_j)_\Sigma=0$ 对每个 $j$，从而 $z=0$。按这套基展开 $q$，在前 $k+1$ 项张成的空间上商不超过 $\sigma_k$；任意其他 $k+1$ 维子空间有非零向量与前 $k$ 项正交，其商不小于 $\sigma_k$。同样，在常数的正交补上取第一项即得 (54.4)。

相应的经典边值方程是 $L_f U_z=0$、$\partial_\nu U_z=\sigma z$；$\sigma$ 不出现在内部方程。由 (54.2)，也可在所有平均迹为零且迹非零的 $u\in H^1(M)$ 上用 $E(u)/\|\operatorname{Tr}u\|_\Sigma^2$ 求 (54.4)；此时无需事先解出延拓，任一试探函数就给上界。

## 54.3 球面频率与曲率下界

在无权 Euclidean 球 $B_R\subset\mathbb R^n$ 中，取 $Y_\ell$ 为对应于 $\ell$ 次齐次调和多项式的球面函数。在 $r=R$ 令 $z(R\theta)=Y_\ell(\theta)$，则 $U_z(r\theta)=(r/R)^\ell Y_\ell(\theta)$。它是调和多项式的常数倍，原点也光滑；在边缘求径向导数给 $T_0z=(\ell/R)z$。第三十九章球谐分解说明这些 $Y_\ell$ 在边界 $L^2$ 中完备，所以球的 Steklov 谱为 $\ell/R$，$\ell=0,1,\ldots$，重数为相应球谐空间的维数。特别地，$\sigma_1=1/R$。对比边界 Laplace 的特征值 $\ell(\ell+n-2)/R^2$，法向通量按频率而不是频率平方增长。

离开球之后，可改用第五十三章的边界恒等式。若内部 $\operatorname{Ric}_f^\infty\ge0$，边界 $\mathrm{II}\ge c g_\Sigma$ 且 $H_f\ge h$，其中 $c,h>0$，则对任一正 Steklov 特征值 $\sigma$，将 $L_f U_z=0$、$v=\sigma z$ 代入 (53.2)，并在边界分部积分，得到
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

**练习 54.3。** 令 $M=[0,a]\times Y$（$a>0$），$Y$ 为连通闭黎曼流形且维数至少一，取积度量、$f(t,y)=bt$。只看在每个边界分支都为常数的迹，求这二维子空间上 $T_f$ 的两个特征值，并核对 $b\to0$ 的极限。不要假定其中正值必为全边界的首个正值。

</div>

<div data-mb-exercise="ch54-ex04">

**练习 54.4。** 在 (54.5) 的曲率假设下，令 $z$ 为 $-L_f^\Sigma$ 的光滑正特征值 $\lambda$ 的特征函数；$L_f^\Sigma$ 是 $\Sigma$ 的加权 Laplace 算子。设 $U_z$ 为调和延拓，证明 $\lambda\ge hc$。核对无权球的首个正边界 Laplace 特征值取等。

</div>

<div data-mb-exercise="ch54-ex05">

**练习 54.5。** 加强 (54.5) 的内部条件为 $\operatorname{Ric}_f^\infty\ge Kg$（$K\ge0$）。对正 Steklov 特征值 $\sigma$，证明其边界迹的切向能量与平方范数之比不小于 $(K\sigma+h\sigma^2)/(2\sigma-c)$，并用无权球的一次坐标模式核对该式。

</div>

[查看本章题解](SOLUTIONS.md#第五十四章)
