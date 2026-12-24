# 第十八章　Steklov 的质量在边界上，域导数要多算哪一项

上几章计算 Dirichlet 谱时，质量来自区域内部；而 Steklov 问题的质量写在边界积分里。移动一小段边界，除了改变调和延拓的能量，也改变这段边界的长度。漏掉后一项，即使最简单的整圆放大也会算错。下面把二者拉回同一块区域，在重特征值处保留所有交叉项，再看哪些边界位移是改形状、哪些只是换了参数。

## 18.1　在固定区域里分开能量和边界质量

设 $\Omega\subset\mathbb R^2$ 光滑、有界、连通。Steklov 弱问题是在 $H^1(\Omega)$ 中找非零 $u$ 与 $\sigma$ 使
$$
a_0(u,v)=\sigma b_0(u,v),\qquad
a_0(u,v)=\int_\Omega\nabla u\cdot\nabla v\,dx,\qquad
b_0(u,v)=\int_{\partial\Omega}uv\,ds . \tag{18.1}
$$
它对应 $\Delta u=0$、$\partial_n u=\sigma u$。设 $n$ 为外单位法向，$\Phi_t=\operatorname{id}+tV+O(t^2)$ 是闭域上的光滑变形，余项在 $C^1$ 中有界；记 $h=V\cdot n$、$V_\tau=V-hn$，用 $H=\operatorname{div}_{\partial\Omega}n$ 表示带符号曲率，圆的 $H=1/R$。把测试函数和试探函数随 $\Phi_t$ 搬运，则回到固定域后的双线性型满足
$$
\begin{aligned}
a'_0(u,v)&=\int_\Omega\bigl[(\operatorname{div}V)\nabla u\cdot\nabla v-
\nabla u^T(DV+DV^T)\nabla v\bigr]\,dx,\\
b'_0(u,v)&=\int_{\partial\Omega}uv\,\operatorname{div}_{\partial\Omega}V\,ds .
\end{aligned} \tag{18.2}
$$
第一式来自梯度的逆转置和面积 Jacobian；第二式只取边界切向长度的变化。具体地，弧长参数的切向单位向量为 $\tau$，变形后长度率是 $|D\Phi_t\,\tau|=1+t\,\tau^TDV\,\tau+O(t^2)$，其线性项就是切向散度。

## 18.2　从固定域的谱簇到边界 Hadamard 矩阵

**定理 18.1（Steklov 谱簇的边界矩阵）。** 设 $\sigma$ 是一簇重数 $m$ 的完整特征值，取原特征空间在 $b_0$ 下的正交归一基 $u_1,\ldots,u_m$。令
$$
M(h)_{ij}=\int_{\partial\Omega}h\,
\bigl(\nabla_\tau u_i\cdot\nabla_\tau u_j
-\sigma^2 u_i u_j-\sigma H u_i u_j\bigr)\,ds . \tag{18.3}
$$
设其特征值 $\mu_1\le\cdots\le\mu_m$。扰动后的簇按升序排列时，第 $j$ 项在 $t>0$ 的展开为 $\sigma+t\mu_j+O(t^2)$，在 $t<0$ 为 $\sigma+t\mu_{m+1-j}+O(t^2)$。简单分支的导数就是同式中的单个积分。

**证明。** 首先给 $H^1(\Omega)$ 加上内积 $c_0=a_0+b_0$。这个范数等价于常用的 $H^1$ 范数：若无下界常数，可取 $H^1$ 范数为一且梯度和边界迹都趋零的一列。由紧嵌入可沿子列在 $L^2(\Omega)$ 收敛，弱 $H^1$ 极限的梯度为零，故是常数；迹连续性结合边界迹趋零迫使常数为零，与梯度趋零且 $H^1$ 范数一矛盾。上界由迹不等式给出。

在这个内积下令 $C_t,B_t$ 分别表示 $c_t=a_t+b_t$ 与 $b_t$ 的 Riesz 算子。$C_0=I$，且小 $t$ 时 $C_t$ 正定。$B_t$ 经由紧迹 $H^1(\Omega)\to L^2(\partial\Omega)$ 及边界长度因子分解，因而是紧、自伴、非负算子。域上的弱方程等价于 $K_t=C_t^{-1/2}B_t C_t^{-1/2}$ 上的紧谱问题，对应特征值为 $(1+\sigma_t)^{-1}$。由 (18.2) 有算子范数的一阶展开，余项为 $O(t^2)$。在 $I$ 附近展开逆平方根，
$$
K'_0=B'_0-\tfrac12(C'_0B_0+B_0C'_0).
$$
对对应孤立谱簇，应用[第十六章引理 16.1](16_hadamard_matrix_for_dirichlet_clusters.md)。原簇在 $c_0$ 中的归一基是 $u_i/\sqrt{1+\sigma}$，$B_0$ 在它上乘 $(1+\sigma)^{-1}$。所以压缩到这组基的矩阵元素是
$$
-\frac{a'_0(u_i,u_j)-\sigma b'_0(u_i,u_j)}{(1+\sigma)^2}.
$$
取回 $\sigma_t=(\text{紧算子特征值})^{-1}-1$，一阶矩阵正是 $a'_0-\sigma b'_0$ 在边界归一基中的表示。对 $t$ 的两侧按升序重排，可得所列顺序。

最后将这份一阶矩阵化成边界积分。对同簇中的两个调和函数 $u,v$，(18.2) 的第一被积式是向量场
$$
(\nabla u\cdot\nabla v)V-(V\cdot\nabla u)\nabla v-(V\cdot\nabla v)\nabla u
$$
的散度：对每项微分，含二阶导数的交叉项抵消，另两项因 $\Delta u=\Delta v=0$ 消失。其外向通量为
$$
h(\nabla_\tau u\cdot\nabla_\tau v-\sigma^2uv)
-\sigma V_\tau\cdot\nabla_\tau(uv).
$$
另一方面 $\operatorname{div}_{\partial\Omega}V=\operatorname{div}_{\partial\Omega}V_\tau+Hh$，在封闭边界上分部积分给 $\int uv\,\operatorname{div}_{\partial\Omega}V_\tau=-\int V_\tau\cdot\nabla_\tau(uv)$。所以 $a'_0-\sigma b'_0$ 中切向项正好相消，余下 (18.3)。曲率项来自边界质量，不在 Dirichlet 的域内质量公式中。相近的形状导数推导可参读[关于 Steklov 形状导数的附录](https://webusers.imj-prg.fr/~jimmy.lamboley/fichiers/DKL-Wentzell-revised-version.pdf)。

**例 18.2（整体放大检验符号）。** 对 $\Omega_t=(1+t)\Omega$，一个调和函数移到放大后的区域，法导数缩成原来的 $(1+t)^{-1}$，所以全谱精确乘 $(1+t)^{-1}$。原簇的每个斜率都是 $-\sigma$，对称矩阵 (18.3) 因而是 $-\sigma I_m$。这条核对也说明：即使只考虑面积和长度一起正常缩放的简单变形，也不能只搬 Dirichlet 最后一项来代替 (18.3)。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 把域放大成 $(1+pt)\Omega$，其中 $p$ 为固定实常数。直接从 $a_t,b_t$ 的缩放求 Steklov 整簇的一阶矩阵，并把结果写成对 $h=p\,x\cdot n$ 的积分等式。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 对平移场 $V(x)=w$，从 (18.2) 判断 $a'_0$ 与 $b'_0$。据此对常向量 $w$ 写出一条边界积分恒等式，说明切向分量不应单独当成物理变形。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 证明光滑连通域的 $\sigma=0$ 零特征空间恰为常数，并用 (18.3) 说明对任意边界位移其斜率为零。此处为什么可以在紧谱算子中保留零 Steklov 簇？

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 在半径 $R$ 的圆上，取纯切向 $V=\sin(2\theta)\,\tau$；用 $u=(\pi R)^{-1/2}(r/R)\cos\theta$。计算 $b'_0(u,u)$ 与 $a'_0(u,u)$，说明为何一项各自可以非零、谱的一阶效应却为零。

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 对一个正的重簇 $\sigma>0$，证明簇内所有成员的和与所有成员的乘积在 $t=0$ 都可微，分别给导数。若排序后的单个成员没有双侧导数，这与刚证明的结论有何区别？

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
