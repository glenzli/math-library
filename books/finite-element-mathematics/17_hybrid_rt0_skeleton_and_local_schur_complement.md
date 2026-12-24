# 第十七章　先逐格解通量，只把边界势留到全局

用混合有限元时，公共边上的法向通量必须一致。第十二章直接给同一条边编同一个通量号；另一种做法，是先允许两个三角形各算各的，把不相容暂时留下，最后再用一份边上的势让两侧交换量相符。这个做法多引入了一类变量，却能把格内通量和格平均势全部消去。下面逐个消元，核对最后留下的正定矩阵解决的恰是原来的守恒问题。

## 17.1　一格的三条边，一次局部消元

沿用[第十二章](12_raviart_thomas_fluxes_and_cell_conservation.md)的 $RT_0$ 基 $\phi_i=(x-v_i)/(2|K|)$。在每格 $K$ 取几乎处处有统一正上下界的对称矩阵 $\mathsf A(x)$，用 $\sigma_h$ 逼近 $-\mathsf A\nabla u$。记 $q_K\in\mathbb R^3$ 为三条边的外向积分通量，$u_K$ 为格常势，$\lambda_K$ 为这三条边的势平均值。边势没有定为格势，也不是法向通量；每边只有一个全局 $\lambda_e$，但相邻两格的外向量暂时独立。令
$$
(M_K)_{ij}=\int_K\phi_i^T\mathsf A^{-1}\phi_j\,dx,\qquad
F_K=\int_K f\,dx,\qquad \mathbf 1=(1,1,1)^T .
$$
局部混合式是 $(\mathsf A^{-1}\sigma_h,\tau)_K-(u_K,\operatorname{div}\tau)_K+\sum_{e\subset\partial K}\lambda_e\int_e\tau\cdot n_K=0$，再加守恒 $\int_K\operatorname{div}\sigma_h=F_K$。用单位边通量基写出
$$
M_Kq_K-u_K\mathbf1+\lambda_K=0,\qquad \mathbf1^Tq_K=F_K . \tag{17.1}
$$
缩放已在单位积分基中，所以这里乘边势的不是边长；若把通量改记成边平均值，系数才会相应变化。

**定理 17.1（局部凝聚和常数核）。** 把 $M_K^{-1}$ 记为 $R_K$，令 $\alpha_K=\mathbf1^T R_K\mathbf1>0$，则
$$
u_K=\frac{F_K+\mathbf1^T R_K\lambda_K}{\alpha_K},
\qquad
q_K=b_K-C_K\lambda_K,\qquad
b_K=\frac{F_K R_K\mathbf1}{\alpha_K},\qquad
C_K=R_K-\frac{R_K\mathbf1\mathbf1^T R_K}{\alpha_K}. \tag{17.2}
$$
矩阵 $C_K$ 对称半正定，核恰为 $\operatorname{span}\{\mathbf1\}$，且 $\mathbf1^T b_K=F_K$。当 $F_K=0$，它的边势二次型就是局部通量能量：
$$
\lambda_K^TC_K\lambda_K=q_K^T M_Kq_K . \tag{17.3}
$$

**证明。** $M_K$ 是线性无关基在正定内积下的 Gram 矩阵。先由 (17.1) 解 $q_K=R_K(u_K\mathbf1-\lambda_K)$，再左乘 $\mathbf1^T$ 解得 (17.2)。对称性显然；在 $R_K$ 内积的 Cauchy–Schwarz 不等式中，把 $\lambda_K$ 向 $\mathbf1$ 投影就得到 $\lambda_K^TC_K\lambda_K\ge0$，等号恰为常量边势。$b_K$ 的分量和由 $\alpha_K$ 的定义给出。将第一式和 $q_K$ 配对，得一般恒等式 $q_K^TM_Kq_K=u_KF_K-\lambda_K^Tq_K$。当源为零时 $q_K=-C_K\lambda_K$，便是 (17.3)。因此仅给局部所有边势加相同常数并不改变通量，改变的是格势的基准。

## 17.2　只在公共边上合账

以 $E_K$ 表示从所有边上提取本格三个边分量的矩阵。定义整张网格的边矩阵及源向量
$$
L=\sum_K E_K^T C_K E_K,\qquad r=\sum_K E_K^T b_K . \tag{17.4}
$$
这里的 $L$ 作用在边势上，不是直接在顶点上构造 Laplacian。逐边的外向合量等于 $r-L\lambda$。在 Dirichlet 边 $D$ 给定边平均 $\lambda_D=g_D$，在内部边 $I$ 令合量为零，方程是
$$
L_{II}\lambda_I=r_I-L_{ID}g_D . \tag{17.5}
$$

**定理 17.2（全局正定性与守恒）。** 假设每个按共边相连的三角形分支都碰到至少一条 Dirichlet 边。则 (17.5) 在内部边空间上正定，所得局部场拼成 $H(\operatorname{div})$ 通量；恢复的 $(\sigma_h,u_h)$ 恰是同一份扩散系数与边界数据的 $RT_0$ 混合解。

**证明。** 在齐次 Dirichlet 的边增量上，
$$
\lambda_I^TL_{II}\lambda_I=\sum_K (E_K\lambda)^T C_K(E_K\lambda)\ge0 .
$$
若为零，每格三边的增量相等；共边的同一自由度迫使相邻格常量相同；由于每个分支至少一条边的增量为零，各分支都只能为零。把 (17.5) 的结果代回 (17.2)，内部边两侧向外通量的和恰为零，因每边法向分量为常数，法向迹也匹配。逐格散度等于 $F_K/|K|$。将局部第一式对全局法向连续测试场求和，内部 $\lambda$ 边项两两消去，只剩给定 Dirichlet 项，正是混合式。反过来，该混合式的齐次差在通量上能量为零，故差通量为零；再用第十二章的散度满射，格势的差也只能为零。两套方法因而并不改变离散物理量，只改变了求解时先消去哪些量。

## 17.3　看到一份能手算的边矩阵

若 $\mathsf A$ 在格内为常矩阵，令 $w_K$ 是三个边中点值为 $\lambda_K$ 的仿射函数。在 $F_K=0$ 时，局部场就是 $-\mathsf A\nabla w_K$：它散度为零，且局部第一式由分部积分给出，格势取 $w_K$ 的格平均。由 (17.3)，边矩阵能量可写成 $|K|\nabla w_K^T\mathsf A\nabla w_K$。这是[第十三章](13_crouzeix_raviart_and_rt_flux_reconstruction.md)边中点势的局部版本；混成消元本身并不要求 $\mathsf A$ 为格常数。

**例 17.3（单位直角三角形）。** 顶点依次取 $(0,0),(1,0),(0,1)$，$\mathsf A=I$。相应三个外向自由度的矩阵为
$$
M=\frac16\begin{pmatrix}1&0&0\\0&2&-1\\0&-1&2\end{pmatrix},\qquad
C=\begin{pmatrix}4&-2&-2\\-2&2&0\\-2&0&2\end{pmatrix},\qquad
b=\frac F3\mathbf1 . \tag{17.6}
$$
例如 $\int_K |x|^2\,dx=1/6$ 而 $\int_K x_i\,dx=1/6$，直接代入 $M$ 的定义便可得到第一矩阵。给斜边势一、两直角边势零并令 $F=0$，斜边向外通量为 $-4$，两直角边各为 $2$。边上的势变大不是外向通量一定变大：$\sigma=-\mathsf A\nabla u$ 的符号本来就使高势边向格内送量。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 在代数模型 (17.1) 取 $M=\operatorname{diag}(1,2,4)$、$F=3$、$\lambda=(1,0,-1)^T$。求 $u$ 和三个通量；若三边的势都再加二，有哪些量改变？

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 对一般正定 $M$，比较两个局部试验：同一常数设于三边且 $F=0$；同一常数设于三边且 $F\ne0$。用源项解给出第二个试验的通量能量，它是否依赖边上常数的大小？

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 用 (17.1) 证明在 $F=0$ 时，$q$ 是 $z^TMz/2+\lambda^Tz$ 在 $\mathbf1^Tz=0$ 上的唯一极小点。据此证明 $\lambda^TC\lambda$ 等于 $(\lambda^T z)^2/(z^TMz)$ 在非零守恒向量 $z$ 上的上确界，并指出何时这一数值为零。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 两个例 17.3 的全等三角形沿各自斜边相接。第一格 $\mathsf A=I,F=2$，第二格 $\mathsf A=3I,F=1$，外边势都为零。求公共边势和两侧外向通量，核对这条边的守恒和两个单元的各自收支。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 在例 17.3 的参考三角形上改取 $\mathsf A=\operatorname{diag}(a,b)$，其中 $a,b>0$，源为零。不求逆质量矩阵，直接由三条边上的中点势写出 $C$ 的三个对角项与三个不同的非对角项。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
