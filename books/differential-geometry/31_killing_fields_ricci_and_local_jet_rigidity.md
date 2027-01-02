# 第三十一章　Killing 场、Ricci 曲率与一阶初值唯一性

Killing 场是局部等距变换的无穷小生成元。本章建立 Killing 场的二阶微分恒等式及其积分形式，研究非正 Ricci 曲率对闭流形上 Killing 场的限制，并利用 Jacobi 场证明 Killing 场的一阶初值唯一性。与上一章调和一形式的 Bochner 恒等式相比，此处积分恒等式中 Ricci 项的符号相反。

## 31.1　Killing 方程与局部等距流

设 $(M,g)$ 为连通黎曼流形，暂不要求紧。一个光滑向量场 $X$ 若满足 $\mathcal L_Xg=0$，称为 **Killing 场**。若 $\Phi_t$ 为它的局部流，则
$$
\frac{d}{dt}\Phi_t^*g=\Phi_t^*(\mathcal L_Xg),
$$
因此 Killing 条件等价于局部流保持度量张量，即在流存在的开域上 $\Phi_t^*g=g$。局部等距映射保持曲线长度，但对不限制于该域的全局距离不能仅凭局部性作断言。反向在 $t=0$ 对等式求导即得 Killing 条件。设 $\alpha=X^\flat=g(X,-)$，则由度量相容和无挠性
$$
\begin{aligned}
(\mathcal L_Xg)(Y,Z)&=Xg(Y,Z)-g([X,Y],Z)-g(Y,[X,Z])\\
&=g(\nabla_YX,Z)+g(\nabla_ZX,Y).
\end{aligned}
$$
故 Killing 条件是
$$
\nabla_i\alpha_j+\nabla_j\alpha_i=0.
\tag{31.1}
$$
因此 $\nabla X$ 在每一点都是斜对称的线性映射。以正交基取迹，并由 (30.1) 的点态余微分公式 $\delta\alpha=-\sum_i\nabla_i\alpha_i$，得 $\delta\alpha=0$。这里公式本身不需要紧性；在非紧情形可用紧支集形式定义形式伴随。这并不蕴含 $d\alpha=0$，因为 $d\alpha$ 由 $\nabla\alpha$ 的反对称部分决定。

## 31.2　Killing–Bochner 恒等式

**定理 31.1（Killing–Bochner 恒等式）。** 令 $X$ 为 Killing 场，$\alpha=X^\flat$，采用[第三十章](30_bochner_identity_and_harmonic_one_forms.md)的一形式 Laplace 号约定，则
$$
\nabla^*\nabla\alpha=\operatorname{Ric}^\sharp\alpha,
\qquad
\Delta_H\alpha=2\operatorname{Ric}^\sharp\alpha .
\tag{31.2}
$$
若 $M$ 定向、紧而无边界，则
$$
\int_M|\nabla X|^2\,dV=\int_M\operatorname{Ric}(X,X)\,dV .
\tag{31.3}
$$

**证明。** 在一点选测地正交标架，给 (31.1) 再作一次协变导数并缩并，得到
$$
(\nabla^*\nabla\alpha)_j
=-\sum_i\nabla_i\nabla_i\alpha_j
=\sum_i\nabla_i\nabla_j\alpha_i.
$$
交换最后一式的求导次序。因迹与协变导数由度量相容性可交换，$\sum_i\nabla_j\nabla_i\alpha_i=0$ 来自 $\delta\alpha=0$，余下的协变导数交换子由 (30.4) 等于 $\operatorname{Ric}(e_j,X)$，即得粗糙 Laplace 恒等式。再由 (30.2) 得 Hodge 恒等式；对粗糙 Laplace 恒等式作积分配对即得 (31.3)，其中利用度量换指标保持 $\nabla$ 的范数。

**推论 31.2（非正 Ricci 曲率下的 Killing 场）。** 在连通定向闭流形上，若 $\operatorname{Ric}\le0$，全部 Killing 场都是平行场。若在某一点 $\operatorname{Ric}$ 负定，则没有非零 Killing 场。

**证明。** (31.3) 左侧非负而右侧非正，因此均为零。由左侧为零得 $\nabla X=0$；右侧为零结合连续性及 $\operatorname{Ric}(X,X)\le0$，知该函数处处为零。若 Ricci 在某点负定，则 $X$ 在该点取零值，沿任意光滑路径的平行移动均保持零向量，由流形连通从而分段光滑路径连通，知其处处为零。反之，任何平行向量场均满足 (31.1)，故非正 Ricci 情形下 Killing 场空间恰为平行向量场空间。

该推论只限制由 Killing 场生成的等距变换族，并不排除离散等距变换。在平坦环面上，Killing 场均来自平移；某些平坦环面另有离散的旋转等距变换，但相应欧氏旋转的无穷小生成元通常不能下降为环面上的向量场。

## 31.3　Killing 场的一阶初值唯一性

**定理 31.3（Killing 场的一阶初值唯一性）。** 若 $M$ 连通，固定 $p\in M$，则 Killing 场由 $X(p)$ 和斜对称线性映射 $(\nabla X)_p$ 唯一决定。其空间的维数至多
$$
n+\frac{n(n-1)}2=\frac{n(n+1)}2 .
\tag{31.4}
$$
这一定理不要求流形完备或紧。

**证明。** 只须证明在 $p$ 处取值及一阶协变导数均为零的 Killing 场恒为零。取从 $p$ 出发的短测地线 $\gamma$，在其紧线段的邻域内可取统一的局部流存在时间。$\Phi_t$ 为局部等距映射，由无挠、度量相容联络的唯一性可知其保持 Levi-Civita 联络，故 $\Phi_t\circ\gamma$ 是保持仿射参数的测地线变分。对 $t$ 作变分，由[第十一章](11_geodesic_variations_and_jacobi_fields.md)的 Jacobi 方程知 $J=X|_\gamma$ 是 Jacobi 场，初值为 $J(0)=X(p)$、$\nabla_{\dot\gamma}J(0)=(\nabla X)_p\dot\gamma(0)$。二者均为零时，由线性二阶常微分方程的唯一性得 $J\equiv0$。因法邻域中的每一点均可由上述径向测地线连接，$X$ 在 $p$ 的某邻域内恒为零。故场值与一阶导数均为零的点集既开又闭，由连通性知其为整个 $M$。最后，由 (31.1) 知 $(\nabla X)_p$ 属于维数为 $n(n-1)/2$ 的斜对称线性空间，与点值空间的 $n$ 维相加即得上界。

**例题 31.4（圆球达到上界）。** 将 $S^n_r$ 放在 $\mathbb R^{n+1}$ 中，每个斜对称矩阵 $A$ 给切向量场 $X_A(q)=Aq$，因为 $g_{\rm Eucl}(Aq,q)=0$。其流 $e^{tA}$ 为正交变换在球面上的限制，因为 $\frac{d}{dt}(e^{tA})^Te^{tA}=(e^{tA})^T(A^T+A)e^{tA}=0$，且初值为恒等矩阵，故 $X_A$ 是 Killing 场。若 $X_A$ 恒零，则 $A$ 消去所有球面向量，它们张成 $\mathbb R^{n+1}$，所以 $A=0$。这种例子已给 $n(n+1)/2$ 个独立方向，恰达到 (31.4)，同时也说明正 Ricci 不像负 Ricci 那样排斥连续等距。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 在半径 $r$ 的圆二球面上，用方向 $\theta,\phi$ 的单位正交框架计算 $X=\partial_\phi$ 的 $\nabla X$。分别算 $\int|\nabla X|^2$ 与 $\int\operatorname{Ric}(X,X)$，检验二者相等却不必逐点相等。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 证明标准平坦 $T^2=\mathbb R^2/\mathbb Z^2$ 的 Killing 场都来自平移。写出平面旋转场 $X=-y\partial_x+x\partial_y$ 在单位整数平移下的变换，指出它不能下降的具体原因。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 令 $N$ 为 Ricci 负定的连通定向闭流形，$M=N\times T^k$ 用积度量。求出全部 Killing 场，说明 $k>0$ 时不能由 $N$ 的负定性直接推出积上没有连续等距运动。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 在连通定向闭流形上，证明一个向量场的度量对偶若同时调和且满足 Killing 条件，则它必平行，不论 Ricci 的符号。给一个非零的兼具两种性质的例子，再给一个非零 Killing 但不是调和的例子。如果仅在开流形上假定点态方程 $\Delta_H\alpha=0$，平行结论仍成立吗？

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 在 $S^n_r$ 上固定 $p$。证明所有在 $p$ 为零的 Killing 场恰来自满足 $Ap=0$ 的环境斜对称矩阵 $A$，并求这个空间维数。若 $v\in T_pS^n_r$，给出这些场的 $(\nabla_vX_A)_p$ 的表达式。

</div>
