# 第三十一章　负 Ricci 曲率为什么排斥连续的等距转动

圆球不改变距离就能连续转动，平坦环面也能连续平移。一个紧黎曼流形若在所有方向都有负 Ricci 曲率，还能不能有类似的连续运动？上一章借正 Ricci 曲率排除了调和一形式；这次仍要对同一个曲率缩并作分部积分，但 Killing 方程把一个导数交换了符号，阻止连续等距运动的便成了负 Ricci。

## 31.1 等距运动的瞬时方程

设 $(M,g)$ 为连通黎曼流形，暂不要求紧。一个光滑向量场 $X$ 若满足 $\mathcal L_Xg=0$，称为 **Killing 场**。若 $\Phi_t$ 为它的局部流，则
$$
\frac{d}{dt}\Phi_t^*g=\Phi_t^*(\mathcal L_Xg),
$$
所以 Killing 条件等价于流在其定义域内保距离的局部度量（是局部等距微分同胚）。设 $\alpha=X^\flat=g(X,-)$，则由度量相容和无挠性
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
它说 $\nabla X$ 作为一点的线性映射是斜对称的：允许无穷小转动，但没有一阶伸展。在正交基中取迹得到 $\delta\alpha=0$。这还没有推出 $d\alpha=0$，因为 $d\alpha$ 读的正是 $\nabla\alpha$ 的反对称部分。

## 31.2 和调和条件相反的积分符号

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
将最后的求导次序换过来：$\sum_i\nabla_j\nabla_i\alpha_i=0$，因为 $\delta\alpha=0$；余下是交换子，正是 (30.4) 算出的 $\operatorname{Ric}(e_j,X)$。所以粗糙 Laplace 恒等式成立。再用 (30.2) 得 Hodge 恒等式，或对粗糙 Laplace 式作积分配对得到 (31.3)；度量换指标保持 $\nabla$ 的范数。

**推论 31.2（非正 Ricci 的等距速度）。** 在连通定向闭流形上，若 $\operatorname{Ric}\le0$，全部 Killing 场都是平行场。若在某一点 $\operatorname{Ric}$ 负定，则没有非零 Killing 场。

**证明。** (31.3) 左边非负、右边非正，因此两边都零。左边为零推出 $\nabla X=0$；右边由连续性及 $\operatorname{Ric}(X,X)\le0$ 推得每点取零。若在一点负定，则 $X$ 该点为零，平行性使其处处为零。平行场反过来满足 (31.1)，所以在非正 Ricci 下已得到整个空间。

注意这是对等距流的限制，不能据此断言一个负曲率流形没有孤立的等距变换。平坦环面的结果则是所有 Killing 场都是平移的速度；虽然某些环面另有离散旋转，其无穷小欧氏旋转通常不能下降成这个环面上的向量场。

## 31.3 给一点的速度和转轴，就固定整个场

**定理 31.3（一阶喷流决定 Killing 场）。** 若 $M$ 连通，固定 $p\in M$，则 Killing 场由 $X(p)$ 和斜对称线性映射 $(\nabla X)_p$ 唯一决定。其空间的维数至多
$$
n+\frac{n(n-1)}2=\frac{n(n+1)}2 .
\tag{31.4}
$$
这一定理不要求流形完备或紧。

**证明。** 只需考虑两场之差在 $p$ 的这两项都为零。取从 $p$ 发出的一条短测地线 $\gamma$，在紧短线段邻域上可取统一的一段局部流。$\Phi_t$ 局部等距，保存 Levi-Civita 联络（由无挠、度量相容的唯一性），所以 $\Phi_t\circ\gamma$ 是保仿射参数的测地线族。对 $t$ 求变分，[第十一章](11_geodesic_variations_and_jacobi_fields.md)的 Jacobi 方程说明 $J=X|_\gamma$ 是 Jacobi 场，初值是 $J(0)=X(p)$ 与 $\nabla_{\dot\gamma}J(0)=(\nabla X)_p\dot\gamma(0)$。两者都为零时，线性二阶常微分方程的唯一性给 $J\equiv0$。由法邻域中每个点都可用这样的径向测地连接，$X$ 在 $p$ 的一个邻域上为零。因而“场值和一阶导数都为零”的点集既开又闭，在连通 $M$ 上只能是全体。最后，(31.1) 说明 $(\nabla X)_p$ 落在维数 $n(n-1)/2$ 的斜对称线性空间，与点值的 $n$ 维合起来给上界。

**例题 31.4（圆球达到上界）。** 将 $S^n_r$ 放在 $\mathbb R^{n+1}$ 中，每个斜对称矩阵 $A$ 给切向量场 $X_A(q)=Aq$，因为 $g_{\rm Eucl}(Aq,q)=0$。其流 $e^{tA}$ 为正交变换在球面上的限制，故 $X_A$ 是 Killing 场。若 $X_A$ 恒零，则 $A$ 消去所有球面向量，它们张成 $\mathbb R^{n+1}$，所以 $A=0$。这种例子已给 $n(n+1)/2$ 个独立方向，恰达到 (31.4)，同时也说明正 Ricci 不像负 Ricci 那样排斥连续等距。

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
