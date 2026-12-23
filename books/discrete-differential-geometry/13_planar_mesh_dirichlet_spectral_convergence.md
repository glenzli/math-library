# 第十三章　平面网格细化时特征值与特征函数怎样收敛

一张网格能算出一串 Laplace 特征值，但把三角形不断切小之后，这些数为何会逼近原区域自身的频率？只说网格更细还不够：极瘦的三角形可能让一个很小的顶点误差变成很大的梯度误差。这里固定一个平面多边形区域，明确控制网格形状，先证明任意有限组连续模态都能用网格函数同时逼近，再让两边的变分式相遇。这样既能区分一致质量给出的严格上界和集中质量的不同方向，也能解释重特征值时什么叫一支离散模态收敛。

## 13.1 连续问题和细化条件

设 $\Omega\subset\mathbb R^2$ 是有界连通 Lipschitz 多边形区域，$H_0^1(\Omega)$ 取紧支撑光滑函数在 $H^1$ 范数下的闭包。记
$$
a(u,v)=\int_\Omega\nabla u\cdot\nabla v,\qquad
m(u,v)=\int_\Omega uv.
$$
固定 Dirichlet 条件时，Poincaré 不等式使 $a$ 为等价的 Hilbert 内积；Rellich 紧嵌入给 $H_0^1\hookrightarrow L^2$ 紧。由 Lax–Milgram，在 $f\in L^2$ 时可解 $a(u,v)=m(f,v)$，得到 $L^2$ 上的紧自伴正算子；它是单射，因为 $C_c^\infty(\Omega)$ 在 $L^2$ 稠密。应用紧自伴谱定理，得到按重数非降的正 Dirichlet 特征值 $\Lambda_k\to\infty$，以及 $L^2$ 正交归一的弱特征函数 $\phi_k$。其变分式为
$$
\Lambda_k
=\min_{\dim E=k,\ E\subset H_0^1}
  \ \max_{0\ne u\in E}\frac{a(u,u)}{m(u,u)} .
\tag{13.1}
$$
例如用前 $k$ 个特征函数取上界；对任意 $E$，取非零的 $u$ 与前 $k-1$ 个特征函数 $L^2$ 正交，对能量正交归一的 $\phi_i/\sqrt{\Lambda_i}$ 用 Bessel 不等式，得 $a(u,u)\ge\sum_i\Lambda_i|m(u,\phi_i)|^2$；由 $L^2$ 完备性，右侧对该 $u$ 至少为 $\Lambda_k m(u,u)$。这个连续谱构造不要求弱特征函数在多边形角点二次连续可微。

设 $\mathcal T_h$ 为相容三角剖分，$h$ 为最大直径并趋于零；令 $V_h\subset H_0^1$ 为连续、逐面仿射且边界顶点值为零的空间。要求存在统一常数 $C_{\mathrm s}$，使每个面 $T$ 的三个重心函数满足 $h_T\|\nabla\lambda_i\|\le C_{\mathrm s}$，其中 $h_T$ 是该面直径。这等价于三个顶点的高都不至于远小于直径。并不要求各网格的空间相互嵌套。

**引理 13.1（网格空间的逼近）。** 对任意 $u\in H_0^1(\Omega)$，有 $\inf_{v\in V_h}\|u-v\|_{H^1}\to0$。

**证明。** 先对 $\psi\in C_c^\infty(\Omega)$ 作顶点插值 $I_h\psi$。它在边界顶点为零，在一条公共边两侧的仿射限制由相同两端值确定，因此属于 $V_h$。固定 $x\in T$，把 $\psi(p_i)=\psi(x)+\nabla\psi(x)\cdot(p_i-x)+r_i$ 写到各顶点，余项满足 $|r_i|\le C_\psi h_T^2$。重心函数能精确重现仿射函数，所以值误差是 $\sum_i r_i\lambda_i(x)$，梯度误差是 $\sum_i r_i\nabla\lambda_i$（计算梯度时，把线性近似中所选的 $x$ 固定）。前者均匀为 $O(h_T^2)$，后者由形状条件为 $O(h_T)$。在 $\Omega$ 上积分得插值在 $H^1$ 收敛。任意 $u$ 先用某个 $\psi$ 在 $H^1$ 任意逼近，再对该 $\psi$ 取细网格，三角不等式即得。证毕。

## 13.2 两种离散谱都收敛

**定理 13.2（固定序号的收敛）。** 以 $a$ 作刚度，分别用一致质量或顶点集中质量，所得离散特征值记为 $\lambda_{k,h}$、$\lambda^{\mathrm L}_{k,h}$。对每个固定 $k$，充分细时二者都有定义，并且
$$
\lambda_{k,h}\ge\Lambda_k,\qquad
\lim_{h\to0}\lambda_{k,h}
=\lim_{h\to0}\lambda^{\mathrm L}_{k,h}=\Lambda_k .
\tag{13.2}
$$

**证明。** 一致质量正是 $m$ 在 $V_h$ 上的限制，且 $V_h\subset H_0^1$，所以将 (13.1) 中允许的子空间缩小，得到 $\lambda_{k,h}\ge\Lambda_k$。按引理 13.1，为 $\phi_1,\ldots,\phi_k$ 各选 $v_{i,h}\in V_h$ 使 $v_{i,h}\to\phi_i$ 于 $H^1$。其质量 Gram 矩阵趋于单位阵，故充分细时这些向量线性无关；刚度 Gram 矩阵则趋于 $\operatorname{diag}(\Lambda_1,\ldots,\Lambda_k)$。在欧氏单位系数球面上，分母统一趋于一，分子统一趋于相应对角二次型；所以生成空间上最大 Rayleigh 商趋于 $\Lambda_k$。将它用于离散变分式给上极限，从而一致谱收敛。对集中谱，由 (12.5)
$$
\frac{\lambda_{k,h}}{1+h^2\lambda_{k,h}/4}
\le\lambda^{\mathrm L}_{k,h}\le\lambda_{k,h},
$$
两端趋同，结论随即得到。证毕。

若前 $k$ 个特征函数另有到 $\overline{\Omega}$ 的邻域的 $C^2$ 延拓，仍可用上面的 Taylor 证明得到 $O(h)$ 能量逼近；还可以把特征值误差改进到 $O(h^2)$。具体地，令 $P_h$ 为 $a$-正交投影，$w=\sum_{i=1}^k c_i\phi_i$ 且 $\sum_i c_i^2=1$，$e=w-P_hw$。投影最优性给 $\|e\|_a=O(h)$，并有 $a(P_hw,P_hw)\le a(w,w)\le\Lambda_k$。令 $\widetilde w=\sum_i(c_i/\Lambda_i)\phi_i$，则
$$
m(w,e)=a(\widetilde w,e)=a(\widetilde w-P_h\widetilde w,e)=O(h^2).
$$
所以 $m(P_hw,P_hw)=1-2m(w,e)+m(e,e)\ge1-O(h^2)$。这给 $P_h\operatorname{span}\{\phi_1,\ldots,\phi_k\}$ 上的 Rayleigh 上界，也保证投影在该空间单射。应用 (12.5) 可进一步得集中谱与一致谱之差至多 $h^2\lambda_{k,h}^2/4$。这里的额外正则性假设只用于速率，不是收敛条件。参见 [Boffi 的有限元特征值综述](https://www.cambridge.org/core/journals/acta-numerica/article/abs/finite-element-approximation-of-eigenvalue-problems/4BD87CC520C7E11CF402981AA58D77E2)。

## 13.3 特征函数怎样收敛

**命题 13.3（归一化模态的子列）。** 任取一列由上述任一种质量得到的第 $k$ 个离散特征函数 $u_h$，在所用质量下归一。存在子列在 $H^1$ 中强收敛到一个 $L^2$ 归一、对应 $\Lambda_k$ 的弱特征函数。

**证明。** 离散特征方程取测试函数 $u_h$，给 $a(u_h,u_h)$ 等于相应离散特征值，故由定理 13.2 它有界且趋于 $\Lambda_k$。由 Poincaré 不等式和 Rellich，存在子列弱收敛于 $H_0^1$、强收敛于 $L^2$。若用一致质量，$\|u_h\|_2=1$；若用集中质量，由 (12.3) 差距至多 $h^2 a(u_h,u_h)/4$，亦有 $\|u_h\|_2\to1$。故极限 $u$ 非零且 $\|u\|_2=1$。

对任意 $v\in H_0^1$，按引理 13.1 选 $v_h\in V_h$ 强逼近。集中质量时，用半正定双线性形式 $m^{\mathrm L}-m$ 的 Cauchy–Schwarz 与 (12.3)，得到
$$
|(m^{\mathrm L}-m)(u_h,v_h)|
\le(h^2/4)\sqrt{a(u_h,u_h)a(v_h,v_h)}\longrightarrow0 .
$$
故不论质量选法，离散方程极限都是 $a(u,v)=\Lambda_k m(u,v)$。取 $v=u$，有 $a(u,u)=\Lambda_k$。弱收敛加上能量范数收敛给 $a$ 范数强收敛，从而在 $H^1$ 强收敛。证毕。

若对应特征空间不止一维，该结论不承诺离散求解器自动挑同一个单位向量；即使特征值简单，不同网格也可返回相反符号。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 在 $T=\operatorname{conv}\{(0,0),(h,0),(0,h)\}$ 上对 $u(x,y)=x^2+y^2$ 作顶点仿射插值。精确计算 $\int_T|\nabla(I_hu-u)|^2$，并将误差换成单位面积的梯度均方量。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 将正方形 $[-1,1]^2$ 的四个角连接至 $(t,0)$，$0\le t<1$，保持齐次 Dirichlet。求唯一的集中谱值，比较 $t=0$ 和 $t=4/5$ 与连续最小特征值 $\pi^2/2$ 的关系（连续值可用方形的正弦基）。集中质量总给连续谱下界吗？

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 假设后一张网格是前一张的相容细分。证明一致质量谱在任何两张都定义第 $k$ 值的网格上非增。指出同一论证在哪里无法直接套到集中质量。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 假设 $\Lambda_k$ 是简单特征值，$\phi_k$ 已选定为一个 $L^2$ 归一模态。若把每个 $u_h$ 的符号选为 $m(u_h,\phi_k)\ge0$，证明无需取子列，$u_h$ 在 $H^1$ 收敛到 $\phi_k$。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 给定 $L>0$。证明充分细时，所有集中谱中不超过 $L$ 的特征值，其序号都落在同一个有限集合中。提示：先从 (12.5) 约去分母，再用连续谱作比较。

</div>
