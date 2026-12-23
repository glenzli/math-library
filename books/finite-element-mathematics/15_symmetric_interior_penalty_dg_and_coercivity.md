# 第十五章　允许两个单元在接缝上不一致，怎样让离散能量仍有下界

连续有限元先把接缝两侧的高度绑成同一个数，再计算内部能量。若希望每个三角形能独立选择自己的线性函数，可以不绑自由度，改为在方程里对接缝交换的通量与高度差逐项记账。难处是这两项带符号：只罚网格里的梯度并不能阻止每个单元各抬高一截，罚得不够还会让能量失去正性。

## 15.1　同一条边只选一个朝向

取有界连通多边形 $\Omega$ 的共形三角剖分 $\mathcal T_h$，记全部内边与边界边的集合为 $\mathcal E_h$。对内边 $e$，任意标记相邻两个单元为 $K^+,K^-$，固定单位法向 $n_e$ 从 $K^+$ 指向 $K^-$。对分片光滑函数定义
$$
[v]=v^+-v^-,\qquad
\{\partial_n v\}=\tfrac12(\nabla v^++\nabla v^-)\cdot n_e.
$$
在边界边取外法向，令 $[v]=v$、$\{\partial_n v\}=\partial_n v$；这是对齐次 Dirichlet 数据的弱处理。交换内边标号会同时翻转跳量与平均法向导数，二者的乘积不变。记 $h_e=|e|$，取 $V_h$ 为各单元上独立的仿射函数，不强求跨边连续。

对常数 $\sigma>0$，对称内罚形式（SIPG）定义为
$$
\begin{aligned}
a_h(w,v)={}&\sum_K\int_K\nabla w\cdot\nabla v
-\sum_e\int_e\bigl(\{\partial_n w\}[v]+\{\partial_n v\}[w]\bigr)
+\sum_e\frac{\sigma}{h_e}\int_e[w][v].
\end{aligned}
\tag{15.1}
$$
前一个边项补上单元分部积分留下的真实通量，另一个边项使形式对称；最后一项惩罚高度跳量。三者任务不同，后面不会把它们一起当成「人为罚项」。

**命题 15.1（Poisson 方程的一致性）。** 设 $u\in H^2(\Omega)\cap H_0^1(\Omega)$ 且 $-\Delta u=f\in L^2(\Omega)$。对任意分片 $H^2$ 的 $v$，
$$
a_h(u,v)=\int_\Omega f v .
\tag{15.2}
$$

**证明。** 对每个单元分部积分：
$$
\int_K\nabla u\cdot\nabla v=\int_K f v+\int_{\partial K}(\partial_{n_K}u)v .
$$
对内边，$u$ 的梯度迹同一，两个外法向分别为 $n_e,-n_e$，故两边界项相加给 $\int_e\{\partial_n u\}[v]$。边界边也由定义给同式。所以它与 (15.1) 的第一个边项相消。另一方面，内边 $[u]=0$，边界上 $u=0$，故第二个边项及罚项均为零，得到 (15.2)。这一步说明了接缝通量的符号为何不能任选。

## 15.2　用一个可从形状读出的罚系数压住交叉项

记两个非负量
$$
G(v)=\sum_K\|\nabla v\|_{L^2(K)}^2,\qquad
J(v)=\sum_e h_e^{-1}\|[v]\|_{L^2(e)}^2 .
$$
对 $v\in V_h$，$\|v\|_{\rm DG}^2=G(v)+J(v)$ 是范数：若为零，$v$ 在每个单元为常数，内边条件使这些常数在连通分区中相同，边界项再使它们为零。

**定理 15.2（显式充分罚参数）。** 令
$$
C_{\rm tr}=\max_{K\in\mathcal T_h}\frac{\sum_{e\subset\partial K}|e|^2}{|K|}.
$$
则对每个 $v_h\in V_h$，有
$$
a_h(v_h,v_h)\ge \tfrac12 G(v_h)+(\sigma-2C_{\rm tr})J(v_h).
\tag{15.3}
$$
若 $\sigma>2C_{\rm tr}$，形式在 $V_h$ 上正定，离散问题 $a_h(u_h,v_h)=\int_\Omega f v_h$ 有唯一解。在形状规则的网格族上，$C_{\rm tr}$ 有一致上界，与网格最大直径无关。

**证明。** 单元上 $\nabla v_h$ 是常向量。对内边，由平方凸性与单位法向长为一，
$$
h_e\|\{\partial_n v_h\}\|_{L^2(e)}^2
\le\frac{|e|^2}{2}\bigl(|\nabla v_h^+|^2+|\nabla v_h^-|^2\bigr).
$$
边界边用对应单边项 $\le |e|^2|\nabla v_h|^2$。总和归回单元可至多按每条边系数一记账，于是
$$
\sum_e h_e\|\{\partial_n v_h\}\|_{L^2(e)}^2\le C_{\rm tr}G(v_h).
$$
对两个相同的边项，带权 Cauchy–Schwarz 和 $2xy\le x^2/2+2y^2$ 给
$$
2\left|\sum_e\int_e\{\partial_n v_h\}[v_h]\right|
\le2\sqrt{G(v_h)}\sqrt{C_{\rm tr}J(v_h)}
\le\tfrac12G(v_h)+2C_{\rm tr}J(v_h).
$$
代回得 (15.3)，故有限维刚度矩阵对称正定，解唯一。网格形状规则使 $|K|$ 与 $\operatorname{diam}(K)^2$ 可比，而每条边长不超过该直径，所以该几何常数有界。此处的阈值是可计算的充分条件，不是最小罚系数；也不能仅因某一张网格在小罚系数下可解，就把正定性推广到另一族网格。

## 15.3　用单元指示函数读出数值守恒

令内边的定向数值外流为
$$
\widehat j_e=-\{\partial_n u_h\}+\frac{\sigma}{h_e}[u_h] .
$$
对一个固定单元 $K$，取测试函数 $v_h=\mathbf1_K$（在该单元为一，其他单元为零）。它属于 $V_h$，梯度处处在单元内为零。$\partial K$ 上的跳量是 $+1$ 或 $-1$，分别对应 $n_e$ 是朝出或朝入该单元；边界边为 $+1$。因此 (15.1) 精确给出
$$
\sum_{e\subset\partial K}\int_e \widehat j_{K,e}=\int_K f,
$$
其中 $\widehat j_{K,e}$ 是按 $K$ 外法向读出的 $\widehat j_e$。两相邻单元在公共边上读数正负相反，故把各单元守恒式相加时内边抵消。这和[第十二章的混合通量](12_raviart_thomas_fluxes_and_cell_conservation.md)共享「一条边一份对向外流」的账本，但定义不同：此处通量由解的梯度平均和跳量罚项重建，不是预先设为独立自由度。[下一章](16_dg_energy_duality_and_adjoint_consistency.md)会把同一个对称边项用到误差与对偶问题。

## 习题

<div data-mb-exercise="ch15-ex01">

**习题 15.1。** 把一条内边的 $K^+,K^-$ 互换，同时反转 $n_e$。逐项说明 $a_h(w,v)$ 和原单元的向外数值通量为何不变。

</div>

<div data-mb-exercise="ch15-ex02">

**习题 15.2。** 单位正方形沿一条对角线切成两个三角形。求 (15.3) 所用的 $C_{\rm tr}$，给出保证正定的一个整数罚参数。说明这是否是在这张网格上必要的阈值。

</div>

<div data-mb-exercise="ch15-ex03">

**习题 15.3。** 若直接设 $\sigma=0$，用一份分片常数说明 (15.1) 不可能在 $\|\cdot\|_{\rm DG}$ 下有正强制常数。指出为什么「有边通量项」并不自动等同于「有跳量的正能量」。

</div>

<div data-mb-exercise="ch15-ex04">

**习题 15.4。** 对一内边，以 $K^+$ 为出发单元写出 $\widehat j_{K^+,e}$，再换用 $K^-$ 的外法向写出另一侧外流，验证把两个局部守恒式相加后内边严格抵消。

</div>

<div data-mb-exercise="ch15-ex05">

**习题 15.5。** 作一维的单单元检验：取区间 $[0,h]$、两个端点边的权重均为 $\sigma/h$，端点积分读成取值，$v$ 为仿射函数。直接写出 $a_h(v,v)$ 关于两个端点值的式子，求在这里正定的准确门槛。

</div>

[本章习题解答](SOLUTIONS.md#第十五章)
