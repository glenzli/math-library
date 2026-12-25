# 第二百九十四章 离散 Stokes inf-sup、压力 Schur 补与精确块预条件谱

前面混合 Poisson 方法展示了通量与势的配对如何形成鞍点系统。在不可压缩流动中，另一类典型鞍点问题源于速度与压力的约束关系：压力作为维持散度约束的乘子，并不具有一般独立的正定方程。本章从有限元变分离散的抽象矩阵出发，证明离散 inf-sup 如何体现为压力 Schur 补的谱界，并精确计算一种理想块预条件后的三点谱。

## 294.1 速度–压力块系统与常数压力核

考虑有界区域上的定常 Stokes 方程，粘性系数 $\nu>0$，齐次速度边界：

$$
-\nu\Delta\boldsymbol u+\nabla p=\boldsymbol f,\qquad
\nabla\cdot\boldsymbol u=0 .
$$

速度空间取 $H_0^1(\Omega)^d$，压力空间取 $L_0^2(\Omega)=\{p\in L^2:\int_\Omega p=0\}$，其中区域连通。为什么压力要去掉常数？因为速度方程仅涉及压力梯度，加常数不改变原微分方程；同时对零边界速度测试函数 $\boldsymbol v$，$\int_\Omega\nabla\cdot\boldsymbol v=0$，故常数压力不参与弱式耦合。

设离散速度和压力空间分别为 $V_h,Q_h$，系数向量为 $u,p$。定义 $A$ 为速度的粘性能量矩阵、$B$ 的条目为 $B_{j i}=-(\psi_j,\nabla\cdot\boldsymbol\phi_i)$，$M_p$ 为压力的 $L^2$ 质量矩阵。取线性无关基和零速度边界，$A,M_p$ 严格正定，矩阵方程为

$$
\begin{pmatrix}A&B^\mathsf T\\ B&0\end{pmatrix}
\begin{pmatrix}u\\p\end{pmatrix}
=\begin{pmatrix}f\\g\end{pmatrix}.
$$

不可压缩齐次散度约束对应 $g=0$；非零 $g$ 可以表示已固定符号规范下的给定散度载荷。由于定义 $B$ 时已包含负号，两块交叉项是准确转置。整个矩阵是对称的鞍点矩阵，并非严格正定。

## 294.2 离散 inf-sup 意味着怎样的全秩与稳定性

令 $\|v\|_A=\sqrt{v^\mathsf T Av}$、$\|q\|_{M_p}=\sqrt{q^\mathsf T M_pq}$。假设离散配对满足

$$
\sup_{v\ne0}\frac{|q^\mathsf T Bv|}{\|v\|_A}
\ge\beta\|q\|_{M_p}\qquad\text{对所有 }q,
$$

某个 $\beta>0$，并且连续性常数 $C_b$ 满足 $|q^\mathsf T Bv|\le C_b\|q\|_{M_p}\|v\|_A$，对任意 $v,q$ 均成立。如果有非零 $q$ 满足 $B^\mathsf Tq=0$，左侧上确界为零，与 $\beta>0$ 矛盾。因此 $B$ 满行秩。反过来在固定有限维系统中，满行秩蕴含某个正的 $\beta$；但这一常数可以随网格或空间选择趋近零，不能仅凭满行秩就认定配对稳定。

例如 $A=M_p=I_2$、$B=\operatorname{diag}(1,\epsilon)$，$\epsilon>0$，对每个 $\epsilon$ 矩阵满行秩，但上述最优 $\beta=\min(1,\epsilon)$；若 $\epsilon\to0$ 就会丧失统一稳定性。因此实际有限元配对的数学要求是对合法的网格族有统一的离散 inf-sup 界，而不是只做一次秩检测。

## 294.3 压力 Schur 补等于速度对偶响应的范数平方

消去速度 $u=A^{-1}(f-B^\mathsf Tp)$ 后得到

$$
Sp=BA^{-1}f-g,\qquad S=BA^{-1}B^\mathsf T .
$$

因为 $A$ 严格正定、$B$ 满行秩，$S$ 严格正定。更精确地，由 Cauchy–Schwarz 不等式，

$$
\sup_{v\ne0}\frac{|q^\mathsf T Bv|}{\|v\|_A}
=\sqrt{q^\mathsf T S q}.
$$

证明时将分子写为 $|(A^{-1/2}B^\mathsf Tq)^\mathsf T(A^{1/2}v)|$，上界立即得出；非零方向取 $v=A^{-1}B^\mathsf Tq$ 达到等号。所以离散 inf-sup 和连续性条件等价于精确的压力谱夹逼

$$
\beta^2 M_p\preceq S\preceq C_b^2 M_p .
$$

这解释了压力质量矩阵为何常成为实用 Schur 补预条件器：只要配对的两个常数可跨网格、参数控制，压力Schur矩阵与压力质量内积等价。若 $A=\nu A_0$，其中 $A_0$ 不依赖 $\nu$，则 $S=\nu^{-1}BA_0^{-1}B^\mathsf T$。使用未含粘性的压力质量矩阵时应根据这一相对尺度调整；不能忽略参数变化后直接声称谱界的上下常数均粘性无关。

## 294.4 理想块对角预条件器的三点谱

考察鞍点矩阵 $K=\begin{pmatrix}A&B^\mathsf T\\B&0\end{pmatrix}$，固定对称正定块预条件器 $\mathcal P=\operatorname{diag}(A,S)$。对称预条件化得到

$$
\mathcal P^{-1/2}K\mathcal P^{-1/2}
=\begin{pmatrix}I&C^\mathsf T\\C&0\end{pmatrix},
\qquad C=S^{-1/2}BA^{-1/2}.
$$

由 $CC^\mathsf T=I$，$C$ 的行在欧氏内积下正交。速度空间可以分解为 $\ker C$ 与 $\operatorname{range}(C^\mathsf T)$ 的正交直和。若 $v\in\ker C$，$(v,0)$ 是特征值1的特征向量。若 $e$ 为压力空间任意单位向量，在基 $(C^\mathsf Te,0)$、$(0,e)$ 张成的二维不变子空间中，该预条件矩阵的表示为

$$
\begin{pmatrix}1&1\\1&0\end{pmatrix}.
$$

其特征值满足 $\lambda^2-\lambda-1=0$，即 $(1+\sqrt5)/2$ 和 $(1-\sqrt5)/2$。于是整个谱只可能含有这两个值以及速度零散度方向所贡献的1（若零散度子空间为空，1可不存在）。

在精确算术且该预条件器准确施加时，预条件 MINRES 至多三次迭代就能消除所有非零特征方向上的残量，因为可选一个次数至多3、常数项为1且在全部特征值上为零的残量多项式。这是一个理想基准。实际使用近似速度块、近似压力块及不精确求解时，该三点谱的结论不再自动成立；质量矩阵谱夹逼可以继续作为分析工具。

## 294.5 一个速度压力耦合的精确实例

设 $A=\operatorname{diag}(2,8)$、$B=(1,1)$、$f=(2,8)^\mathsf T$、$g=0$。则

$$
S=1/2+1/8=5/8,\qquad BA^{-1}f=1+1=2 .
$$

压力解为 $p=2/(5/8)=16/5$。恢复速度给 $u=(-3/5,3/5)^\mathsf T$，确有 $Bu=0$。如果没有压力耦合而直接求速度 $A^{-1}f=(1,1)^\mathsf T$，将违反散度约束；压力的作用是通过 $B^\mathsf Tp$ 修正能量方程，使速度落入符合约束的子空间。

在更复杂的 Stokes 离散中，对于非齐次速度边界、内部不可压缩约束、不同粘性尺度或压力稳定化项，鞍点矩阵和 Schur 补可进一步变化。这里的三点谱证明依赖速度块精确正定、压力常数核已去除、未加额外压力块以及精确 Schur 补等假设。辨别这些前提对于设计后续可计算的预条件器尤为重要。

## 习题

<div data-mb-exercise="ch294-ex01">

设 $A=I_2$、$M_p=1$、$B=(3,4)$。求 Schur 补 $S$、离散 inf-sup 最优常数和连续性最优常数，直接核对上确界公式。

</div>

<div data-mb-exercise="ch294-ex02">

若给定稳定配对具有 $\beta\ge1/4$、$C_b\le2$，计算 $M_p^{-1/2}SM_p^{-1/2}$ 的谱区间与条件数上界。

</div>

<div data-mb-exercise="ch294-ex03">

沿用第294.5节的两个速度未知量和一个压力未知量，但令 $g=1$。求压力和速度，再核对 $Bu=g$。

</div>

<div data-mb-exercise="ch294-ex04">

若速度维数为7、压力维数为3且 $B$ 满行秩，求第294.4节的理想预条件矩阵各特征值的重数，并说明为何不应以普通 CG 直接求解这个预条件后的鞍点系统。

</div>

<div data-mb-exercise="ch294-ex05">

设 $A=\nu A_0$，$S_0=BA_0^{-1}B^\mathsf T$，且已知 $m M_p\preceq S_0\preceq M M_p$（$0<m\le M$）。求 $S$ 的对应夹逼，并写出能消除整体粘性尺度的压力质量矩阵预条件器。

</div>

[本章习题解答](SOLUTIONS.md#第二百九十四章)
