# 第一章　黏性流动怎样把形变变成位移速度

设一个物体在静止容器中缓慢变形。若保持该形状的变形速度，物体又同时刚性平移，容器中的流动便随两种速度一起改变。把各个速度方向分别解一次，能不能从这些流动拼出合外力为零的运动？要回答这个问题，先从边界上的力和流体内部的耗散建立一个恒等式。比较两个速度模式时，同一个恒等式还会说明为什么交换受力和试验速度的角色，算出的交叉功相等。

## 1.1　同一构型内的边界功

固定一个瞬时构型。流体占据有界连通的光滑区域 $\Omega\subset\mathbb R^3$，外壁为 $\Gamma_0$，物体表面为 $\Gamma$。取 $n$ 为指向流体区域外部的单位法向，因此 $n$ 在 $\Gamma$ 上指向物体。黏度 $\mu>0$ 为常数。忽略惯性和体力后的不可压方程为

$$
\nabla\cdot\sigma(u,p)=0,\qquad
\nabla\cdot u=0,\qquad
\sigma(u,p)=-pI+2\mu D(u),\qquad
D(u)=\frac{\nabla u+(\nabla u)^{\mathsf T}}{2}.
$$

这里把 $\sigma n$ 取为边界给流体的力密度。流体对物体的力采用反号。外壁固定，故 $u=0$ 于 $\Gamma_0$。物体表面的一个给定速度 $\phi$ 要满足 $\int_\Gamma\phi\cdot n\,dS=0$，这由不可压与散度定理得到。以下对选用的边界速度假设已有足够光滑的 Stokes 解。

**定理 1.1（Lorentz 互易恒等式）。** 设 $(u,p)$ 与 $(v,r)$ 是同一构型内的两个解。记矩阵内积为 $A:B=\sum_{i,j}A_{ij}B_{ij}$。则

$$
\int_\Gamma v\cdot\sigma(u,p)n\,dS
=2\mu\int_\Omega D(v):D(u)\,dx
=\int_\Gamma u\cdot\sigma(v,r)n\,dS.
$$

**证明。** 对向量场 $\sigma(u,p)^{\mathsf T}v$ 用散度定理。应力的散度为零，故散度积分只留下 $\int_\Omega\sigma(u,p):\nabla v\,dx$。其中压力项为 $-p\nabla\cdot v=0$，对称矩阵 $D(u)$ 与 $\nabla v$ 的反对称部分的内积为零。这样便得到中间项。外壁上的边界功为零，交换两个解即可得到第二个等式。$\square$

特别取 $v=u$。边界的总功率就是 $2\mu\int_\Omega|D(u)|^2\,dx$。在固定外壁上，这个量为零时，整个速度场都为零。确实，若 $D(u)=0$，则每个二阶偏导数都为零，因为

$$
2\partial_i\partial_j u_k=
\partial_i(\partial_j u_k+\partial_k u_j)
+\partial_j(\partial_i u_k+\partial_k u_i)
-\partial_k(\partial_i u_j+\partial_j u_i).
$$

于是连通性给出 $u(x)=Ax+b$，且 $A^{\mathsf T}=-A$。外壁包含三个不共线的点，$u=0$ 迫使 $A$ 消去两个线性无关的差向量。在三维，非零反对称矩阵的核是一条直线，故 $A=0$，进而 $b=0$。这也说明同一边界速度对应唯一的速度场，压力可以相差常数。

## 1.2　从互易恒等式到阻力矩阵

选取线性无关的 $m$ 个物体边界速度模式 $\phi_1,\ldots,\phi_m$，各自满足净法向通量为零。记第 $j$ 个模式对应的场为 $(u_j,p_j)$。给定系数向量 $w$，表面速度为 $\sum_jw_j\phi_j$，流场和应力也可线性叠加。定义阻力矩阵与广义阻力

$$
R_{ij}=\int_\Gamma\phi_i\cdot\sigma(u_j,p_j)n\,dS,\qquad
F=Rw.
$$

压力选取常数加项时，$R_{ij}$ 的变化正比于 $\int_\Gamma\phi_i\cdot n\,dS$，因此矩阵的数值与压力常数无关。由定理 1.1，

$$
R_{ij}=R_{ji},\qquad
w^{\mathsf T}Rw=2\mu\int_\Omega\left|\sum_jw_jD(u_j)\right|^2dx.
$$

若右端为零，叠加后的速度场为零，且边界模式线性无关，所以 $w=0$。于是 $R$ 对称正定。这里固定外壁起到了排除整体刚体运动的作用。比如若球形流体区域的整个边界都以同一速度平移，则流体的匀速平移在边界上就满足条件，且 $D(u)=0$。在这个改动的边界问题中，平移模式的阻力可以为零。

## 1.3　无外力条件选出刚体速度

把速度拆为刚体速度 $\xi$ 与预先给定的形状速度 $\dot q$。刚体模式由平移和转动构成。对于它们，广义力是相应的力与力矩。把阻力矩阵分块写成

$$
R=\begin{pmatrix}A&B\\B^{\mathsf T}&C\end{pmatrix}.
$$

若物体刚体方向无外力与力矩，平衡条件就是 $A\xi+B\dot q=0$。从 $R$ 正定可知 $A$ 正定。因而

$$
\xi=-A^{-1}B\dot q,\qquad
F_q=(C-B^{\mathsf T}A^{-1}B)\dot q.
$$

**命题 1.2（耗散的极小化）。** 设 $\dot q$ 固定。刚体方向上的无外力速度是总功率 $P(\xi,\dot q)$ 作为 $\xi$ 的函数的唯一极小点。最小功率对应的矩阵 $C-B^{\mathsf T}A^{-1}B$ 正定。

**证明。** 恒等式

$$
P(\xi,\dot q)
=(\xi+A^{-1}B\dot q)^{\mathsf T}A(\xi+A^{-1}B\dot q)
+\dot q^{\mathsf T}(C-B^{\mathsf T}A^{-1}B)\dot q
$$

给出极小点及其唯一性。若 $\dot q\ne 0$，取该极小点后的全速度仍非零。由 $R$ 正定，最小功率严格为正。$\square$

例如在一个刚体模式和一个形状模式的代数模型中，取 $A=3,B=1,C=2$。若 $\dot q=3$，则 $\xi=-1$，刚体广义力 $3\xi+\dot q=0$，形状广义力为 $\xi+2\dot q=5$，总功率为 $15$。把形状速度加倍会把位移速度加倍，把功率变为四倍。矩阵本身可以随构型变化，下一章将让这种瞬时计算沿整个形状路径运行。

## 习题

<div data-mb-exercise="stokes-rescaling-power">

**1.1　反向时耗散的变化。** 在固定构型中把边界速度乘以实常数 $\lambda$。求广义力和功率的变化。说明把速度反向时，为什么边界仍给流体正功。

</div>

<div data-mb-exercise="pressure-gauge-for-work">

**1.2　常压改动。** 设 $p_j$ 换成 $p_j+c$。写出应力改变量，直接算出 $R_{ij}$ 的改变量。解释证明在哪一步使用了模式的净法向通量为零。

</div>

<div data-mb-exercise="two-rigid-modes">

**1.3　两个刚体方向。** 取 $A=\operatorname{diag}(2,3)$、$B=(1,-1)^{\mathsf T}$、$C=2$，$\dot q=6$。求无外力速度、形状广义力和功率，并验证 $R$ 正定。

</div>

<div data-mb-exercise="cost-of-holding-fixed">

**1.4　固定参考点的功率。** 对一般的分块矩阵，比较强制 $\xi=0$ 的功率与无外力极小功率，求两者之差，并刻画相等条件。

</div>

<div data-mb-exercise="moving-wall-zero-dissipation">

**1.5　移走固定外壁条件。** 在单位球域上令 $u$ 的边界值整个等于常向量 $a\ne0$。给出一个 Stokes 解，验证边界速度满足通量相容条件，并计算此模式的黏性耗散。

</div>
