# 第八十九章　Ricci 张量演化及三维零特征值反应

标量曲率仅为 Ricci 算子的迹，不能控制各个特征方向的曲率符号。本章推导协变 Ricci 张量及其混合算子的演化方程，分析反应项与完整 Riemann 曲率张量的关系，并在三维中建立用于张量最大值原理的零特征值条件。

## 89.1 协变 Ricci 张量的导数交换与演化

设 $g(t)$ 为第八十六章的给定光滑 Ricci 流，记 $P=\operatorname{Ric}$，$R=\operatorname{tr}_gP$，$B=g^{-1}P$。为了避免曲率四指标的排列歧义，约定对称二阶张量 $P$ 与完整 Riemann 曲率的缩并为
$$
 \mathcal C_g(P)(X,Y)
       =\sum_{k,\ell}P(e_k,e_\ell)
                      \langle R^M(X,e_k)e_\ell,Y\rangle,
 \tag{89.1}
$$
其中 $R^M$ 使用第十章的曲率号，$\{e_k\}$ 是当前时刻的任意正交标架，$R$ 不加上标时仅指标量曲率。上式与标架选择无关；总和可在一点上对角化 $P$ 后核对。对角化后 $\mathcal C_g(P)=\sum_k\lambda_k\langle R^M(\cdot,e_k)e_k,\cdot\rangle$ 是对称张量，由 Jacobi 曲率算子的自伴性可知。

对于任意对称张量 $T$，有 $\mathcal C_g(g)=\operatorname{Ric}$、$\operatorname{tr}_g\mathcal C_g(T)=\langle T,\operatorname{Ric}\rangle$（见练习89.1）。前者由正交基缩并曲率，后者由曲率的两个反对称性调整指标后缩并。这些恒等式固定了本章的符号约定。

由第四十六章的联络变分，对 $h=-2P$ 有
$$
 C^k{}_{ij}
   =-g^{k\ell}(\nabla_iP_{j\ell}+\nabla_jP_{i\ell}-\nabla_\ell P_{ij}).
$$
这里 $C$ 是联络的时间导数，与 (89.1) 中的 $\mathcal C_g$ 不同。由缩并变分式得 $C^k{}_{ik}=-\nabla_i R$，再利用 Ricci 张量的变分公式，有
$$
 \partial_tP_{ij}=\Delta P_{ij}
      -\nabla_k\nabla_i P_j{}^k-\nabla_k\nabla_jP_i{}^k
      +\nabla_j\nabla_i R .
 \tag{89.2}
$$
使用 Bianchi 恒等式 $\nabla_kP_j{}^k=\nabla_jR/2$ 可以让 Hessian 项消失，但必须先通过曲率交换调换 $\nabla_k,\nabla_i$ 的次序。在任一点的法正交标架中，定义
$$
 J_{ij}=\sum_k(\nabla_k\nabla_i-\nabla_i\nabla_k)P_{kj}.
$$
这里二阶导数仍是张量的协变导数，所以曲率对两个协变输入分别出现负号：
$$
 J_{ij}=-\sum_kP(R^M(e_k,e_i)e_k,e_j)
                    -\sum_kP(e_k,R^M(e_k,e_i)e_j).
$$
第一个总和中 $\sum_kR^M(e_k,e_i)e_k=-B e_i$，由 Ricci 的缩并定义和输出两指标反对称性得到，故第一项等于 $(P^2)_{ij}=P(e_i,B e_j)$。对第二项，利用曲率前两个输入及内积输出两指标的反对称性，

例如 $\langle\sum_k R^M(e_k,e_i)e_k,e_j\rangle=-\sum_k\langle R^M(e_k,e_i)e_j,e_k\rangle=-P_{ij}$，故第一项确为 $P(Be_i,e_j)=P(e_i,Be_j)$，其中 $B$ 自伴。
$$
 \begin{aligned}
 -\sum_{k,\ell}P(e_k,e_\ell)\langle R^M(e_k,e_i)e_j,e_\ell\rangle
      &=-\sum_{k,\ell}P(e_k,e_\ell)
                           \langle R^M(e_i,e_k)e_\ell,e_j\rangle\\
      &=-\mathcal C_g(P)_{ij}.
 \end{aligned}
$$
即 $J_{ij}=(P^2)_{ij}-\mathcal C_g(P)_{ij}$，为对称张量。放回 (89.2)，两个交换后的散度导数各给 Hessian 的一半，正好抵消原来的 Hessian 项。因此
$$
 \boxed{\partial_tP=\Delta P+2\mathcal C_g(P)-2P^2.}
 \tag{89.3}
$$
式 (89.3) 是协变二阶 Ricci 张量的演化方程。

## 89.2 Ricci 混合算子及平方迹演化

从度量演化 $\partial_tg=-2P$ 知有 $\partial_tg^{-1}=2g^{-1}Pg^{-1}$。所以在固定参数域上给 $B=g^{-1}P$ 求时间导数时，逆度量项恰好抵消 (89.3) 的最后一项，且固定时刻的 $\nabla g^{-1}=0$。故

在固定坐标下 $\partial_tB=2g^{-1}Pg^{-1}P+g^{-1}\partial_tP$，第一项与 $g^{-1}(-2P^2)$ 相消。空间 Laplace 与抬指标交换使用的是当时 $\nabla g^{-1}=0$，并非逆度量不随时间变化。
$$
 \boxed{(\partial_t-\Delta)B=2g^{-1}\mathcal C_g(P).}
 \tag{89.4}
$$
混合算子形式与第八十二章的形算子方程相似，便于计算迹及平方迹；但这里的反应项依赖完整的内在曲率张量，一般并不由 Ricci 张量单独决定。

对 (89.4) 取迹，利用 $\operatorname{tr}_g\mathcal C_g(P)=\langle \operatorname{Ric},P\rangle=|P|^2$，立即得 $(\partial_t-\Delta)R=2|P|^2$，独立核对了 (86.2)。若是在 Einstein 缩放模型上，$P$ 作为协变张量保持不变、空间上平行，且在固定时刻 $P=\lambda_t g$，其中 $\lambda_t$ 是空间常数。此时 $\mathcal C_g(P)=\lambda_t\operatorname{Ric}=\lambda_t^2g=P^2$，(89.3) 正好给 $\partial_tP=0$，检查了两个代数项的系数与符号。

记 $S=|P|^2=\operatorname{tr}(B^2)$。如 (82.6)，取混合算子的平方迹并使用联络乘积规则，
$$
 \boxed{(\partial_t-\Delta)S
    =4\langle P,\mathcal C_g(P)\rangle-2|\nabla P|^2.}
 \tag{89.5}
$$
若在一点取 Ricci 的正交主标架 $P_{ij}=\lambda_i\delta_{ij}$，令 $K_{ik}=\langle R^M(e_i,e_k)e_k,e_i\rangle$（并设 $K_{ii}=0$），则
$$
 \mathcal C_g(P)_{ii}=\sum_kK_{ik}\lambda_k,\qquad
 \langle P,\mathcal C_g(P)\rangle
           =\sum_{i,k}K_{ik}\lambda_i\lambda_k .
 \tag{89.6}
$$
即使所有 $\lambda_i$ 为正，截面曲率 $K_{ik}$ 也未必非负。因此 (89.5) 中第一项的符号须结合完整曲率数据分析。

## 89.3 三维 Ricci 特征值与截面曲率

在三维正交标架中，Ricci 的对角线是两个截面曲率的和：
$$
 \lambda_1=K_{12}+K_{13},\quad
 \lambda_2=K_{12}+K_{23},\quad
 \lambda_3=K_{13}+K_{23}.
$$
由此解得
$$
 K_{ij}=\frac{\lambda_i+\lambda_j-\lambda_k}{2},
 \qquad \{i,j,k\}=\{1,2,3\}.
 \tag{89.7}
$$
而在 Ricci 主标架中，三个不同坐标二平面之间的曲率算子混合项也为零：对三个互异指标 $i,j,k$，$\operatorname{Ric}_{ij}=\langle R^M(e_k,e_i)e_j,e_k\rangle$，因为 Ricci 缩并其余两项为零。Riemann 曲率的对称性使所有不同二平面间的三个混合项均形如这一分量或其相反数；因此它们随 $\operatorname{Ric}_{ij}=0$ 消失。这解释了在三维，Ricci 算子可以确定完整的曲率算子，而不只恢复曲率迹。

若取二向量正交基 $e_1\wedge e_2,e_1\wedge e_3,e_2\wedge e_3$，规定曲率算子满足 $\langle\mathcal R(e_i\wedge e_j),e_k\wedge e_\ell\rangle=\langle R^M(e_i,e_j)e_\ell,e_k\rangle$，则其对角元素为相应的 $K_{ij}$。Ricci 主标架中三个非对角元素均零。因此 (89.7) 恢复全部曲率分量，而不仅是三个坐标平面的曲率。

现在考虑 Ricci 非负但恰有零特征值的一个点。设 $\lambda_1=0$，$\lambda_2,\lambda_3\ge0$。在这一方向，(89.4) 的纯代数反应（把扩散项与反应项分开）由 (89.6)、(89.7) 给
$$
 \begin{aligned}
 2\mathcal C_g(P)_{11}
   &=2(K_{12}\lambda_2+K_{13}\lambda_3)\\
   &=(\lambda_2-\lambda_3)\lambda_2
          +(\lambda_3-\lambda_2)\lambda_3\\
   &=(\lambda_2-\lambda_3)^2\ge0 .
 \end{aligned}
 \tag{89.8}
$$
在三维非负 Ricci 算子锥的边界，纯反应项在零方向上的值非负。但实际演化还包含张量扩散，且特征向量随空间与时间变化。由点态代数条件推出整体保号，尚须适当的张量最大值原理。

## 习题

<div data-mb-exercise="ch89-ex01">

**练习 89.1。** 对任意对称协变二阶张量 $T$，用 (89.1) 证明 $\mathcal C_g(g)=\operatorname{Ric}$ 及 $\operatorname{tr}_g\mathcal C_g(T)=\langle T,\operatorname{Ric}\rangle$。若环境为常截面曲率 $\kappa$，求 $\mathcal C_g(T)$ 的完整表达式。

</div>

<div data-mb-exercise="ch89-ex02">

**练习 89.2。** 对二维 Ricci 流，使用 $P=Kg$ 验证 (89.3) 与 (89.5) 均归结为相应标量曲率演化，特别核对 (89.5) 中梯度平方的系数。

</div>

<div data-mb-exercise="ch89-ex03">

**练习 89.3。** 若给定紧闭 Ricci 流的初始 Ricci 张量为零，利用 (89.5) 与初始条件，证明在已有的光滑时间区间内 Ricci 平坦性保持。提示：不需要知道整个曲率张量为零，只需在紧时间段上控制它的范数。

</div>

<div data-mb-exercise="ch89-ex04">

**练习 89.4。** 对三维 Ricci 主标架中的特征值 $(1,2,4)$，求三个坐标截面曲率并计算三个方向的纯代数反应项 $2\mathcal C_g(P)_{ii}$。说明正 Ricci 张量为何不能仅凭代数推出正截面曲率。

</div>

<div data-mb-exercise="ch89-ex05">

**练习 89.5。** 对三维 Ricci 主特征值 $(0,b,c)$、$b,c\ge0$，求零方向的反应项及其取等条件。与圆柱 $S^2(r)\times\mathbb R$ 的积度量比较，解释为何这一方向取等并非 Ricci 张量整体为零。

</div>

[查看本章题解](SOLUTIONS.md#第八十九章)
