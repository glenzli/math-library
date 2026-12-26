# 第二百三十二章　有限迹投影的中心裁切与有限矩阵模实现

前一章已通过基本构造中的有限迹交换投影判定相对混合酉元是否存在。若要进一步从这样的投影得到实际交织关系，则需要将它控制在某个有限矩阵角内。有限迹并不意味着投影在陪集矩阵中仅占用有限坐标，尤其当系数代数具有非平凡中心时，投影的局部维数可能随中心变量而无统一上界。本章利用 von Neumann 投影的中心比较定理，证明可以在某个非零中心部分把有限迹投影次等价到有限矩阵坐标投影。再借助基本构造的右模结构，将原子代数的左作用变成有限阶系数矩阵角中的正规表示，并构造平方可积的交织行，为下一章的有界部分等距交织做好准备。

## 232.1　陪集基本构造的中心

沿用第 231 章设定：$M=A\rtimes G$ 是概率保测群测度空间，$Q=P_K$ 是子群交叉积，$I=G/K$，基本构造
$$
\mathcal C=\langle M,e_Q\rangle=B(\ell^2(I))\bar\otimes Q
$$
带忠实正规半有限迹 $\operatorname{Tr}$。$P\subseteq M$ 为任意含幺 von Neumann 子代数。对非空有限 $F\subseteq I$，令 $P_F=\sum_{i\in F}E_{ii}\otimes1_Q$。

**命题 232.1（矩阵代数的中心）。** 有
$$
Z(\mathcal C)=1_{\ell^2(I)}\otimes Z(Q).
\tag{232.1}
$$
若 $z=1\otimes z_0$ 为中心投影，$|F|=m$，则
$$
\operatorname{Tr}(P_F z)=m\,\tau_Q(z_0).
\tag{232.2}
$$

**证明。** 任取 $T\in Z(\mathcal C)$，它与所有对角坐标投影 $E_{ii}\otimes1$ 交换，故矩阵非对角项全部为零。进一步与 $E_{ij}\otimes1$ 交换，比较 $(i,j)$ 项得到 $T_{ii}=T_{jj}$ 对所有 $i,j$ 成立。所以 $T=1\otimes b$，其中 $b\in Q$。与 $E_{ii}\otimes q$ 对任意 $q\in Q$ 交换又迫使 $b\in Z(Q)$。反向 $1\otimes b$ 对所有有限 $Q$ 矩阵显然中心交换，再由弱闭性推广至全 $\mathcal C$，得 (232.1)。对中心投影 $z$，$P_F z$ 恰有 $m$ 个对角块都是 $z_0$，故 (226.6)给 (232.2)。证毕。

若 $Q$ 为因子，则 $\mathcal C$ 也是因子；一般情形可在 $Z(Q)$ 上分割局部矩阵维数，这正是下节的作用。

## 232.2　有限迹投影的非零中心裁切

回顾第 54 章投影比较记号：$p\precsim q$ 意味着存在部分等距元 $w$ 使 $w^*w=p,w w^*\le q$；投影中心支撑 $z(p)$ 为压过 $p$ 的最小中心投影。投影比较的部分等距元必须属于同一个 von Neumann 代数。

**定理 232.2（有限迹投影的有限矩阵中心裁切）。** 若 $p\in\mathcal C$ 为非零投影、$\operatorname{Tr}(p)<\infty$，则存在非空有限 $F\subseteq I$ 和中心投影 $z\in Z(\mathcal C)$，使
$$
p z\ne0,\qquad pz\precsim P_F
\tag{232.3}
$$
在 $\mathcal C$ 中成立。若 $p\in P'\cap\mathcal C$，则 $p z$ 仍在该相对交换子中，且为非零有限迹投影。

**证明。** 若 $I$ 有限，直接取 $F=I,z=1$ 即可。现设 $I$ 无限；令 $F_m$ 为含 $m$ 个陪集的递增有限集。对任意 $m\ge1$，由定理 54.3 的中心比较，对投影 $p,P_{F_m}$ 可选中心投影 $z_m$ 使
$$
p z_m\precsim P_{F_m}z_m,\qquad
P_{F_m}(1-z_m)\precsim p(1-z_m).
$$
写 $z_m=1\otimes q_m$，其中 $q_m\in Z(Q)$。次等价由部分等距元实现，半有限迹在初末投影上相等，故由第二个比较和 (232.2) 得
$$
m\,\tau_Q(1-q_m)=\operatorname{Tr}(P_{F_m}(1-z_m))
\le \operatorname{Tr}(p(1-z_m))
\le\operatorname{Tr}(p).
\tag{232.4}
$$
反证假设每个 $p z_m=0$。则 $p\le1-z_m$，由中心支撑的最小性，$z(p)\le1-z_m$ 对所有 $m$。令 $z(p)=1\otimes z_0$，由 $p\ne0$ 得 $z_0\ne0$，且因 $\tau_Q$ 忠实有 $\tau_Q(z_0)>0$。但 (232.4) 迫使
$$
\tau_Q(z_0)\le\tau_Q(1-q_m)\le\operatorname{Tr}(p)/m
$$
对任意 $m$，令 $m\to\infty$ 即矛盾。故某个 $p z_m\ne0$。取 $z=z_m,F=F_m$，由第一比较得 (232.3)。若 $p$ 与 $P$ 交换，中心投影 $z$ 也与 $P$ 交换，所以 $p z$ 仍在相对交换子中，且迹不超过 $\operatorname{Tr}(p)$。证毕。

这里没有要求 $z_m$ 之间递增或彼此可比。迹估计 (232.4) 已足以保证至少一个非零中心裁切落在有限矩阵部分。

**推论 232.3（因子系数时无需中心裁切）。** 若 $Q$ 为有限因子且 $I$ 无限，对于任意非零有限迹投影 $p$，取整数 $m\ge\operatorname{Tr}(p)$，则 $p\precsim P_{F_m}$。

**证明。** 由命题 232.1，$\mathcal C$ 为因子。定理 54.3 给全局两个比较方向之一；若 $p\precsim P_{F_m}$ 已经成立，则结论显然。否则有 $P_{F_m}\precsim p$。由迹性，$\operatorname{Tr}(P_{F_m})=m\le\operatorname{Tr}(p)$，与所选条件结合必为等号。此比较部分等距元的末投影在 $p$ 内且与 $p$ 同有限迹，故二者之差是迹零正元，忠实性迫使末投影等于 $p$。于是 $P_{F_m}\sim p$，再得所求的次等价方向。证毕。

一般含非平凡中心的 $Q$ 不必满足这一全局数值比较，所以定理 232.2 的中心裁切不是可有可无的步骤。

## 232.3　将相对交换投影的左作用送到有限矩阵角

假设 $p\in P'\cap\mathcal C$ 为非零有限迹投影。由定理 232.2，存在 $p_0=pz\ne0$ 与非空有限 $F=\{i_1,\ldots,i_m\}$，使 $p_0\precsim P_F$。选择部分等距元 $V\in\mathcal C$ 满足
$$
V^*V=q\le P_F,\qquad VV^*=p_0;
\tag{232.5}
$$
它是上述次等价实现者的伴随。$q\ne0$，位于有限角 $P_F\mathcal C P_F\cong M_m(Q)$。

**命题 232.4（有限角中的正规表示）。** 映射
$$
\theta:P\longrightarrow qM_m(Q)q,\qquad
\theta(x)=V^*xV
\tag{232.6}
$$
为正规星同态，且 $\theta(1)=q$。在 $\mathcal C$ 中成立
$$
xV=V\theta(x)\qquad(x\in P).
\tag{232.7}
$$

**证明。** 映射 $V^*xV$ 由有界左右乘给出，线性、正规且保伴随。由 $V=Vq$ 可知其值确在 $qM_m(Q)q$ 内，且单位读数为 $q$。对于 $x,y\in P$，因 $p_0$ 与 $P$ 交换，
$$
\theta(x)\theta(y)=V^*x VV^*yV
=V^*xy p_0 V
=V^*xyV=\theta(xy).
$$
这里 $p_0V=V$，所以是星同态。再计算
$$
V\theta(x)=VV^*xV=p_0xV=xp_0V=xV,
$$
得 (232.7)。证毕。

该表示的单位是有限矩阵角的投影 $q$，不必是整个 $M_m(Q)$ 的单位，也未假设它在 $P$ 上忠实。这些允许的自由度足以处理一般子代数。

## 232.4　有限矩阵角给平方可积交织行

在 (226.2) 的陪集右模分解下，$\mathcal C$ 的全部算子皆与右 $Q$ 作用交换：基本构造矩阵项在 $L^2(Q)$ 上均为左乘 $Q$ 元素，而左、右乘法交换，推广至弱闭矩阵代数仍保持此性质。令 $\Omega$ 为规范迹向量。

**定理 232.5（平方可积交织行）。** 在 (232.5) 的设定下，定义
$$
\xi_j=V(u_{r_{i_j}}\Omega)\in L^2(M,\tau),\qquad
\xi=(\xi_1,\ldots,\xi_m).
\tag{232.8}
$$
则 $\xi$ 非零，并且在由 $M$ 左右乘法诱导的平方空间行运算中，
$$
x\xi=\xi\theta(x)\quad(x\in P),\qquad \xi q=\xi .
\tag{232.9}
$$

**证明。** 首先 $V=VP_F$，且 $P_F L^2(M)$ 正交直和于子空间 $u_{r_{i_j}}L^2(Q)$。右 $Q$ 作用与 $V$ 交换，所以对于 $b\in Q$，
$$
V(u_{r_{i_j}}b\Omega)=\xi_j b.
$$
若所有 $\xi_j=0$，$V$ 将湮灭这些子空间的稠密向量集，故湮灭 $P_F L^2(M)$；又因 $V=VP_F$，这会给 $V=0$，与其末投影 $p_0\ne0$ 矛盾。因此行非零。

取 $x\in P$ 并将 (232.7) 作用于 $u_{r_{i_k}}\Omega$。左边为 $x\xi_k$；右边先用 $\theta(x)\in M_m(Q)$，在有限陪集坐标中所得向量为 $\sum_j u_{r_{i_j}}\theta(x)_{jk}\Omega$，再施加 $V$，由右模性得到 $\sum_j \xi_j\theta(x)_{jk}$。故每一列都满足第一式。由 $V=Vq$，用同样计算得每一列 $\xi_k=\sum_j\xi_j q_{jk}$，即第二式。证毕。

由 $\xi_j$ 为平方可积向量，目前并不能保证它对应于 $M$ 中的有界元素，因此 (232.9) 不是最终的有界交织。下一章将使用迹平方空间的可测隶属算子实现，以及矩形算子的极分解，在适当有限矩阵角中提取一个非零有界部分等距交织。

## 习题

[查看本章题解](SOLUTIONS.md#第二百三十二章)

<div data-mb-exercise="ch232-ex01">

**练习 232.1（中心块的有限迹）。** 若 $z=1\otimes z_0$ 为中心投影，$\tau_Q(z_0)=1/4$，而 $|F|=12$，求 $\operatorname{Tr}(P_Fz)$。

</div>

<div data-mb-exercise="ch232-ex02">

**练习 232.2（中心比较的迹估计）。** 设 $\operatorname{Tr}(p)\le3$，而中心比较取 $m=20$。根据 (232.4) 给出 $\tau_Q(1-q_{20})$ 的上界。

</div>

<div data-mb-exercise="ch232-ex03">

**练习 232.3（全局次等价的因子条件）。** 若 $Q$ 为因子、$I$ 无限，且 $\operatorname{Tr}(p)=17/4$，取 $m=5$ 能否保证 $p\precsim P_{F_m}$？说明 $m=4$ 时为何不能。

</div>

<div data-mb-exercise="ch232-ex04">

**练习 232.4（有限角表示的单位与乘法）。** 在 (232.5) 中证明 $\theta(u)^*\theta(u)=q=\theta(u)\theta(u)^*$ 对每个 $u\in U(P)$ 成立。

</div>

<div data-mb-exercise="ch232-ex05">

**练习 232.5（交织行的角支撑）。** 若 $q=\operatorname{diag}(1_Q,0)$ 且 $m=2$，由 $\xi q=\xi$ 求 $\xi$ 的第二项，并说明非零的 $\xi$ 此时必须在第一项有非零向量。

</div>
