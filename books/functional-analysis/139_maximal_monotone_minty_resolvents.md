# 第一百三十九章 极大单调关系、Minty 满射定理与坚定非扩张预解

前两章的非扩张映射建立了不动点迭代的收敛理论。若需研究多值关系的包含式 $0\in Ax$，可由隐式方程 $x+\lambda a=y$、$a\in Ax$ 定义单值预解映射。极大单调性是该隐式方程在整个 Hilbert 空间中可解的充要条件。本章通过非扩张映射的单点延拓证明 Minty 满射定理。

## 139.1 单调关系与极大性

设 $H$ 为实 Hilbert 空间。多值关系 $A:H\rightrightarrows H$ 由其图
$$
\operatorname{gra} A=\{(x,a)\in H\times H:a\in Ax\}
$$
确定，其定义域由 $Ax\ne\varnothing$ 的点组成。称 $A$ 单调，若任意两个图点满足 $\langle x-y,a-b\rangle\ge0$。若其图非空且不能在保持单调的条件下严格扩张，则称该关系为极大单调。

此处的极大性指单调图依包含关系的极大性。由定义，单调 $A$ 极大的充要条件是：对于任意 $(x,a)\in H\times H$，如果
$$
\langle x-y,a-b\rangle\ge0\qquad ((y,b)\in\operatorname{gra} A),
$$
则 $(x,a)$ 已属于图。必要性由将该点加入原图得到；充分性则由任意严格的单调扩张必包含此类新点得到。

例如正半定有界自伴算子 $A=B$ 单调；闭凸集 $C\ne\varnothing$ 的法锥关系
$$
N_C(x)=\{a\in H:\langle a,y-x\rangle\le0\text{ 对所有 }y\in C\},\quad x\in C,
$$
在 $x\notin C$ 处为空集。将两个图点的法锥不等式相加，可知其单调。下文将证明两类关系均为极大单调。

## 139.2 Cayley 坐标与单点延拓

固定 $\lambda>0$，对任一图点定义
$$
u=x+\lambda a,\qquad v=x-\lambda a .
$$
若两个图点的对应坐标为 $u_i,v_i$，有
$$
\|u_1-u_2\|^2-\|v_1-v_2\|^2=4\lambda\langle x_1-x_2,a_1-a_2\rangle .
$$
因此单调图对应于定义在某集合 $D\subset H$ 上的单值非扩张映射 $u\mapsto v=F(u)$：若 $u_1=u_2$，必有 $v_1=v_2$。反之，任何此类映射的图经逆变换
$$
x=(u+v)/2,\qquad a=(u-v)/(2\lambda)
$$
得到单调图。

以下证明任一非扩张映射 $F:D\to H$（$D\ne\varnothing$）可非扩张地延拓至新增点 $u_0$，即证明存在 $v_0$ 使
$$
\|v_0-F(u)\|\le\|u_0-u\|\quad(u\in D).
$$
对有限个 $u_i\in D$，记 $v_i=F(u_i)$、$r_i=\|u_0-u_i\|$。考虑
$$
\Phi(v)=\max_i(\|v-v_i\|^2-r_i^2).
$$
投影到有限维线性空间 $\operatorname{span}\{v_i\}$ 不增大任何一项距离，故只需在其中求取极小点 $v_*$；强制性及连续性保证最小点存在。称在极小点处达到最大值的指标 $i$ 为活动指标。下证 $v_*$ 属于活动点的凸包。否则，取其在此有限凸包上的最近点 $w$，对所有活动指标 $i$，
$$
\langle v_*-v_i,v_*-w\rangle\ge\|v_*-w\|^2>0.
$$
向 $w$ 移动少许会严格降低每个活动二次函数；非活动项原先有严格间隙且有限个，故也不会超过原最大值。这与最小性矛盾。

故可写 $v_*=\sum_i\alpha_i v_i$，$\alpha_i\ge0$、$\sum_i\alpha_i=1$，且非活动指标的权重为零。令 $\bar u=\sum_i\alpha_i u_i$。利用加权平方距离恒等式及非扩张性，
$$
\begin{aligned}
\Phi(v_*)&=\sum_i\alpha_i(\|v_*-v_i\|^2-\|u_0-u_i\|^2)\\
&=\tfrac12\sum_{i,j}\alpha_i\alpha_j\|v_i-v_j\|^2
-\tfrac12\sum_{i,j}\alpha_i\alpha_j\|u_i-u_j\|^2-\|u_0-\bar u\|^2
\le0 .
\end{aligned}
$$
因此任意有限个闭球 $\overline B(F(u_i),\|u_0-u_i\|)$ 的交集非空。固定其中一个球。该球弱紧（Hilbert 空间自反），其余闭球弱闭，由有限交性质知整个闭球族的交集非空。取交集中的 $v_0$，即得到所需单点延拓。这里只需单点延拓，无须调用全空间 Lipschitz 延拓定理。

## 139.3 Minty 满射定理

对非空单调关系 $A$ 及任意 $\lambda>0$，有
$$
\boxed{A\text{ 极大单调}\quad\Longleftrightarrow\quad
\operatorname{ran}(I+\lambda A)=H.}
$$
若关系极大单调，则 Cayley 坐标定义域 $D=\operatorname{ran}(I+\lambda A)$。反设存在 $u_0\notin D$，由上一节可作单点非扩张延拓，经逆变换便可严格扩张原单调图，矛盾。因此 $D=H$。

反向，若 $I+\lambda A$ 满射，而 $(x,a)$ 与原图满足单调相容条件，取 $y+\lambda b=x+\lambda a$，其中 $b\in Ay$。于是 $a-b=-(x-y)/\lambda$，故由单调相容性得
$$
0\le\langle x-y,a-b\rangle=-\|x-y\|^2/\lambda .
$$
所以 $x=y,a=b$，$(x,a)$ 属于原图，$A$ 极大。特别地，只需对某个正 $\lambda$ 具有满射性，即可由极大性推出所有正 $\lambda$ 的满射性。

若 $A=B$ 为正半定有界自伴算子，则 $T=I+\lambda B$ 满足 $\langle Tx,x\rangle\ge\|x\|^2$，所以 $\|Tx\|\ge\|x\|$，故其值域闭，由自伴性知 $\operatorname{ran}(T)^\perp=\ker T=\{0\}$，因而满射，$B$ 极大单调。若 $A=N_C$，Hilbert 空间的度量投影 $p=P_Cy$ 的变分不等式给出 $y-p\in N_C(p)$，因法锥为锥，$y\in p+\lambda N_C(p)$，故在全空间具有满射性，从而 $N_C$ 极大单调。

## 139.4 预解与坚定非扩张对应

令 $A$ 极大单调、$\lambda>0$，定义预解
$$
J_\lambda=(I+\lambda A)^{-1}:H\to H .
$$
满射性保证对每个 $y$，至少存在一个 $x$ 满足 $y=x+\lambda a$；若两个解满足同一个 $y$，将两图点的单调性与 $a_1-a_2=-(x_1-x_2)/\lambda$ 结合，即得 $x_1=x_2$。故预解是在全空间定义的单值映射。

对 $u,v$，记 $p=J_\lambda u,q=J_\lambda v$。由 $(u-p)/\lambda\in Ap$ 与 $(v-q)/\lambda\in Aq$，
$$
\langle p-q,(u-v)-(p-q)\rangle\ge0,
$$
即
$$
\|J_\lambda u-J_\lambda v\|^2\le
\langle J_\lambda u-J_\lambda v,u-v\rangle .
$$
满足此式的映射称坚定非扩张（firmly nonexpansive）。展开范数平方，还等价于
$$
\|J_\lambda u-J_\lambda v\|^2+
\|(I-J_\lambda)u-(I-J_\lambda)v\|^2\le\|u-v\|^2 .
$$
所以 $J_\lambda$ 和 $I-J_\lambda$ 都坚定非扩张，特别地，二者均为非扩张映射。

反之，任取全空间上的坚定非扩张映射 $J:H\to H$，固定 $\lambda>0$，定义
$$
\operatorname{gra} A=\{(Ju,(u-Ju)/\lambda):u\in H\}.
$$
坚定非扩张性保证该图的单调性；而每个 $u$ 均可表示为该图点的 $x+\lambda a$，故满射，由 Minty 得极大单调，且 $J=(I+\lambda A)^{-1}$。由此建立两类映射与关系之间的对应。

此外，$J_\lambda x=x$ 当且仅当 $0\in Ax$，故零点集等于该非扩张映射的不动点集，由第137章可知其闭且凸（允许为空）。对法锥，$J_\lambda=P_C$，即对 $N_C$ 而言，参数 $\lambda$ 的取值不影响预解映射。一般极大单调关系的预解依赖 $\lambda$。

## 习题

<div data-mb-exercise="ch139-ex01">

证明单调与 Cayley 坐标中非扩张性的等价，并给出坐标反变换。

</div>
<div data-mb-exercise="ch139-ex02">

证明单点非扩张延拓的有限闭球交性质，再由弱紧性推出相应闭球族的公共点存在性。

</div>
<div data-mb-exercise="ch139-ex03">

利用单点延拓证明 Minty 满射定理的必要性，再证明其充分性。

</div>
<div data-mb-exercise="ch139-ex04">

证明预解坚定非扩张及其补映射坚定非扩张；反向从坚定非扩张映射构造极大单调图。

</div>
<div data-mb-exercise="ch139-ex05">

证明有界正半定自伴算子与闭凸集法锥均极大单调，写出两类关系的预解。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十九章)
