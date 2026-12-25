# 第一百三十九章 极大单调关系、Minty 满射定理与坚定非扩张预解

前两章的非扩张映射已经给出不动点与迭代收敛的基本语言。若原始问题不是一个显式不动点方程，而是一个可能多值的包含 $0\in Ax$，可以先把隐式方程 $x+\lambda a=y$、$a\in Ax$ 变成单值映射。极大单调性恰是这一隐式方程在全 Hilbert 空间中可解的结构条件。本章证明这一事实，包括其满射性背后的几何延拓论证。

## 139.1 单调关系与极大性

设 $H$ 为实 Hilbert 空间。多值关系 $A:H\rightrightarrows H$ 由图
$$
\operatorname{gra} A=\{(x,a)\in H\times H:a\in Ax\}
$$
确定，定义域由 $Ax\ne\varnothing$ 的点组成。称 $A$ 单调，若任意两图点满足 $\langle x-y,a-b\rangle\ge0$。若其图非空且不能在保持单调的条件下严格扩张，称之为极大单调。

这与图中每个值是否为极大元素无关。由定义，单调 $A$ 极大的充要条件是：对于任意 $(x,a)\in H\times H$，如果
$$
\langle x-y,a-b\rangle\ge0\qquad ((y,b)\in\operatorname{gra} A),
$$
那么 $(x,a)$ 已属于图。必要性是把此点加进图，充分性是任一严格单调扩张都会提供这样的新点。

例如正半定有界自伴算子 $A=B$ 单调；闭凸集 $C\ne\varnothing$ 的法锥关系
$$
N_C(x)=\{a\in H:\langle a,y-x\rangle\le0\text{ 对所有 }y\in C\},\quad x\in C,
$$
在 $x\notin C$ 处为空，亦单调：两图点的法锥不等式相加即得单调性。它们是否极大，以及为何隐式方程在全空间可解，将用接下来的定理判定。

## 139.2 Cayley 坐标与单点延拓

固定 $\lambda>0$，对图点置
$$
u=x+\lambda a,\qquad v=x-\lambda a .
$$
若两图点对应 $u_i,v_i$，有
$$
\|u_1-u_2\|^2-\|v_1-v_2\|^2=4\lambda\langle x_1-x_2,a_1-a_2\rangle .
$$
因此单调图变为定义在某集合 $D\subset H$ 上的单值非扩张映射 $u\mapsto v=F(u)$：若 $u_1=u_2$，便有 $v_1=v_2$。反过来任何此类映射的图经
$$
x=(u+v)/2,\qquad a=(u-v)/(2\lambda)
$$
变回单调图。

现在证明任一非扩张映射 $F:D\to H$（$D\ne\varnothing$）能延拓到额外的一个点 $u_0$，即找 $v_0$ 使
$$
\|v_0-F(u)\|\le\|u_0-u\|\quad(u\in D).
$$
对有限个 $u_i\in D$，记 $v_i=F(u_i)$、$r_i=\|u_0-u_i\|$。考虑
$$
\Phi(v)=\max_i(\|v-v_i\|^2-r_i^2).
$$
投影到有限维线性空间 $\operatorname{span}\{v_i\}$ 不会增加任一距离，故可在其中求最小点 $v_*$；强制增长与连续性保证最小点存在。令活动指标是取到最大值的 $i$。必有 $v_*$ 属于活动点的凸包，否则取其在此有限凸包上的最近点 $w$，有对所有活动 $i$，
$$
\langle v_*-v_i,v_*-w\rangle\ge\|v_*-w\|^2>0.
$$
向 $w$ 移动少许会严格降低每个活动二次函数；非活动项原先有严格间隙且有限个，故也不会超过原最大值。这与最小性矛盾。

故可写 $v_*=\sum_i\alpha_i v_i$，$\alpha_i\ge0$、$\sum_i\alpha_i=1$，且非活动指标权零。令 $\bar u=\sum_i\alpha_i u_i$。利用方差的两点恒等式及非扩张性，
$$
\begin{aligned}
\Phi(v_*)&=\sum_i\alpha_i(\|v_*-v_i\|^2-\|u_0-u_i\|^2)\\
&=\tfrac12\sum_{i,j}\alpha_i\alpha_j\|v_i-v_j\|^2
-\tfrac12\sum_{i,j}\alpha_i\alpha_j\|u_i-u_j\|^2-\|u_0-\bar u\|^2
\le0 .
\end{aligned}
$$
因此任意有限个闭球 $\overline B(F(u_i),\|u_0-u_i\|)$ 的交非空。固定其中一个球；其弱紧性（Hilbert 自反性）及其他闭球弱闭，给全族有限交性质，故全交非空。从中取 $v_0$，即得到所需单点延拓。此证明只需单点，不需要先引用关于任意集合的整体 Lipschitz 延拓定理。

## 139.3 Minty 满射定理

对非空单调关系 $A$ 及任意 $\lambda>0$，有
$$
\boxed{A\text{ 极大单调}\quad\Longleftrightarrow\quad
\operatorname{ran}(I+\lambda A)=H.}
$$
若极大，则 Cayley 坐标定义域 $D=\operatorname{ran}(I+\lambda A)$。若仍有 $u_0\notin D$，上一节给单点非扩张延拓，反变换便严格扩张原单调图，矛盾。因此 $D=H$。

反向，若 $I+\lambda A$ 满射，而 $(x,a)$ 与全图单调相容，取 $y+\lambda b=x+\lambda a$，其中 $b\in Ay$。于是 $a-b=-(x-y)/\lambda$，故单调相容性给
$$
0\le\langle x-y,a-b\rangle=-\|x-y\|^2/\lambda .
$$
所以 $x=y,a=b$，$(x,a)$ 原来已属于图，$A$ 极大。特别，只需某个正 $\lambda$ 满射就能由极大性推出全部正 $\lambda$ 满射。

若 $A=B$ 为正半定有界自伴算子，则 $T=I+\lambda B$ 满足 $\langle Tx,x\rangle\ge\|x\|^2$，所以 $\|Tx\|\ge\|x\|$，值域闭，且由自伴性 $\operatorname{ran}(T)^\perp=\ker T=\{0\}$，故满射，$B$ 极大单调。若 $A=N_C$，Hilbert 最近点投影 $p=P_Cy$ 的变分不等式给 $y-p\in N_C(p)$，因法锥为锥，$y\in p+\lambda N_C(p)$，全空间满射，故 $N_C$ 极大单调。

## 139.4 预解与坚定非扩张对应

令 $A$ 极大单调、$\lambda>0$，定义预解
$$
J_\lambda=(I+\lambda A)^{-1}:H\to H .
$$
满射性保证每个 $y$ 至少有一个 $x$ 满足 $y=x+\lambda a$；若两个解满足同一个 $y$，将两图点的单调性与 $a_1-a_2=-(x_1-x_2)/\lambda$ 结合，立得 $x_1=x_2$。故预解是处处定义单值映射。

对 $u,v$，记 $p=J_\lambda u,q=J_\lambda v$。由 $(u-p)/\lambda\in Ap$ 与 $(v-q)/\lambda\in Aq$，
$$
\langle p-q,(u-v)-(p-q)\rangle\ge0,
$$
即
$$
\|J_\lambda u-J_\lambda v\|^2\le
\langle J_\lambda u-J_\lambda v,u-v\rangle .
$$
满足此式的映射称坚定非扩张（firmly nonexpansive）。将范数展开，还等价于
$$
\|J_\lambda u-J_\lambda v\|^2+
\|(I-J_\lambda)u-(I-J_\lambda)v\|^2\le\|u-v\|^2 .
$$
所以 $J_\lambda$ 和 $I-J_\lambda$ 都坚定非扩张，特别都普通非扩张。

反过来，任给全空间的坚定非扩张 $J:H\to H$，固定 $\lambda>0$，定义
$$
\operatorname{gra} A=\{(Ju,(u-Ju)/\lambda):u\in H\}.
$$
坚定非扩张性正好给图的单调性；而每个 $u$ 均为该图点的 $x+\lambda a$，故满射，由 Minty 得极大单调，且 $J=(I+\lambda A)^{-1}$。这给两类对象的等价转换。

此外 $J_\lambda x=x$ 当且仅当 $0\in Ax$，故零点集合是非扩张映射的不动点集，因第137章已证明的性质，它闭且凸（可能为空）。对法锥 $J_\lambda=P_C$，对任意这样的 $N_C$，$\lambda$ 的具体取值不影响预解。一般关系的预解则依赖 $\lambda$。

## 习题

<div data-mb-exercise="ch139-ex01">

证明单调与 Cayley 坐标中非扩张性的等价，并给出坐标反变换。

</div>
<div data-mb-exercise="ch139-ex02">

证明单点非扩张延拓的有限球交断言及由弱紧性得到的无限球交结论。

</div>
<div data-mb-exercise="ch139-ex03">

用单点延拓证明极大单调推出 Minty 满射；再用满射证明极大性。

</div>
<div data-mb-exercise="ch139-ex04">

证明预解坚定非扩张及其补映射坚定非扩张；反向从坚定非扩张映射构造极大单调图。

</div>
<div data-mb-exercise="ch139-ex05">

证明有界正半定自伴算子与闭凸集法锥均极大单调，明确两者的预解含义。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十九章)
