# 第一百四十二章 Lipschitz 单调扰动、极大单调和与前向–后向迭代

近端点法要求求解整个关系的预解，但在许多问题中，关系 $A+B$ 由一个有容易计算预解的极大单调部分 $A$ 和一个容易直接计算值的单值部分 $B$ 组成。本章先证明在 $B$ 处处定义且 Lipschitz 单调时，和关系仍极大单调；再在 $B$ 余强制的更强条件下，构造只计算 $B$ 与 $A$ 预解的前向–后向迭代，并证明其全序列弱收敛和残差预算。

## 142.1 Lipschitz 单调扰动的极大和

设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 极大单调，$B:H\to H$ 处处定义、单调且 $L$-Lipschitz，$L<\infty$。定义和关系
$$
(A+B)x=\{a+Bx:a\in Ax\}.
$$
单调性由两个单调不等式相加显然。需要说明极大性，而不能直接认为任意两个极大单调关系的和都极大。

选一个 $\lambda>0$ 使 $\lambda L<1$（若 $L=0$，任意正 $\lambda$），固定 $u\in H$。考虑
$$
\Phi_u(x)=J_{\lambda A}(u-\lambda Bx),\qquad J_{\lambda A}=(I+\lambda A)^{-1}.
$$
因 $A$ 极大单调，其预解全空间非扩张；所以
$$
\|\Phi_u(x)-\Phi_u(y)\|\le\lambda L\|x-y\|.
$$
由 Banach 压缩映射定理，存在唯一固定点 $p=\Phi_u(p)$。预解关系说明
$$
u-\lambda Bp\in p+\lambda Ap,\qquad
u\in p+\lambda(A+B)p.
$$
对任意 $u$ 成立，故 $I+\lambda(A+B)$ 满射。Minty 定理推出 $A+B$ 极大单调。由此也可以用收缩迭代求和关系的隐式预解；这里选择小 $\lambda$ 只是用于证明满射，一旦极大单调确定，预解对所有正 $\lambda$ 存在。

## 142.2 余强制性与显式前向映射

现在额外假设 $B$ 是 $\beta$-余强制（$\beta>0$），即
$$
\langle Bx-By,x-y\rangle\ge\beta\|Bx-By\|^2 .
$$
Cauchy–Schwarz 给 $B$ 为 $1/\beta$-Lipschitz，且自然单调，所以前节适用。令 $G_\gamma=I-\gamma B$，$0<\gamma<2\beta$。范数展开给
$$
\begin{aligned}
\|G_\gamma x-G_\gamma y\|^2
&=\|x-y\|^2-2\gamma\langle Bx-By,x-y\rangle+\gamma^2\|Bx-By\|^2\\
&\le \|x-y\|^2-\gamma(2\beta-\gamma)\|Bx-By\|^2 .
\end{aligned}
$$
所以前向步非扩张，并有一个控制映射残差的严格系数。边界 $\gamma=2\beta$ 虽还可非扩张，却失去右端第二项的正系数；不能仅从非扩张性推出相同收敛结论。

例如若 $B$ 是有界自伴正半定算子且 $0\preceq B\preceq L I$、$L>0$，则 $\|Bx\|^2\le L\langle Bx,x\rangle$（由自伴正算子的平方根或谱函数演算），所以 $B$ 为 $1/L$-余强制。反之，纯斜自伴旋转 $B(x_1,x_2)=(-x_2,x_1)$ 单调且 1-Lipschitz，但内积差恒零，对非零差值不可能满足正余强制系数；因此单调 Lipschitz 和余强制不是同义条件。

## 142.3 前向–后向固定点与 Fejér 下降

假设零点集
$$
Z=\{z:0\in Az+Bz\}
$$
非空。前向–后向映射为
$$
T_\gamma=J_{\gamma A}(I-\gamma B).
$$
由预解定义，$z=T_\gamma z$ 当且仅当 $-\!Bz\in Az$，所以对任何 $\gamma>0$ 都有 $\operatorname{Fix}(T_\gamma)=Z$。一般而言 $T_\gamma$ 不等于和关系的预解 $J_{\gamma(A+B)}$：前者在旧点计算 $Bx$，后者隐式地在新点计算 $Bp$。

给定 $x$、$p=T_\gamma x$，并取 $z\in Z$。由 $J_{\gamma A}$ 的坚定非扩张范数和式，应用于输入 $x-\gamma Bx,z-\gamma Bz$，
$$
\|p-z\|^2+\|(x-p)-\gamma(Bx-Bz)\|^2
\le\|(x-z)-\gamma(Bx-Bz)\|^2.
$$
再用前节的余强制展开得到
$$
\boxed{
\|p-z\|^2+\|(x-p)-\gamma(Bx-Bz)\|^2
+\gamma(2\beta-\gamma)\|Bx-Bz\|^2
\le\|x-z\|^2.}
$$
这是比单纯非扩张更强的下降预算，含两个不同残差。令 $r=x-p,d=Bx-Bz$。由 Young/Cauchy–Schwarz 型平方估计，
$$
\|r\|^2\le2\|r-\gamma d\|^2+2\gamma^2\|d\|^2.
$$
所以若 $\gamma$ 在一个远离零及 $2\beta$ 的闭区间内，两项预算能统一控制完整固定点残差 $\|x-p\|^2$。

## 142.4 变步长全序列弱收敛

取步长序列满足 $0<\gamma_*\le\gamma_k\le\gamma^*<2\beta$，定义
$$
x_{k+1}=J_{\gamma_k A}(x_k-\gamma_k Bx_k).
$$
记 $r_k=x_k-x_{k+1}$、$d_k=Bx_k-Bz$。上一节不等式累加并令最大指标增大得
$$
\sum_k\|r_k-\gamma_kd_k\|^2+
\sum_k\gamma_k(2\beta-\gamma_k)\|d_k\|^2
\le\|x_0-z\|^2.
$$
因 $\gamma_k(2\beta-\gamma_k)\ge c=\gamma_*(2\beta-\gamma^*)>0$，知 $d_k\to0$ 强，$r_k-\gamma_kd_k\to0$ 强，故 $r_k\to0$ 强。另到每个 $z\in Z$ 的距离非递增且有界，故迭代序列本身有界。

为了辨认弱聚点，定义和图中的实际残差
$$
a_{k+1}=\frac{x_k-x_{k+1}}{\gamma_k}-Bx_k\in Ax_{k+1},\quad
b_{k+1}=a_{k+1}+Bx_{k+1}\in(A+B)x_{k+1}.
$$
因为 $\gamma_k\ge\gamma_*$，$r_k\to0$，而 $B$ Lipschitz，
$$
\|b_{k+1}\|\le(\gamma_*^{-1}+\beta^{-1})\|r_k\|\to0.
$$
任取弱收敛子列 $x_{k_j}\rightharpoonup w$，由于 $r_{k_j}\to0$，同样有 $x_{k_j+1}\rightharpoonup w$。由第142.1节和关系极大单调及第140章弱强图闭性，$0\in(A+B)w$，即 $w\in Z$。

每个 $z\in Z$ 的距离均有极限。若两个弱聚点 $w,v\in Z$ 不同，距离平方差 $\|x_k-w\|^2-\|x_k-v\|^2$ 有极限，但按内积恒等式沿两子列分别应为 $-\|w-v\|^2$ 及 $\|w-v\|^2$，矛盾。所以弱聚点唯一，Hilbert 有界列的弱序列紧性再给整个序列弱收敛到 $Z$ 中某点。相较于第140章近端点法，此处还多了需处理的单值扰动项：若只知道旧点而没有 Lipschitz 性，不能直接将 $Bx_k$ 换成 $Bx_{k+1}$ 以闭图辨认极限。

## 142.5 残差上界与非余强制反例

由第4节预算，
$$
\sum_k\|r_k\|^2\le
2\max\left(1,\frac{(\gamma^*)^2}{c}\right)\|x_0-z\|^2,\qquad c=\gamma_*(2\beta-\gamma^*).
$$
因此取前 $N$ 项平均，
$$
\min_{0\le k<N}\|r_k\|
\le\sqrt{2\max(1,(\gamma^*)^2/c)}\,\frac{\|x_0-z\|}{\sqrt N}.
$$
和关系残差 $\|b_{k+1}\|$ 的最好界只需再乘 $\gamma_*^{-1}+\beta^{-1}$。若步长恒定，$T_\gamma$ 为两个非扩张映射的复合，所以 $\|r_{k+1}\|=\|T_\gamma x_k-T_\gamma x_{k+1}\|\le\|r_k\|$；故固定步长时上界也控制末次残差，并由平方和可和得到 $o(N^{-1/2})$，但变量步长时不自动有此单调性。

若仅要求 $B$ 单调 Lipschitz，显式前向迭代可能根本不收敛。取 $A=0$，$H=\mathbb R^2$、$Bx=(-x_2,x_1)$，其唯一零点为零。此时 $J_{\gamma A}=I$，$x_{k+1}=(I-\gamma B)x_k$。由于 $B^TB=I$、$\langle x,Bx\rangle=0$，
$$
\|x_{k+1}\|^2=(1+\gamma^2)\|x_k\|^2
$$
对任意 $\gamma>0$ 恒成立，非零初值发散。这并不违反第142.1节的极大单调和结论，说明隐式求解和简单显式前向步的收敛条件确实不同。

## 习题

<div data-mb-exercise="ch142-ex01">

证明极大单调 $A$ 与全空间 Lipschitz 单调 $B$ 之和极大单调，指出小步长在证明中的作用。

</div>
<div data-mb-exercise="ch142-ex02">

证明余强制性推出 Lipschitz 性，推导前向映射不等式，并举出单调 Lipschitz 但不余强制的例子。

</div>
<div data-mb-exercise="ch142-ex03">

证明前向–后向映射不动点与和关系零点等价，并由预解坚定非扩张推导其双残差预算。

</div>
<div data-mb-exercise="ch142-ex04">

在变步长统一正上下界下证明全列弱收敛，特别说明怎样将真实和关系残差传递到弱聚点。

</div>
<div data-mb-exercise="ch142-ex05">

证明最好残差的平方根次数倒数估计以及固定步长的末次残差界，并核对纯旋转算子的发散例子。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十二章)
