# 第一百四十二章 Lipschitz 单调扰动、极大单调和与前向–后向迭代

近端点法要求求解整个关系的预解，但在许多问题中，关系 $A+B$ 由一个预解易于计算的极大单调关系 $A$ 与一个易于求值的单值映射 $B$ 组成。本章先证明在 $B$ 处处定义、单调且 Lipschitz 时，和关系为极大单调；再在 $B$ 满足余强制性时，构造仅需计算 $B$ 与 $A$ 预解的前向–后向迭代，并证明整个序列的弱收敛性及残差估计。

## 142.1 Lipschitz 单调扰动的极大和

设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 极大单调，$B:H\to H$ 处处定义、单调且 $L$-Lipschitz，$L<\infty$。定义和关系
$$
(A+B)x=\{a+Bx:a\in Ax\}.
$$
将两项单调不等式相加，即得和关系的单调性。一般不能断言任意两个极大单调关系的和仍为极大单调。

取 $\lambda>0$ 使 $\lambda L<1$（若 $L=0$，任意正 $\lambda$），固定 $u\in H$。考虑
$$
\Phi_u(x)=J_{\lambda A}(u-\lambda Bx),\qquad J_{\lambda A}=(I+\lambda A)^{-1}.
$$
因 $A$ 极大单调，其预解在全空间上为非扩张映射，故
$$
\|\Phi_u(x)-\Phi_u(y)\|\le\lambda L\|x-y\|.
$$
由 Banach 压缩映射原理，存在唯一不动点 $p=\Phi_u(p)$。预解关系说明
$$
u-\lambda Bp\in p+\lambda Ap,\qquad
u\in p+\lambda(A+B)p.
$$
上述包含对任意 $u$ 成立，故 $I+\lambda(A+B)$ 满射。Minty 定理推出 $A+B$ 极大单调。因此也可由压缩迭代计算和关系的隐式预解；此处选取充分小的 $\lambda$ 只是用于证明满射，在极大单调性成立后，预解对所有正 $\lambda$ 存在。

## 142.2 余强制性与显式前向映射

另假设 $B$ 是 $\beta$-余强制（$\beta>0$），即
$$
\langle Bx-By,x-y\rangle\ge\beta\|Bx-By\|^2 .
$$
由 Cauchy–Schwarz 不等式得 $B$ 为 $1/\beta$-Lipschitz，且为单调映射，所以可应用上一节定理。令 $G_\gamma=I-\gamma B$，$0<\gamma<2\beta$。展开范数平方得
$$
\begin{aligned}
\|G_\gamma x-G_\gamma y\|^2
&=\|x-y\|^2-2\gamma\langle Bx-By,x-y\rangle+\gamma^2\|Bx-By\|^2\\
&\le \|x-y\|^2-\gamma(2\beta-\gamma)\|Bx-By\|^2 .
\end{aligned}
$$
所以前向映射为非扩张映射，且残差平方项的系数为正。边界 $\gamma=2\beta$ 仍为非扩张映射，却失去右端残差平方项的正系数；不能据此直接推出下文的收敛结论。

例如若 $B$ 是有界自伴正半定算子且 $0\preceq B\preceq L I$、$L>0$，则 $\|Bx\|^2\le L\langle Bx,x\rangle$（由自伴正算子的平方根或谱函数演算），所以 $B$ 为 $1/L$-余强制。然而，反自伴旋转算子 $B(x_1,x_2)=(-x_2,x_1)$ 单调且 1-Lipschitz，但相应内积恒为零，对非零差值不满足具有正系数的余强制不等式；因此单调性与 Lipschitz 连续性不能推出余强制性。

## 142.3 前向–后向固定点与 Fejér 下降

假设零点集
$$
Z=\{z:0\in Az+Bz\}
$$
非空。前向–后向映射为
$$
T_\gamma=J_{\gamma A}(I-\gamma B).
$$
由预解定义，$z=T_\gamma z$ 当且仅当 $-\!Bz\in Az$，所以对任何 $\gamma>0$ 都有 $\operatorname{Fix}(T_\gamma)=Z$。一般而言 $T_\gamma$ 不等于和关系的预解映射 $J_{\gamma(A+B)}$：前者在当前迭代点计算 $Bx$，后者隐式地在待求点处计算 $Bp$。

取 $x$、$p=T_\gamma x$，并取 $z\in Z$。由 $J_{\gamma A}$ 的坚定非扩张性的平方和不等式，应用于输入 $x-\gamma Bx,z-\gamma Bz$，
$$
\|p-z\|^2+\|(x-p)-\gamma(Bx-Bz)\|^2
\le\|(x-z)-\gamma(Bx-Bz)\|^2.
$$
再应用142.2节的前向映射估计得
$$
\boxed{
\|p-z\|^2+\|(x-p)-\gamma(Bx-Bz)\|^2
+\gamma(2\beta-\gamma)\|Bx-Bz\|^2
\le\|x-z\|^2.}
$$
该下降不等式包含两个残差项。令 $r=x-p,d=Bx-Bz$。由平方范数估计，
$$
\|r\|^2\le2\|r-\gamma d\|^2+2\gamma^2\|d\|^2.
$$
所以若 $\gamma$ 在一个远离零及 $2\beta$ 的闭区间内，两个下降项可一致控制不动点残差 $\|x-p\|^2$。

## 142.4 变步长全序列弱收敛

取步长序列满足 $0<\gamma_*\le\gamma_k\le\gamma^*<2\beta$，定义
$$
x_{k+1}=J_{\gamma_k A}(x_k-\gamma_k Bx_k).
$$
记 $r_k=x_k-x_{k+1}$、$d_k=Bx_k-Bz$。上一节不等式求和并令项数趋于无穷得
$$
\sum_k\|r_k-\gamma_kd_k\|^2+
\sum_k\gamma_k(2\beta-\gamma_k)\|d_k\|^2
\le\|x_0-z\|^2.
$$
因 $\gamma_k(2\beta-\gamma_k)\ge c=\gamma_*(2\beta-\gamma^*)>0$，故 $d_k\to0$ 强，$r_k-\gamma_kd_k\to0$ 强，从而 $r_k\to0$ 强；且迭代点到每个 $z\in Z$ 的距离单调非增，故迭代序列本身有界。

为确定弱子列极限，定义和图中的残差元素
$$
a_{k+1}=\frac{x_k-x_{k+1}}{\gamma_k}-Bx_k\in Ax_{k+1},\quad
b_{k+1}=a_{k+1}+Bx_{k+1}\in(A+B)x_{k+1}.
$$
因为 $\gamma_k\ge\gamma_*$，$r_k\to0$，且 $B$ 为 Lipschitz 映射，
$$
\|b_{k+1}\|\le(\gamma_*^{-1}+\beta^{-1})\|r_k\|\to0.
$$
任取弱收敛子列 $x_{k_j}\rightharpoonup w$，由于 $r_{k_j}\to0$，同样有 $x_{k_j+1}\rightharpoonup w$。由第142.1节和关系极大单调及第140章弱强图闭性，$0\in(A+B)w$，即 $w\in Z$。

迭代点到每个 $z\in Z$ 的距离均有极限。若两个弱聚点 $w,v\in Z$ 不同，距离平方差 $\|x_k-w\|^2-\|x_k-v\|^2$ 有极限，但按内积恒等式沿两子列分别应为 $-\|w-v\|^2$ 及 $\|w-v\|^2$，矛盾。所以弱子列极限唯一，由 Hilbert 空间有界列的弱子列紧性知整个序列弱收敛于 $Z$ 中某点。相较于第140章近端点法，此处还需处理单值扰动项：若缺少 Lipschitz 控制，不能直接将 $Bx_k$ 换成 $Bx_{k+1}$ 并据闭图性质确定极限。

## 142.5 残差上界与非余强制反例

由142.4节残差平方和估计，
$$
\sum_k\|r_k\|^2\le
2\max\left(1,\frac{(\gamma^*)^2}{c}\right)\|x_0-z\|^2,\qquad c=\gamma_*(2\beta-\gamma^*).
$$
因此由前 $N$ 项平方残差的平均值估计得
$$
\min_{0\le k<N}\|r_k\|
\le\sqrt{2\max(1,(\gamma^*)^2/c)}\,\frac{\|x_0-z\|}{\sqrt N}.
$$
和关系残差 $\|b_{k+1}\|$ 的最好界只需再乘 $\gamma_*^{-1}+\beta^{-1}$。若步长恒定，$T_\gamma$ 为两个非扩张映射的复合，所以 $\|r_{k+1}\|=\|T_\gamma x_k-T_\gamma x_{k+1}\|\le\|r_k\|$；故固定步长时上界也控制末次残差，并由平方和可和得到 $o(N^{-1/2})$，但变量步长时不自动有此单调性。

若仅要求 $B$ 单调 Lipschitz，显式前向迭代可能发散。取 $A=0$，$H=\mathbb R^2$、$Bx=(-x_2,x_1)$，其唯一零点为零。此时 $J_{\gamma A}=I$，$x_{k+1}=(I-\gamma B)x_k$。由于 $B^TB=I$、$\langle x,Bx\rangle=0$，
$$
\|x_{k+1}\|^2=(1+\gamma^2)\|x_k\|^2
$$
对任意 $\gamma>0$ 均成立；非零初值的迭代序列发散。这并不违反第142.1节的极大单调和定理；这说明隐式预解和显式前向迭代的收敛条件不同。

## 习题

<div data-mb-exercise="ch142-ex01">

证明极大单调 $A$ 与全空间 Lipschitz 单调 $B$ 之和极大单调，说明小参数在满射性证明中的作用。

</div>
<div data-mb-exercise="ch142-ex02">

证明余强制性推出 Lipschitz 性，推导前向映射不等式，并举出单调 Lipschitz 但不余强制的例子。

</div>
<div data-mb-exercise="ch142-ex03">

证明前向–后向映射不动点与和关系零点等价，并利用预解的坚定非扩张性推导包含两个残差项的下降不等式。

</div>
<div data-mb-exercise="ch142-ex04">

在变步长统一正上下界下证明全列弱收敛，特别说明怎样将真实和关系残差传递到弱聚点。

</div>
<div data-mb-exercise="ch142-ex05">

证明最小残差的逆平方根估计以及固定步长的末次残差界，并验证旋转算子前向迭代的发散性。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十二章)
