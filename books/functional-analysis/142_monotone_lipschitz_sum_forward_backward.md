# 第一百四十二章 Lipschitz 单调扰动、极大单调和与前向–后向迭代

近端点法要求求解整个关系的预解，但在许多问题中，关系 $A+B$ 由一个预解易于计算的极大单调关系 $A$ 与一个易于求值的单值映射 $B$ 组成。本章先证明在 $B$ 处处定义、单调且 Lipschitz 时，和关系为极大单调；再在 $B$ 满足余强制性时，构造仅需计算 $B$ 与 $A$ 预解的前向–后向迭代，并证明整个序列的弱收敛性及残差估计。

## 142.1 Lipschitz 单调扰动下的极大单调性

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
对任意 $u\in H$，均得到 $u\in p+\lambda(A+B)p$，故满射。由 Minty 定理和已证单调性知 $A+B$ 极大单调。于是和关系的预解对所有正参数存在且单值；上面的压缩迭代计算方法则要求 $\lambda L<1$，不能仅由满射性推出该迭代对任意正参数仍为压缩迭代。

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
故 $G_\gamma$ 非扩张。当 $\gamma=2\beta$ 时仍有非扩张性，却不再得到正系数的残差平方下降项；此时收敛结论可能失效。例如 $A=0$（恒零算子），$B=\beta^{-1}I$ 满足 $\langle Bx-By,x-y\rangle=\beta\|Bx-By\|^2$，且和关系的唯一零点为零。对边界步长 $\gamma=2\beta$，前向–后向迭代为 $x_{k+1}=-x_k$，若 $x_0\ne0$ 则不收敛。

例如 $B$ 为有界自伴正半定线性算子且 $0\preceq B\preceq LI$、$L>0$，则由谱函数演算（$s^2\le Ls$ 对 $0\le s\le L$）有 $B^2\preceq LB$，即 $\|Bx\|^2\le L\langle Bx,x\rangle$。对任意两点应用于其差，得 $B$ 为 $1/L$-余强制。另一方面，实二维空间的反自伴旋转算子 $B(x_1,x_2)=(-x_2,x_1)$ 是线性等距映射，且对任意 $x,y$，$\langle Bx-By,x-y\rangle=0$，故单调且 $1$-Lipschitz；若 $x\ne y$，则 $\|Bx-By\|^2>0$，故不满足任何正系数的余强制不等式。因此单调且 Lipschitz 的条件严格弱于余强制性。

## 142.3 前向–后向不动点与 Fejér 下降不等式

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
若 $0<\gamma_*\le\gamma\le\gamma^*<2\beta$，令 $c=\gamma_*(2\beta-\gamma^*)>0$，则 $\gamma(2\beta-\gamma)\ge c$。由上式可知 $\|r\|^2\le 2\max(1,(\gamma^*)^2/c)[\|r-\gamma d\|^2+\gamma(2\beta-\gamma)\|d\|^2]$，于是下降不等式的两残差项一致控制完整不动点残差 $\|x-p\|^2$。

## 142.4 变步长前向–后向迭代的弱收敛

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
任取弱收敛子列 $x_{k_j}\rightharpoonup w$，由于 $r_{k_j}\to0$，同样有 $x_{k_j+1}\rightharpoonup w$。由第142.1节证明的和关系极大单调性及第140章的弱强图闭性，$0\in(A+B)w$，即 $w\in Z$。

由142.3节的下降不等式，迭代点到每个 $z\in Z$ 的距离单调非增，故均有极限。若存在两个弱子列极限 $w,v\in Z$，则 $\|x_k-w\|^2-\|x_k-v\|^2$ 有极限；由内积展开，沿相应两个弱收敛子列分别趋于 $-\|w-v\|^2$、$\|w-v\|^2$，故 $w=v$。由有界性，至少存在一个弱子列极限。若全序列不弱收敛于这个唯一极限，可选取保持在某一弱邻域之外的子列，再抽取弱收敛子列；后者同样必须收敛于该唯一极限，矛盾。故全序列弱收敛于 $Z$ 中某点。此处利用 $B$ 的 Lipschitz 性把旧迭代点的单值项转换为新点的和关系值，才能应用和关系的弱强图闭性。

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
和关系残差 $\|b_{k+1}\|$ 的最好界只需再乘 $\gamma_*^{-1}+\beta^{-1}$。若步长恒定，$T_\gamma$ 为两个非扩张映射的复合，所以 $\|r_{k+1}\|=\|T_\gamma x_k-T_\gamma x_{k+1}\|\le\|r_k\|$；故固定步长时前 $N$ 项的最好残差界也控制 $\|r_{N-1}\|$（以及更晚的 $\|r_N\|$），并由平方和可和得到 $o(N^{-1/2})$，但变量步长时不自动有此单调性。

若仅要求 $B$ 单调 Lipschitz，显式前向迭代可能发散。取 $A=0$，$H=\mathbb R^2$、$Bx=(-x_2,x_1)$，其唯一零点为零。此时 $J_{\gamma A}=I$，$x_{k+1}=(I-\gamma B)x_k$。由于 $B^TB=I$、$\langle x,Bx\rangle=0$，
$$
\|x_{k+1}\|^2=(1+\gamma^2)\|x_k\|^2
$$
对固定步长 $\gamma>0$，归纳得 $\|x_k\|=(1+\gamma^2)^{k/2}\|x_0\|$，所以非零初值时迭代的范数趋于正无穷；零初值时恒为零。与之相对，和关系 $A+B=B$ 由142.1节为极大单调，且其隐式预解 $J_{\gamma B}=(I+\gamma B)^{-1}$ 可由 $B^2=-I$ 显式写为 $(I-\gamma B)/(1+\gamma^2)$，故 $\|J_{\gamma B}x\|=\|x\|/\sqrt{1+\gamma^2}$，固定步长的近端点迭代几何收敛于零。这说明不能将隐式预解的收敛条件直接用于显式前向迭代。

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

在零点集非空且 $0<\gamma_*\le\gamma_k\le\gamma^*<2\beta$ 的条件下证明全列弱收敛，特别说明怎样将真实和关系残差传递到弱聚点。

</div>
<div data-mb-exercise="ch142-ex05">

证明最小残差的逆平方根估计以及固定步长的末次残差界，并验证旋转算子前向迭代的发散性。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十二章)
