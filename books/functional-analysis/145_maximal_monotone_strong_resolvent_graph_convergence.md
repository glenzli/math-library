# 第一百四十五章 极大单调关系的强预解收敛与图逼近

近端、分裂和隐式时间步算法常在一系列近似关系上运行。如果这些关系以合适方式收敛，何时能保证每次预解计算趋于原问题的预解？本章以 Minty 参数化把一个尺度的强预解收敛、全部尺度的强预解收敛和图点的强恢复统一起来，并说明图的弱闭性质及不动点逼近的边界。

## 145.1 强预解与强图点恢复

设 $H$ 为实 Hilbert 空间，$A_j,A:H\rightrightarrows H$ 为极大单调关系，$j\in\mathbb N$。记
$$
J_{j,\lambda}=(I+\lambda A_j)^{-1},\qquad J_\lambda=(I+\lambda A)^{-1},\qquad \lambda>0 .
$$
第139章说明这些预解在全空间单值、坚定非扩张。称在尺度 $\lambda$ 强预解收敛，是指对每个固定 $z\in H$，$J_{j,\lambda}z\to J_\lambda z$ 于范数；这不是算子范数收敛，也不要求收敛对所有有界集合一致。

考虑以下三个条件：

1. 对某个 $\lambda_0>0$，在尺度 $\lambda_0$ 强预解收敛。
2. 对全部 $\lambda>0$，强预解收敛。
3. 对任一 $(p,a)\in\operatorname{gra}A$，存在 $(p_j,a_j)\in\operatorname{gra}A_j$，使 $p_j\to p$、$a_j\to a$ 均为强收敛。

**定理。** 以上三条件等价。

证明 $1\Rightarrow3$：给定任一图点，设 $z=p+\lambda_0a$，则 $p=J_{\lambda_0}z$。令
$$
p_j=J_{j,\lambda_0}z,\qquad a_j=(z-p_j)/\lambda_0 .
$$
必有 $a_j\in A_jp_j$，且两者依预解收敛同时强收敛到 $p,a$。

证明 $3\Rightarrow2$：任取 $\lambda>0,z\in H$，令 $p=J_\lambda z,a=(z-p)/\lambda\in Ap$。由图点恢复，$z_j=p_j+\lambda a_j\to z$，且 $J_{j,\lambda}z_j=p_j$。非扩张性给
$$
\|J_{j,\lambda}z-J_\lambda z\|
\le\|z-z_j\|+\|p_j-p\|\to0 .
$$
而 $2\Rightarrow1$ 显然。证明中没有对两个不同尺度的预解表达式使用可能超过一的形式压缩常数，故对任意正尺度都成立。

若已知 $z_j\to z$ 强收敛，则同一非扩张估计还给 $J_{j,\lambda}z_j\to J_\lambda z$。在固定 $\lambda$，Yosida 近似 $A_{j,\lambda}=(I-J_{j,\lambda})/\lambda$ 因而也对每个强收敛输入强收敛到 $A_\lambda z$。注意这个结论固定 $\lambda>0$，它没有直接覆盖 $\lambda=\lambda_j\downarrow0$ 的无规则联合极限。

## 145.2 变图的弱极限与配对子条件

上述等价还推出一个适用于弱收敛的外图判据。设强预解收敛成立，且 $(x_j,y_j)\in\operatorname{gra}A_j$ 满足
$$
x_j\rightharpoonup x,\qquad y_j\rightharpoonup y,\qquad
\limsup_{j\to\infty}\langle x_j,y_j\rangle\le\langle x,y\rangle .
$$
则 $(x,y)\in\operatorname{gra}A$。证明：取任意 $(p,a)\in\operatorname{gra}A$，由第1节选强恢复点 $(p_j,a_j)\in\operatorname{gra}A_j$。单调性给
$$
0\le\langle x_j-p_j,y_j-a_j\rangle
=\langle x_j,y_j\rangle-\langle x_j,a_j\rangle
-\langle p_j,y_j\rangle+\langle p_j,a_j\rangle .
$$
由于弱收敛序列有界，后三个混合项按强弱配对收敛。在上述配对上极限假设下，取上极限得到 $\langle x-p,y-a\rangle\ge0$。对所有图点均成立，故极大单调性迫使 $(x,y)\in\operatorname{gra}A$。特别，当 $x_j$ 或 $y_j$ 至少一列强收敛，配对上极限条件自动成立；双弱收敛则必须另行检查这一条件。

作为反例，即使固定关系自身也未必弱-弱闭。取 $H=\ell^2$，$e_j$ 为标准基，$A=\partial\|\cdot\|^4/4$，即 $Ax=\|x\|^2x$。该凸连续函数的次微分极大单调（第141章）。令 $x_j=e_1+e_j$（$j\ge2$），则 $x_j\rightharpoonup e_1$，但 $Ax_j=2e_1+2e_j\rightharpoonup2e_1\ne A(e_1)$。配对 $\langle x_j,Ax_j\rangle=4$ 超过弱极限配对二，正好违反条件。这也说明图点的强恢复不能无条件地换为双弱闭性。

## 145.3 固定有限步的算法稳定性

设强预解收敛成立，给定同一尺度 $\lambda>0$。若 $z_j^0\to z^0$ 强收敛，定义各自近端迭代
$$
z_j^{k+1}=J_{j,\lambda}z_j^k,\qquad z^{k+1}=J_\lambda z^k .
$$
对于每个固定的非负整数 $k$，有 $z_j^k\to z^k$ 强收敛。证明是有限归纳：第1节给
$$
\|z_j^{k+1}-z^{k+1}\|
\le\|z_j^k-z^k\|+\|J_{j,\lambda}z^k-J_\lambda z^k\|.
$$
右侧在归纳假设下趋零。展开归纳还给
$$
\|z_j^k-z^k\|\le\|z_j^0-z^0\|+
\sum_{i=0}^{k-1}\|J_{j,\lambda}z^i-J_\lambda z^i\|.
$$
每个固定 $k$ 是有限和，所以逐点收敛足够；若 $k=k(j)\to\infty$，和项数量增加，当前假设没有足够的统一误差界，不能直接推出联合极限。类似地，固定有限次的非扩张预解和反射、加权平均的复合也稳定：由于反射 $2J_{j,\lambda}-I$ 随强收敛输入有相同性质，逐次归纳即可。这里不需要为多个关系构造和的预解或假设其极大单调性。

## 145.4 一致强单调条件下的零点强收敛

令 $A_j$ 全都为同一个 $\mu>0$ 的强单调关系，即
$$
\langle x-y,a-b\rangle\ge\mu\|x-y\|^2,\qquad (x,a),(y,b)\in\operatorname{gra}A_j .
$$
每个 $A_j$ 的预解为统一压缩。若 $p=J_{j,\lambda}z,q=J_{j,\lambda}w$，$a=(z-p)/\lambda,b=(w-q)/\lambda$，则
$$
(1+\lambda\mu)\|p-q\|^2\le\langle z-w,p-q\rangle\le\|z-w\|\|p-q\|,
$$
所以 Lipschitz 常数至少可取 $q_\lambda=1/(1+\lambda\mu)<1$。于是 Banach 不动点定理提供唯一固定点 $u_j$，它正是 $0\in A_j u_j$ 的唯一零点。

若还满足强预解收敛，则由图点强恢复对任意两图点传递强单调不等式，极限 $A$ 也为 $\mu$-强单调。也可直接对固定输入取极限，知 $J_\lambda$ 是同一个 $q_\lambda$ 压缩。故极限有唯一零点 $u$。比较不动点，
$$
\begin{aligned}
\|u_j-u\|&=\|J_{j,\lambda}u_j-J_\lambda u\|\\
&\le q_\lambda\|u_j-u\|+\|J_{j,\lambda}u-J_\lambda u\|,
\end{aligned}
$$
从而
$$
\boxed{\|u_j-u\|\le\frac1{1-q_\lambda}\|J_{j,\lambda}u-J_\lambda u\|\to0.}
$$
这条估计展示了统一强单调性如何把单次预解的稳定性提升到解的稳定性。如果强单调常数趋零或只知一般极大单调性，零点的强收敛不自动成立。例如在 $\mathbb R$ 上 $A_j u=u/j-1/\sqrt j$，每个都极大单调（连续线性加常数且 $I+\lambda A_j$ 满射），其预解为 $(z+\lambda/\sqrt j)/(1+\lambda/j)\to z$，极限关系 $A=0$。但 $A_j$ 的唯一零点为 $\sqrt j$，趋于无穷，而极限关系每一点都是零点。这里强单调常数 $1/j$ 走向零，完全符合上述限制。

## 习题

<div data-mb-exercise="ch145-ex01">

证明一个尺度强预解收敛、全部尺度强预解收敛与图点强恢复的等价，推广到强收敛输入。

</div>
<div data-mb-exercise="ch145-ex02">

证明变图的双弱极限与配对上极限判据，说明一强一弱时为何配对条件自动成立。

</div>
<div data-mb-exercise="ch145-ex03">

核对 $\ell^2$ 上四次范数次微分的双弱图闭性反例，明确是哪一个前提失败。

</div>
<div data-mb-exercise="ch145-ex04">

证明固定有限步近端算法的强收敛及显式误差累加界，并说明为何不能无条件让步数同时趋无穷。

</div>
<div data-mb-exercise="ch145-ex05">

证明一致强单调性下的极限零点强收敛和定量上界，核对强单调常数趋零时的反例。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十五章)
