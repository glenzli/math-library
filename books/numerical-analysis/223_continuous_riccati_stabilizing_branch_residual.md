# 第二百二十三章 连续代数 Riccati 方程的稳定根、Hamilton 块与残差

前几章的 Lyapunov 方程是线性的，而连续代数 Riccati 方程多了一个对称二次项。这样一来，同一方程可能存在多个残差为零的实对称解；数值求解必须准确说明目标是哪个解支。这里研究抽象矩阵方程的稳定解选择、块谱表示和原残差误差认证，不依赖具体应用模型。

## 223.1 非线性方程与稳定解的定义

设 $A\in\mathbb R^{n\times n}$、$G=G^T\succeq0$、$Q=Q^T\succ0$，对实对称未知矩阵 $X$，定义 Riccati 残差

$$
\mathcal R(X)=A^TX+XA-XGX+Q.
$$

连续代数 Riccati 方程要求 $\mathcal R(X)=0$。称这样的实对称解为稳定解，如果 $A-GX$ 的全部复特征值实部严格负（即它是 Hurwitz 矩阵）。这里作出 $Q\succ0$ 的较强假设，以便证明本章及下一章的结构结论；一般半正定右端需要额外条件。

残差为零并不能决定解支。例如标量 $A=1,G=1,Q=1$，方程是 $2x-x^2+1=0$，两个根 $x_\pm=1\pm\sqrt2$ 都严格满足原方程，但对应的闭合矩阵 $1-x_\pm=\mp\sqrt2$。只有正根 $x_+$ 是稳定解。实际数值认证需要同时检查残差和相应的稳定性。

## 223.2 稳定解的正定性与唯一性

若 $X$ 是稳定解，写 $A_X=A-GX$，原方程等价于 Lyapunov 方程

$$
A_X^TX+XA_X=-(Q+XGX).
$$

因为 $X$ 对称，$XGX\succeq0$，故右侧的负号以内严格正定。第219章的积分解结论意味着

$$
X=\int_0^\infty e^{tA_X^T}(Q+XGX)e^{tA_X}\,dt\succ0.
$$

因此在本章条件下，稳定解自动正定，不需要对所有可能的非稳定解作正性假设。

为了证明唯一性，对任意两个实对称矩阵 $X,Y$，记 $D=X-Y$，直接展开二次项可得恒等式

$$
\mathcal R(X)-\mathcal R(Y)=A_X^TD+DA_Y.
$$

因为 $XGX-YGY=XGD+DGY$。若 $X,Y$ 均为稳定解，右侧为零。考察 $e^{tA_X^T}D e^{tA_Y}$，其导数恒等于零，而两个矩阵均有指数衰减，所以它随时间趋零，只能有 $D=0$。这证明稳定解至多一个；这里并未自动证明它一定存在。下一章将在已提供稳定初值的情况下证明迭代产生这样的解。

## 223.3 非线性残差与稳定分支的误差

更一般地，若真实稳定解 $Y$ 已知存在，而候选 $X=X^T$ 的 $A_X$ 也已认证稳定，且分别具有传播界

$$
\|e^{tA_X}\|_2\le M_Xe^{-\alpha_Xt},\qquad
\|e^{tA_Y}\|_2\le M_Ye^{-\alpha_Yt}\qquad(t\ge0)
$$

（$\alpha_X,\alpha_Y>0$），则差方程

$$
A_X^T(X-Y)+(X-Y)A_Y=\mathcal R(X)
$$

由 Sylvester 积分给出

$$
X-Y=-\int_0^\infty e^{tA_X^T}\mathcal R(X)e^{tA_Y}\,dt,
\qquad
\|X-Y\|_2\le\frac{M_XM_Y}{\alpha_X+\alpha_Y}\|\mathcal R(X)\|_2.
$$

负号来自两个稳定生成元的积分微分关系。此证书不仅需要候选的传播率，也需要另一份真实稳定解的传播率下界；如果后者尚未认证，则不能把候选的稳定性证明自动当作完整的全局误差界。下一章的单侧残差结构会给出在某些情形不需要独立真实解传播常数的更实用证书。

在本章条件下，候选稳定性可以通过自身作为 Lyapunov 候选得到充分认证：若 $lI\preceq X\preceq LI$，$l>0$，且 $Q\succeq qI$、$\|\mathcal R(X)\|_2<q$，则

$$
A_X^TX+XA_X=\mathcal R(X)-Q-XGX
\preceq-(q-\|\mathcal R(X)\|_2)I.
$$

因此由第219章能量论证，$A_X$ 严格稳定且具有相应的显式衰减率。这能有效防止迭代误入另一个不稳定零残差根支。

## 223.4 Hamilton 块矩阵的稳定子空间

构造实矩阵

$$
\mathcal H=\begin{pmatrix}A&-G\\-Q&-A^T\end{pmatrix}.
$$

任意实对称 $X$ 都满足

$$
\mathcal H\begin{pmatrix}I\\X\end{pmatrix}
=\begin{pmatrix}I\\X\end{pmatrix}(A-GX)+
\begin{pmatrix}0\\-\mathcal R(X)\end{pmatrix}.
$$

因此当残差为零时，图空间 $\operatorname{ran}(I,X)^T$ 是 $\mathcal H$ 的不变子空间。事实上，在这个根存在时可用可逆矩阵 $T=\begin{pmatrix}I&0\\X&I\end{pmatrix}$ 直接相似变换：

$$
T^{-1}\mathcal H T=
\begin{pmatrix}
A-GX&-G\\0&-(A-GX)^T
\end{pmatrix}.
$$

如果恰是稳定根，左上块全处在左半平面，右下块全处在右半平面。因此 $\mathcal H$ 的稳定广义谱空间恰为上述图空间，维数为 $n$。如果算法得到了包含该空间的基 $\binom UV$（各块 $n$ 阶），且 $U$ 可逆，就可通过 $X=VU^{-1}$ 恢复解；真实图空间必有这个可逆性。

实际算法往往只能给出近似子空间。设返回 $U,V$、小矩阵 $K$，满足 $U$ 可逆，并认证其分块残差

$$
\mathcal H\begin{pmatrix}U\\V\end{pmatrix}
-\begin{pmatrix}U\\V\end{pmatrix}K=
\begin{pmatrix}F_1\\F_2\end{pmatrix}.
$$

令 $X=VU^{-1}$。把上下块方程分别右乘 $U^{-1}$，并将下块减 $X$ 乘上块，就得到

$$
\mathcal R(X)=(XF_1-F_2)U^{-1},
$$

其中 $\mathcal R$ 的代数公式对不对称矩阵也成立。于是可由 $\|U^{-1}\|_2$ 和两个分块误差认证原残差。但小子空间残差还不足以保证恢复的 $X$ 对称、正定或稳定，必须分别检查；若要对已恢复的近似 $X$ 做对称化，也应重新认证对称化后的原方程残差与稳定性。

## 习题

<div data-mb-exercise="ch223-ex01">

标量 $A=2,G=1,Q=3$。求两个 Riccati 根，判断哪一个是稳定解，验证稳定根的正性。

</div>

<div data-mb-exercise="ch223-ex02">

已知某实对称候选 $0.5I\preceq X\preceq2I$，$Q\succeq I$，$G\succeq0$，原 Riccati 残差谱范数至多0.1。证明 $A-GX$ 稳定并给出可认证的指数传播常数。

</div>

<div data-mb-exercise="ch223-ex03">

若真实稳定根与候选对应矩阵的传播常数分别为 $M_Y=2,\alpha_Y=0.5$ 与 $M_X=1.5,\alpha_X=0.25$，而候选残差范数至多0.003，给出解误差上界。

</div>

<div data-mb-exercise="ch223-ex04">

取标量 $A=0,G=Q=1$。写出对应 $\mathcal H$，求稳定特征值及其特征向量，利用图空间恢复 Riccati 稳定根。

</div>

<div data-mb-exercise="ch223-ex05">

某近似图空间返回 $U,V,K$，已有 $\|U^{-1}\|_2\le3,\|VU^{-1}\|_2\le2,\|F_1\|_2\le10^{-4},\|F_2\|_2\le3\times10^{-4}$。给出恢复矩阵的原 Riccati 残差证书，说明还需要检查哪些性质才能把它作为稳定根的近似。

</div>

[本章习题解答](SOLUTIONS.md#第二百二十三章)
