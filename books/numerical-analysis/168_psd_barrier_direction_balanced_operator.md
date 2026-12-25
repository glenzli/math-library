# 第一百六十八章 矩阵障碍方程的双侧缩放与正定步长

半正定问题的中央路径可以用一个矩阵逆写成原变量方程。这使接近奇异的特征值在 Newton 线性系统中留下很大的系数，而且不仅影响对角方向，也影响不同特征空间之间的非对角方向。用正确的算子平方根做平衡，能把这些尺度同时控制，但一般不能简化成给矩阵左右各乘一次同一个矩阵。还须另外检查有限步后是否保持正定，因为只看到对角元为正远远不够。

## 168.1 矩阵逆项仍有强单调结构

在 $V=\mathbb S^n$（$n\ge1$）、Frobenius 内积下，令 $F:V\to V$ 全局 $m$-强单调、$L$-Lipschitz、$m>0,\ \beta\in V$。固定 $\tau>0$，在严格正定域定义

$$
H_\tau(X)=F(X)-\beta-\tau^2X^{-1}.
$$

中央解是该方程的唯一零点（[第166章](166_psd_spectral_smoothing_central_path_bias.md)）。对 $X,Y\succ0$，记 $\Delta=X-Y$，则

$$
X^{-1}-Y^{-1}=-X^{-1}\Delta Y^{-1}.
$$

因此

$$
\langle -(X^{-1}-Y^{-1}),X-Y\rangle
=\operatorname{tr}(\Delta X^{-1}\Delta Y^{-1})
=\|X^{-1/2}\Delta Y^{-1/2}\|_F^2\ge0 .
$$

这表明 $-\tau^2X^{-1}$ 单调（不是逐元素单调），$H_\tau$ 仍是强单调常数 $m$ 的映射。若 $X_\tau$ 为中央解，对任意正定试点 $X$，$\|X-X_\tau\|_F\le\|H_\tau(X)\|_F/m$，只需将强单调不等式用在 $X,X_\tau$。

## 168.2 坐标变换的导数是一个矩阵空间算子

以下设 $F(X)=AX+b$，其中 $A$ 为 $V$ 上的线性算子，$\langle X,AX\rangle\ge m\|X\|_F^2,\ \|A\|_{\mathrm{op}}\le L$，此处算子范数均为 Frobenius 诱导范数。对任意严格正定 $X$，进行变换

$$
Z=X-a\tau^2X^{-1},\qquad a>0,\qquad\mu=\sqrt a\,\tau .
$$

由上一章正根关系有 $X=P_\mu(Z)$。从逆差恒等式和正定域内逆的连续性（也可用 $X+U=X(I+X^{-1}U)$ 及小 $U$ 的几何级数）得 $D(X^{-1})[U]=-X^{-1}UX^{-1}$。故引入线性算子

$$
\mathcal T(U)=\tau^2X^{-1}UX^{-1},\qquad
J=A+\mathcal T,\qquad D=(I+a\mathcal T)^{-1}.
$$

这里 $J=DH_\tau(X)$，$D$ 为逆坐标变换的导数。可直接核对后一式：链式求导 $P_\mu(X-a\tau^2X^{-1})=X$，得到 $DP_\mu(Z)(I+a\mathcal T)=I$；而 $\mathcal T$ 在 Frobenius 空间自伴正定，因为 $X^{-1}$ 对称正定且 $\langle U,\mathcal T(U)\rangle=\tau^2\|X^{-1/2}UX^{-1/2}\|_F^2$，故 $I+a\mathcal T$ 可逆。

在 $X$ 的正交特征基中，写 $X=\operatorname{diag}(x_i)$、$x_i>0$；则 $\mathcal T$ 将矩阵元素 $U_{ij}$ 乘 $\tau^2/(x_i x_j)$，因而 $D$ 的逐元素系数为

$$
d_{ij}=\frac{1}{1+a\tau^2/(x_i x_j)}.
$$

这一系数也可直接用第166章谱平滑导数检查：$Z$ 与 $X$ 交换，在同一基的特征值分别是 $\lambda_i=x_i-a\tau^2/x_i$ 与 $x_i$，而 $\sqrt{\lambda_i^2+4\mu^2}=x_i+a\tau^2/x_i$。代入谱系数，分子分母消去 $x_i+x_j$ 后正得 $d_{ij}$。

注意正定矩阵的逆在变小的特征值上有大导数，不仅使 $d_{ii}$ 很小，还会使与其耦合的 $d_{ij}$ 很小。所以这里的斜率是一张矩阵空间的逐对特征值权重表，不能当成原向量空间里一次普通对角乘法。

## 168.3 平衡恢复保住了障碍方程的残差

设 $r=-aH_\tau(X)$，$B=aA-I$，$G=I+BD=aJD$。精确方向 $U$ 满足 $JU=-H_\tau(X)$；等价地先解 $Gp=r$ 再取 $U=Dp$。这与第157章的标量坐标变换是同一个内积空间代数关系。

取自伴算子平方根 $E=D^{1/2}$，在 $X$ 特征基中它将每个 $(i,j)$ 元素乘 $\sqrt{d_{ij}}$；这是作用于整个 $\mathbb S^n$ 的线性算子，而非某个矩阵的普通左乘。第155章给

$$
M=I+EBE=aEJE,\qquad
\langle V,MV\rangle\ge\min(1,am)\|V\|_F^2.
$$

这里 $aE\mathcal T E=I-D$，所以巨大对角权重被吸收到 $\mathcal T$ 的平方根缩放中。若辅助系统 $M y=Er$ 只解到近似 $\widetilde y$，记残差 $e=M\widetilde y-Er$。先恢复 $\widetilde p=r-BE\widetilde y$、再令 $\widetilde U=D\widetilde p$，则第155章的代数恒等式给

$$
J\widetilde U+H_\tau(X)=-(BEe)/a .
$$

这个传递没有对小 $d_{ij}$ 做除法。相比之下，直接采用 $U=E\widetilde y$ 的线性残差是 $E^{-1}e/a$，可能会放大很小特征值关联的方向上的误差。因此矩阵层面的平衡与恢复也要分开看待。

## 168.4 原变量有限步需要另外验正定

上述结果只是计算线性化的步 $U\in\mathbb S^n$。若直接在原变量上更新 $X+\alpha U$，$\alpha\ge0$，通过正定的平方根做合同分解，

$$
X+\alpha U=X^{1/2}\bigl(I+\alpha X^{-1/2}UX^{-1/2}\bigr)X^{1/2}.
$$

合同变换保持正定，所以设 $\zeta=\lambda_{\min}(X^{-1/2}UX^{-1/2})$，正定条件是 $1+\alpha\zeta>0$。若 $\zeta\ge0$，任意非负步长均正定；若 $\zeta<0$，就需 $0\le\alpha<-1/\zeta$。例如选择 $\alpha=1$ 而仅检查 $X+U$ 的所有对角元，不能代替这个特征值条件。

直接更新平滑方程坐标 $Z+p$ 再通过 $P_\mu$ 变回原变量，确实总给正定点；但 $P_\mu(Z+p)-X$ 一般不等于线性方向 $Dp$。在实现中选哪种更新必须与使用的残差和收敛论证保持一致。

## 习题

<div data-mb-exercise="ch168-ex01">

用逆差恒等式给出 $(X+U)^{-1}=X^{-1}-X^{-1}UX^{-1}+O(\|U\|_F^2)$ 的证明，其中 $X\succ0$ 固定、$U$ 对称且足够小。再证明 $\mathcal T:(U\mapsto\tau^2X^{-1}UX^{-1})$ 在 Frobenius 空间上自伴正定。

</div>

<div data-mb-exercise="ch168-ex02">

取 $X=\operatorname{diag}(1,2)$、$a=\tau=1$，求 $D$ 的三个不同逐元素系数。证明在此例不存在某个正定 $2\times2$ 矩阵 $S$，使 $D(U)=SUS$ 对所有对称矩阵 $U$ 成立。

</div>

<div data-mb-exercise="ch168-ex03">

取 $F(X)=2X$、$\beta=0,a=\tau=1$、$X=\operatorname{diag}(1,2)$。求 $H_\tau(X)$、精确原变量 Newton 方向 $U$、方程变量 $Z$ 和精确步 $p$，用 $U=Dp$ 核对。

</div>

<div data-mb-exercise="ch168-ex04">

在第168.1节的强单调假设下，令 $X\succ0$、$R=\|H_\tau(X)\|_F$，证明对原 VI 唯一解 $X_*$ 有 $\|X-X_*\|_F\le(R+\sqrt{R^2+4mn\tau^2})/(2m)$。要求不先估计中央解与试点的距离。

</div>

<div data-mb-exercise="ch168-ex05">

取 $X=\operatorname{diag}(2,1)$、$U=\begin{pmatrix}0&2\\2&0\end{pmatrix}$。求第168.4节给出的正定步长上限，并说明完整步为何失败，尽管它的所有对角元都没变。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十八章)
