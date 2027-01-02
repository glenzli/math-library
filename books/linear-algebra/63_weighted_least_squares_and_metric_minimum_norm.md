# 第六十三章　加权最小二乘与加权最小范数解

第九章用欧氏范数度量最小二乘残差，并在参数不唯一时选取欧氏范数最小的解。数据空间与参数空间可以分别赋予不同的内积。本章用正定矩阵分别给误差空间与参数空间定义内积，证明加权法方程、投影的度量自伴随关系，以及参数度量下最小范数解的存在性与唯一性。最后区分严格正定权与半正定数据权的情形。

## 63.1 数据空间的正定加权内积

固定实矩阵 $A\in\mathbb R^{m\times n}$、数据向量 $b\in\mathbb R^m$，其中 $m,n$ 为正整数。给定实对称正定矩阵 $W\in\mathbb R^{m\times m}$，定义数据空间中的内积和平方范数
$$
\langle u,v\rangle_W=u^\mathsf TWv,\qquad
\|u\|_W^2=u^\mathsf TWu.
$$
因为 $W$ 正定，上述定义给出内积和诱导范数的平方。称以下问题的解为加权最小二乘解：
$$
\min_{x\in\mathbb R^n}\|Ax-b\|_W^2.
\tag{63.1}
$$
若 $W$ 为对角正矩阵，每个数据坐标的误差平方以相应对角元素为权重；一般正定权矩阵给出的内积可能含非对角交叉项。

**定理 63.1（加权法方程与全部最优解）。** 问题 (63.1) 总能取到最小值。对给定的 $x$，以下条件等价：

1. $x$ 是加权最小二乘解；
2. $b-Ax$ 在 $W$ 内积下正交于 $\operatorname{ran}A$；
3. $A^\mathsf TWAx=A^\mathsf TWb$。

设 $x_0$ 为任意一个最优解，则最优解的全体为 $x_0+\ker A$。若 $A$ 满列秩，则最优解唯一且等于 $(A^\mathsf TWA)^{-1}A^\mathsf TWb$。

**证明。** 在配备 $W$ 内积的有限维空间中，$b$ 对子空间 $S=\operatorname{ran}A$ 存在唯一正交投影 $p$。写 $b=p+r$，其中 $r$ 与整个 $S$ 在 $W$ 内积下正交。对所有 $x$，$Ax-p\in S$，所以
$$
\|Ax-b\|_W^2=\|Ax-p\|_W^2+\|r\|_W^2.
$$
它恰在 $Ax=p$ 时达到最小值；由 $p$ 属于像空间，存在满足该条件的 $x$。这证明前两个条件等价。正交于 $S$ 当且仅当正交于每个列向量，故在 $W$ 内积下的正交关系等价于 $A^\mathsf TW(b-Ax)=0$，得到第三个条件。所有最优解都满足 $Ax=p=Ax_0$，它们与任一固定最优解之差恰取遍 $\ker A$。

最后，若 $A^\mathsf TWAu=0$，左乘 $u^\mathsf T$ 得 $(Au)^\mathsf TW(Au)=0$，由 $W$ 的正定性可得 $Au=0$；反向蕴涵直接成立。所以 $\ker(A^\mathsf TWA)=\ker A$。若 $A$ 满列秩，则 $A^\mathsf TWA$ 可逆，由法方程得显式唯一解。$\square$

**例 63.2（一元加权最小二乘）。** 取 $A=(1,1)^\mathsf T$、$b=(0,3)^\mathsf T$、$W=\operatorname{diag}(2,1)$。此时目标函数是 $2x^2+(x-3)^2$，法方程为 $3x=3$，故 $x=1$。若改用相等权重，则法方程为 $2x=3$，解为 $3/2$。两问题具有相同的矩阵 $A$ 和数据 $b$，仅数据空间的内积不同。

## 63.2 Cholesky 变量变换与加权投影

由于 $W$ 正定，第六十二章保证存在可逆上三角矩阵 $R_W$ 满足 $W=R_W^\mathsf TR_W$。因此
$$
\|u\|_W=\|R_Wu\|_2.
$$
令 $\widetilde A=R_W A,\ \widetilde b=R_W b$，则问题 (63.1) 对每个 $x$ 均与以下通常最小二乘目标相等
$$
\min_x\|\widetilde A x-\widetilde b\|_2^2.
$$
因为 $R_W$ 可逆，$\ker\widetilde A=\ker A$，而 $\operatorname{ran}\widetilde A=R_W(\operatorname{ran}A)$。由第九章的广义逆公式，全部最优解为
$$
x=\widetilde A^+\widetilde b+
(I_n-\widetilde A^+\widetilde A)z,\qquad z\in\mathbb R^n.
\tag{63.2}
$$
其中第一项是欧氏参数范数最小的最优解，不一定在其他参数度量下达到最小范数。

**命题 63.3（数据空间的度量投影）。** 令 $\widetilde P=\widetilde A\widetilde A^+$，为标准欧氏内积下投影到 $\operatorname{ran}\widetilde A$ 的算子。则加权最小二乘的拟合向量为 $P_W b$，其中
$$
P_W=R_W^{-1}\widetilde P R_W.
$$
这个算子满足
$$
P_W^2=P_W,\qquad \operatorname{ran}P_W=\operatorname{ran}A,\qquad
P_W^\mathsf TW=W P_W.
$$

**证明。** 变换后的最优拟合向量为 $\widetilde P \widetilde b$，变换回原数据空间可得 $R_W^{-1}\widetilde P R_W b$。利用 $\widetilde P^2=\widetilde P$ 及相似变换得 $P_W^2=P_W$；其像空间为 $\operatorname{ran}A$。利用 $\widetilde P^\mathsf T=\widetilde P$ 与 $W=R_W^\mathsf TR_W$，有
$$
P_W^\mathsf TW
=R_W^\mathsf T\widetilde P^\mathsf TR_W^{-\mathsf T} R_W^\mathsf TR_W
=R_W^\mathsf T\widetilde P R_W=W P_W.
$$
故该算子虽未必是标准欧氏内积中的自伴随算子，却在 $W$ 内积中自伴随并幂等，正是该度量下的正交投影。$\square$

若 $A$ 满列秩，用定理 63.1 的拟合解可写为
$$
P_W=A(A^\mathsf TWA)^{-1}A^\mathsf TW.
$$
秩不足时可采用广义逆表示，如命题中从 $\widetilde A^+$ 得到的公式。

## 63.3 参数度量下的最小范数解

进一步给定实对称正定矩阵 $G\in\mathbb R^{n\times n}$，令参数空间内积为 $\langle x,y\rangle_G=x^\mathsf TGy$，其诱导范数满足 $\|x\|_G^2=x^\mathsf TGx$。首先要求 $x$ 最小化 (63.1)，在全部最优解中再要求 $\|x\|_G$ 最小。这是分层的两个最优化问题，而非两者目标函数之和的最小化。

**定理 63.4（加权最小范数最优解）。** 取 $W=R_W^\mathsf TR_W$、$G=R_G^\mathsf TR_G$ 的可逆 Cholesky 上三角因子。令
$$
B=R_W A R_G^{-1},\qquad d=R_W b.
$$
则在加权最小二乘最优解中，$G$ 范数最小的参数唯一，且等于
$$
x_*=R_G^{-1}B^+d.
$$

**证明。** 令新变量 $y=R_Gx$，由于 $R_G$ 可逆，$x$ 与 $y$ 之间的变换为双射，且
$$
\|Ax-b\|_W^2=\|By-d\|_2^2,\qquad
\|x\|_G^2=\|y\|_2^2.
$$
由此第一层成为通常最小二乘问题，第二层则是在其全部最优解中求欧氏最小范数解。由第九章，后者唯一且是 $y_*=B^+d$，变换回原变量即得所述 $x_*$。$\square$

该最小范数解还可由内积正交性刻画：设 $x_0$ 为一个加权最小二乘解，全部解为仿射空间 $x_0+\ker A$；其 $G$ 范数最小元恰是该仿射空间内唯一与 $\ker A$ 在 $G$ 内积下正交的向量。对 $x_0$ 作关于 $\ker A$ 的 $G$ 正交分解，减去其在核上的正交投影，得到同一仿射空间中的唯一最小范数元；唯一性由勾股恒等式得到。

**例 63.5（欠定方程的加权最小范数解）。** 取 $A=(1\ \ 1)$、$b=1$，数据权为一，全部最优解恰是 $x_1+x_2=1$。若参数权为 $G=\operatorname{diag}(1,4)$，则需要在此直线上最小化 $x_1^2+4x_2^2$。核方向为 $(1,-1)^\mathsf T$，故最小范数解满足 $x_1-4x_2=0$。与约束联立得到 $x_*=(4/5,1/5)^\mathsf T$。欧氏最小范数解则为 $(1/2,1/2)^\mathsf T$。二者拟合向量相同，但参数向量不同。

## 63.4 半正定权最小二乘

若 $W$ 实对称半正定，$\|u\|_W=(u^\mathsf TWu)^{1/2}$ 定义一个半范数；当 $W$ 奇异时它对某些非零 $u$ 为零，不再是范数，而 $W$ 正定时仍是范数。由谱定理仍可得 $W=R^\mathsf TR$，可取对称半正定平方根 $R$，不要求它可逆。于是
$$
(Ax-b)^\mathsf TW(Ax-b)=\|RAx-Rb\|_2^2.
$$

**命题 63.6（半正定权的法方程）。** 若 $W$ 对称半正定，则加权最小二乘仍总有最优解，且最优解恰为 $A^\mathsf TWAx=A^\mathsf TWb$ 的全部解。若 $x_0$ 为某个最优解，则全部解为 $x_0+\ker(RA)$，且
$$
\ker(A^\mathsf TWA)=\ker(RA).
$$

**证明。** 将问题改写为矩阵 $RA$、数据 $Rb$ 的通常最小二乘。第九章给最优解存在、法方程与核空间描述；其法方程为 $(RA)^\mathsf TRAx=(RA)^\mathsf TRb$，恰是给定等式，而 $(RA)^\mathsf TR A$ 的核恰等于 $RA$ 的核。$\square$

由 $\ker(RA)=\{u:Au\in\ker R\}$ 及 $\ker R=\ker W$，其与 $\ker A$ 相等当且仅当 $\operatorname{ran}A\cap\ker W=\{0\}$。事实上，全体最优拟合向量为 $Ax_0+A(\ker(RA))=Ax_0+(\operatorname{ran}A\cap\ker W)$。故这一交空间为零恰是原拟合向量唯一的条件；若交空间非零，则原拟合向量不唯一。例如取 $A=I_2$、$b=(1,2)^\mathsf T$、$W=\operatorname{diag}(1,0)$，目标函数为 $(x_1-1)^2$。全体最优解为 $(1,t)^\mathsf T$（任意实数 $t$），目标函数不限制拟合向量的第二坐标。变换后的拟合 $RAx$ 仍唯一，但不能唯一确定原始拟合 $Ax$。

## 习题

<div data-mb-exercise="ch63-ex01">

**63.1** 给 $A=(1,1,1)^\mathsf T$、$b=(0,1,5)^\mathsf T$ 及 $W=\operatorname{diag}(1,2,1)$，利用加权法方程求唯一最优参数，并计算加权残差平方范数。

</div>

<div data-mb-exercise="ch63-ex02">

**63.2** 取 $A=(1,1)^\mathsf T$、$W=\operatorname{diag}(1,4)$。求数据空间的加权投影 $P_W$，直接验证幂等性与 $P_W^\mathsf TW=W P_W$，并说明它是否为普通 Euclidean 正交投影。

</div>

<div data-mb-exercise="ch63-ex03">

**63.3** 对欠定方程 $x_1+x_2=2$，令参数度量为 $G=\operatorname{diag}(1,3)$。求加权最小范数解及其平方范数，再与欧氏最小范数解比较。

</div>

<div data-mb-exercise="ch63-ex04">

**63.4** 令 $A=I_2,\ b=(2,3)^\mathsf T,\ W=\begin{pmatrix}1&1\\1&1\end{pmatrix}$。判断 $W$ 的半正定性，求全部最优解及最小残差平方值，并用 $\ker(RA)$ 解释为什么拟合向量不唯一。

</div>

<div data-mb-exercise="ch63-ex05">

**63.5** 给 $A=(1\ \ 2)$、$b=3$、数据权 $W=(4)$、参数权 $G=\operatorname{diag}(1,4)$。用定理 63.4 的变换公式求最小参数范数的最优解，再利用原约束及 $G$ 正交条件验证。

</div>
