# 第六十三章　加权最小二乘与度量最短解：误差空间和参数空间可以使用不同的尺子

第九章的最小二乘用 Euclidean 范数比较数据误差；当参数不唯一时，它又用普通 Euclidean 范数挑出唯一最短解。但在数学上，这两个空间的度量没有理由必须相同。本章用正定矩阵分别给误差空间与参数空间定义内积，证明加权法方程、投影的度量自伴随关系，以及当参数不唯一时怎样选取指定参数度量中的最小范数解。最后区分严格正定权与允许误差方向零权重的半正定情形。

## 63.1 数据空间的正定加权内积

固定实矩阵 $A\in\mathbb R^{m\times n}$、数据向量 $b\in\mathbb R^m$，其中 $m,n$ 为正整数。给定实对称正定矩阵 $W\in\mathbb R^{m\times m}$，定义数据空间中的内积和平方范数
$$
\langle u,v\rangle_W=u^\mathsf TWv,\qquad
\|u\|_W^2=u^\mathsf TWu.
$$
因为 $W$ 正定，这是真正的内积与范数。称以下问题的解为加权最小二乘解：
$$
\min_{x\in\mathbb R^n}\|Ax-b\|_W^2.
\tag{63.1}
$$
若 $W$ 为对角正矩阵，其对角元素分别给各数据坐标的误差平方乘上正系数；一般正定矩阵也具有合法的内积含义，但可能含非对角交叉项。

**定理 63.1（加权法方程与全部最优解）。** 问题 (63.1) 总能取到最小值。对固定的 $x$，以下条件等价：

1. $x$ 是加权最小二乘解；
2. $b-Ax$ 在 $W$ 内积下正交于 $\operatorname{ran}A$；
3. $A^\mathsf TWAx=A^\mathsf TWb$。

设 $x_0$ 为任意一个最优解，则最优解的全体为 $x_0+\ker A$。若 $A$ 满列秩，则最优解唯一且等于 $(A^\mathsf TWA)^{-1}A^\mathsf TWb$。

**证明。** 在配备 $W$ 内积的有限维空间中，$b$ 对子空间 $S=\operatorname{ran}A$ 存在唯一正交投影 $p$。写 $b=p+r$，其中 $r$ 与整个 $S$ 在 $W$ 内积下正交。对所有 $x$，$Ax-p\in S$，所以
$$
\|Ax-b\|_W^2=\|Ax-p\|_W^2+\|r\|_W^2.
$$
它恰在 $Ax=p$ 时达到最小值；由于 $p$ 属于像空间，至少有一个这样的 $x$。这也说明前两个条件等价。正交于 $S$ 当且仅当正交于每个列向量，故在 $W$ 内积下的正交关系等价于 $A^\mathsf TW(b-Ax)=0$，得到第三项。所有最优解都满足 $Ax=p=Ax_0$，恰相差 $\ker A$ 中的元素。

最后，若 $A^\mathsf TWAu=0$，左乘 $u^\mathsf T$ 得 $(Au)^\mathsf TW(Au)=0$，因 $W$ 正定必有 $Au=0$；反之也显然。所以 $\ker(A^\mathsf TWA)=\ker A$。若 $A$ 满列秩，则 $A^\mathsf TWA$ 可逆，由法方程得显式唯一解。$\square$

**例 63.2。** 取 $A=(1,1)^\mathsf T$、$b=(0,3)^\mathsf T$、$W=\operatorname{diag}(2,1)$。此时目标函数是 $2x^2+(x-3)^2$，法方程为 $3x=3$，故 $x=1$。若改用相等权重，则法方程为 $2x=3$，解为 $3/2$。矩阵 $A$ 和数据 $b$ 没有改变，改变的是数据空间中的距离尺度。

## 63.2 通过 Cholesky 回到通常最小二乘

由于 $W$ 正定，第六十二章保证存在可逆上三角矩阵 $R_W$ 满足 $W=R_W^\mathsf TR_W$。因此
$$
\|u\|_W=\|R_Wu\|_2.
$$
令 $\widetilde A=R_W A,\ \widetilde b=R_W b$，则问题 (63.1) 逐个 $x$ 等价于通常最小二乘问题
$$
\min_x\|\widetilde A x-\widetilde b\|_2^2.
$$
因为 $R_W$ 可逆，$\ker\widetilde A=\ker A$，而 $\operatorname{ran}\widetilde A=R_W(\operatorname{ran}A)$。由第九章的广义逆公式，全部最优解为
$$
x=\widetilde A^+\widetilde b+
(I_n-\widetilde A^+\widetilde A)z,\qquad z\in\mathbb R^n.
\tag{63.2}
$$
其中第一项是普通 Euclidean 参数范数下的最短最优解，而非自动在任意其他参数度量下最短。

**命题 63.3（数据空间的度量投影）。** 令 $\widetilde P=\widetilde A\widetilde A^+$，为通常 Euclidean 内积下投影到 $\operatorname{ran}\widetilde A$ 的算子。则加权最小二乘的拟合向量为 $P_W b$，其中
$$
P_W=R_W^{-1}\widetilde P R_W.
$$
这个算子满足
$$
P_W^2=P_W,\qquad \operatorname{ran}P_W=\operatorname{ran}A,\qquad
P_W^\mathsf TW=W P_W.
$$

**证明。** 变换后的最优拟合向量为 $\widetilde P \widetilde b$，还原至数据空间即 $R_W^{-1}\widetilde P R_W b$。由 $\widetilde P^2=\widetilde P$，相似变换给 $P_W^2=P_W$；像空间同样还原成 $\operatorname{ran}A$。利用 $\widetilde P^\mathsf T=\widetilde P$ 与 $W=R_W^\mathsf TR_W$，有
$$
P_W^\mathsf TW
=R_W^\mathsf T\widetilde P^\mathsf TR_W^{-\mathsf T} R_W^\mathsf TR_W
=R_W^\mathsf T\widetilde P R_W=W P_W.
$$
所以它虽未必是普通 Euclidean 内积中的自伴随算子，却在 $W$ 内积中自伴随并幂等，正是该度量下的正交投影。$\square$

若 $A$ 满列秩，用定理 63.1 的拟合解可直接写
$$
P_W=A(A^\mathsf TWA)^{-1}A^\mathsf TW.
$$
一般秩不足时需采用合适的广义逆表示，如命题中从 $\widetilde A^+$ 得到的公式。

## 63.3 参数空间的另一种度量

进一步给定正定矩阵 $G\in\mathbb R^{n\times n}$，定义参数空间范数 $\|x\|_G^2=x^\mathsf TGx$。现在首先要求 $x$ 最小化 (63.1)，在全部最优解中再要求 $\|x\|_G$ 最小。这是两层选择：并不是将两种代价直接相加。

**定理 63.4（加权最小范数最优解）。** 取 $W=R_W^\mathsf TR_W$、$G=R_G^\mathsf TR_G$ 的任意可逆 Cholesky 上三角因子。令
$$
B=R_W A R_G^{-1},\qquad d=R_W b.
$$
则在加权最小二乘最优解中，$G$ 范数最小的参数唯一，且等于
$$
x_*=R_G^{-1}B^+d.
$$

**证明。** 改用变量 $y=R_Gx$，由于 $R_G$ 可逆，这是 $x$ 与 $y$ 的双射，且
$$
\|Ax-b\|_W^2=\|By-d\|_2^2,\qquad
\|x\|_G^2=\|y\|_2^2.
$$
所以第一层问题变为通常最小二乘，第二层问题变为在其全部最优解中找普通 Euclidean 最小范数解。由第九章，后者唯一且是 $y_*=B^+d$，还原即得所述 $x_*$。$\square$

它也有不依赖于因子选择的几何刻画：设 $x_0$ 为一个加权最小二乘解，全部解为仿射空间 $x_0+\ker A$；其 $G$ 范数最小元恰是该仿射空间内唯一与 $\ker A$ 在 $G$ 内积下正交的向量。确实，通过对 $x_0$ 作 $\ker A$ 上的 $G$ 正交分解，可以减去沿核的分量，只保留正交分量；它仍在同一仿射空间，并且由 Pythagoras 公式有唯一最小范数。

**例 63.5。** 取 $A=(1\ \ 1)$、$b=1$，数据权为一，全部最优解恰是 $x_1+x_2=1$。若参数权为 $G=\operatorname{diag}(1,4)$，则需要在此直线上最小化 $x_1^2+4x_2^2$。核方向为 $(1,-1)^\mathsf T$，故最短解满足 $x_1-4x_2=0$。与约束联立得到 $x_*=(4/5,1/5)^\mathsf T$。普通 Euclidean 最短解则为 $(1/2,1/2)^\mathsf T$。二者拟合完全一样，参数表示不同。

## 63.4 半正定权下失去不可逆方向

如果 $W$ 只有半正定性，$\|u\|_W$ 可能对非零 $u$ 为零，因此不再是范数，而是一个半范数。不过谱定理仍给 $W=R^\mathsf TR$，可取对称半正定平方根 $R$，不要求它可逆。于是
$$
(Ax-b)^\mathsf TW(Ax-b)=\|RAx-Rb\|_2^2.
$$

**命题 63.6（半正定权的法方程）。** 若 $W$ 对称半正定，则加权最小二乘仍总有最优解，且最优解恰为 $A^\mathsf TWAx=A^\mathsf TWb$ 的全部解。若 $x_0$ 为某个最优解，则全部解为 $x_0+\ker(RA)$，且
$$
\ker(A^\mathsf TWA)=\ker(RA).
$$

**证明。** 将问题改写为矩阵 $RA$、数据 $Rb$ 的通常最小二乘。第九章给最优解存在、法方程与核空间描述；其法方程为 $(RA)^\mathsf TRAx=(RA)^\mathsf TRb$，恰是给定等式，而 $(RA)^\mathsf TR A$ 的核恰等于 $RA$ 的核。$\square$

半正定权的核可能把某些非零误差方向完全忽略，因此 $\ker(RA)$ 可能严格大于 $\ker A$，最优拟合向量 $Ax$ 也未必唯一。例如取 $A=I_2$、$b=(1,2)^\mathsf T$、$W=\operatorname{diag}(1,0)$，目标仅为 $(x_1-1)^2$。全体最优解为 $(1,t)^\mathsf T$（任意实数 $t$），拟合的第二坐标完全不受目标函数约束。变换后的拟合 $RAx$ 仍唯一，但不能由它唯一反求原始拟合 $Ax$。

## 习题

<div data-mb-exercise="ch63-ex01">

**63.1** 给 $A=(1,1,1)^\mathsf T$、$b=(0,1,5)^\mathsf T$ 及 $W=\operatorname{diag}(1,2,1)$，利用加权法方程求唯一最优参数，并计算加权残差平方范数。

</div>

<div data-mb-exercise="ch63-ex02">

**63.2** 取 $A=(1,1)^\mathsf T$、$W=\operatorname{diag}(1,4)$。求数据空间的加权投影 $P_W$，直接验证幂等性与 $P_W^\mathsf TW=W P_W$，并说明它是否为普通 Euclidean 正交投影。

</div>

<div data-mb-exercise="ch63-ex03">

**63.3** 对欠定方程 $x_1+x_2=2$，令参数度量为 $G=\operatorname{diag}(1,3)$。求加权最小范数解及其平方范数，再与普通 Euclidean 最短解比较。

</div>

<div data-mb-exercise="ch63-ex04">

**63.4** 令 $A=I_2,\ b=(2,3)^\mathsf T,\ W=\begin{pmatrix}1&1\\1&1\end{pmatrix}$。判断 $W$ 的半正定性，求全部最优解及最小残差平方值，并用 $\ker(RA)$ 解释为什么拟合向量不唯一。

</div>

<div data-mb-exercise="ch63-ex05">

**63.5** 给 $A=(1\ \ 2)$、$b=3$、数据权 $W=(4)$、参数权 $G=\operatorname{diag}(1,4)$。用定理 63.4 的变换公式求最小参数范数的最优解，再用约束加 $G$ 正交条件核对。

</div>
