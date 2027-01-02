# 第六十四章　等式约束最小二乘与 KKT 方程

上一章讨论无约束加权最小二乘。本章研究附加线性等式约束时的最小二乘问题。可通过选取一个可行点，在约束矩阵的核上参数化问题；也可利用包含约束及乘子的块线性系统求解。本章给出这两种方法的等价关系，包括参数与乘子的存在性及唯一性条件，以及块矩阵的可逆判据。

## 64.1 可行集与零空间法

固定实矩阵 $A\in\mathbb R^{m\times n}$、$C\in\mathbb R^{q\times n}$，给定 $b\in\mathbb R^m,\ d\in\mathbb R^q$。数据权 $W\in\mathbb R^{m\times m}$ 对称正定。考虑等式约束问题
$$
\min_{x\in\mathbb R^n}\frac12(Ax-b)^\mathsf TW(Ax-b)
\quad\text{使 }Cx=d. \tag{64.1}
$$
若 $d\notin\operatorname{ran}C$，则没有可行参数，故不存在最优解。以下总假设 $d\in\operatorname{ran}C$。

取任意可行点 $x_0$，满足 $Cx_0=d$；约束的全部解为 $x_0+\ker C$。设 $k=\dim\ker C$，取矩阵 $Z\in\mathbb R^{n\times k}$，其列构成 $\ker C$ 的任意一组基。则任意可行参数可唯一表示为
$$
x=x_0+Zz,\qquad z\in\mathbb R^k.
$$
若 $k=0$，则可行集只有 $x_0$，$Z$ 是无列矩阵，没有自由参数需要确定。

**定理 64.1（零空间最小二乘）。** 在可行性假设下，(64.1) 总有最优解。设 $k>0$，则求解 (64.1) 等价于对 $z$ 求加权最小二乘
$$
\min_{z\in\mathbb R^k}\|AZz-(b-Ax_0)\|_W^2.
$$
原问题最优解唯一，当且仅当 $\ker A\cap\ker C=\{0\}$。若 $x_*$ 为任一最优解，则全体最优解为
$$
x_*+(\ker A\cap\ker C).
$$

**证明。** 将唯一参数化 $x=x_0+Zz$ 代入目标函数并约去正常数因子 $1/2$，得到关于零空间坐标的加权最小二乘，因此由定理 63.1 至少有一个最优解。在 $z$ 空间中，其全部最优解是 $z_*+\ker(AZ)$。变换回原参数空间，得到 $x_*+Z(\ker(AZ))$。而 $Z$ 是到 $\ker C$ 的线性同构：若 $z\in\ker(AZ)$，则 $Zz\in\ker A$ 又在 $\ker C$；反向若 $u\in\ker A\cap\ker C$，可写 $u=Zz$ 且 $AZz=0$。故 $Z(\ker(AZ))=\ker A\cap\ker C$，得到解集表示及唯一性条件。若 $k=0$，唯一可行点即为唯一最优解且 $\ker C=\{0\}$，结论也成立。$\square$

可行性与最优解的唯一性须分别判定：$C$ 的满行秩可以保证对任意 $d$ 都可行，但不保证最优解唯一；唯一性要求数据映射在可行方向空间 $\ker C$ 上的限制为单射。

## 64.2 变分最优性与 KKT 方程

将目标函数记为 $\phi(x)=\frac12\|Ax-b\|_W^2$，展开得
$$
\phi(x+v)-\phi(x)
=v^\mathsf TA^\mathsf TW(Ax-b)+\frac12v^\mathsf TA^\mathsf TWA v.
\tag{64.2}
$$
对于可行点 $x$ 而言，点 $x+v$ 可行，当且仅当 $v\in\ker C$。故可行变分方向恰为约束矩阵的核。

**定理 64.2（最优性判据）。** 给定可行点 $x$，以下条件等价：

1. $x$ 是 (64.1) 的最优解；
2. $v^\mathsf TA^\mathsf TW(Ax-b)=0$ 对每个 $v\in\ker C$ 成立；
3. 存在 $\lambda\in\mathbb R^q$，满足
$$
A^\mathsf TWA x+C^\mathsf T\lambda=A^\mathsf TWb,\qquad Cx=d .
\tag{64.3}
$$

**证明。** 若 $x$ 最优，对任意 $v\in\ker C$ 与任意实数 $t$，$x+tv$ 可行。由 (64.2)，目标差为
$$
t v^\mathsf TA^\mathsf TW(Ax-b)+\frac{t^2}{2}\|Av\|_W^2.
$$
若一次项系数非零，取绝对值充分小且与该系数异号的 $t$，则目标差为负，与最优性矛盾。因此一次项必须为零。反之，若第二项条件成立，则任意可行变分 $v$ 在 (64.2) 中对应的目标差为非负二次项，故 $x$ 最优。

从第二项到第三项，令 $g=A^\mathsf TW(Ax-b)$，条件恰为 $g\in(\ker C)^\perp$。由有限维基本线性代数，$(\ker C)^\perp=\operatorname{ran}C^\mathsf T$：一方面任意 $C^\mathsf T\mu$ 与核中向量正交，另一方面二者的维数均为 $\operatorname{rank}C$，所以相等。故存在 $\lambda$ 使 $g=-C^\mathsf T\lambda$，这就是第一条乘子方程，另一式为可行条件。反之，若存在该乘子，则任意 $v\in\ker C$ 有 $v^\mathsf Tg=-v^\mathsf TC^\mathsf T\lambda=0$，得第二项。$\square$

令 $H=A^\mathsf TWA,\ h=A^\mathsf TWb$，则两条方程可写成一个对称块矩阵系统
$$
\begin{pmatrix}
H&C^\mathsf T\\
C&0
\end{pmatrix}
\begin{pmatrix}x\\\lambda\end{pmatrix}
=
\begin{pmatrix}h\\d\end{pmatrix}.
\tag{64.4}
$$
这是等式约束最小二乘的 KKT（Karush–Kuhn–Tucker）方程组。此处不要求 $H$ 可逆，且所得条件为全局最优性的充要条件，因为目标的二次项半正定，约束是仿射方程。

## 64.3 KKT 矩阵的可逆性

**定理 64.3（KKT 块矩阵的可逆判据）。** 设 $W$ 正定，$H=A^\mathsf TWA$，以及
$$
K=\begin{pmatrix}H&C^\mathsf T\\C&0\end{pmatrix}.
$$
则 $K$ 可逆当且仅当

- $C$ 满行秩；
- $\ker A\cap\ker C=\{0\}$。

**证明。** 若 $K$ 可逆而 $C$ 不满行秩，则存在非零向量 $\mu\in\ker C^\mathsf T$，于是 $K(0,\mu)^\mathsf T=0$，矛盾。若存在非零 $v\in\ker A\cap\ker C$，则 $Hv=0$、$Cv=0$，所以 $K(v,0)^\mathsf T=0$，同样矛盾。必要性成立。

反过来假设两个条件均成立。若 $K(v,\mu)^\mathsf T=0$，则 $Hv+C^\mathsf T\mu=0$ 与 $Cv=0$。将第一式左乘 $v^\mathsf T$，有
$$
0=v^\mathsf THv+(Cv)^\mathsf T\mu
=v^\mathsf THv=\|Av\|_W^2.
$$
由 $W$ 正定得 $Av=0$。结合 $Cv=0$ 与假设知 $v=0$。再由第一式得 $C^\mathsf T\mu=0$，由满行秩条件得 $\mu=0$。所以方阵 $K$ 的核为零，故可逆。$\square$

块系统的可逆性关系到参数与乘子的唯一性。只要问题可行，最优参数的唯一性单独由 $\ker A\cap\ker C=\{0\}$ 决定。如果 $C$ 不满行秩，约束等式线性相关，即使最优参数唯一，乘子也未必唯一：对于一个已知最优参数 $x$，所有满足第一乘子方程的乘子构成 $\lambda_0+\ker C^\mathsf T$；因此只有 $C$ 满行秩才能确保给定 $x$ 时的乘子唯一。

**例 64.4（Hessian 奇异但 KKT 矩阵可逆）。** 令 $A=(1\ \ 0)$、$C=(0\ \ 1)$、$W=(1)$。则 $\ker A=\operatorname{span}(e_2)$、$\ker C=\operatorname{span}(e_1)$，交为零，且 $C$ 满行秩。虽然 $H=\operatorname{diag}(1,0)$ 奇异，KKT 块矩阵仍可逆。等式约束固定了数据映射核空间中的第二坐标，所以参数唯一性并不要求全空间的 $H$ 正定。

## 64.4 正定情形的 Schur 补求解

假设进一步 $A$ 满列秩，所以 $H=A^\mathsf TWA$ 正定，并假设 $C$ 满行秩。无约束最优解为 $x_u=H^{-1}h$。从 KKT 第一式，
$$
x=x_u-H^{-1}C^\mathsf T\lambda.
$$
代入 $Cx=d$，得到
$$
(CH^{-1}C^\mathsf T)\lambda=Cx_u-d.
$$
矩阵 $S=CH^{-1}C^\mathsf T$ 正定：对任意非零 $\mu\in\mathbb R^q$，由满行秩得 $C^\mathsf T\mu\ne0$，而 $H^{-1}$ 正定，所以
$$
\mu^\mathsf TS\mu=(C^\mathsf T\mu)^\mathsf TH^{-1}(C^\mathsf T\mu)>0.
$$
故可逆，得到唯一解
$$
\lambda=S^{-1}(Cx_u-d),\qquad
x=x_u-H^{-1}C^\mathsf TS^{-1}(Cx_u-d). \tag{64.5}
$$
最优参数 $x$ 是无约束解 $x_u$ 在 $H$ 内积下到可行仿射空间的正交投影。确实，利用 $Hx_u=h$ 展开目标，
$$
\phi(x)=\phi(x_u)+\tfrac12(x-x_u)^\mathsf TH(x-x_u),
$$
故 (64.1) 等价于在 $Cx=d$ 上最小化 $H$ 度量下到 $x_u$ 的距离。修正项 $H^{-1}C^\mathsf T\lambda$ 与 $\ker C$ 在 $H$ 内积下正交，因为若 $Cv=0$，则 $v^\mathsf THH^{-1}C^\mathsf T\lambda=0$。因此该公式同时满足代数乘子判据与几何最短距离判据。

若 $H$ 奇异，(64.5) 中的 $H^{-1}$ 不存在，即使 KKT 系统仍可能可逆；应使用零空间法或直接求块矩阵系统，不能使用含该逆矩阵的公式。

## 64.5 零空间法与乘子法的计算实例

取 $A=I_2$、$W=I_2$、$b=(2,0)^\mathsf T$，约束为 $x_1+x_2=0$。零空间法令 $x=(t,-t)^\mathsf T$，目标
$$
\tfrac12((t-2)^2+t^2)
=t^2-2t+2=(t-1)^2+1,
$$
故最优参数为 $(1,-1)^\mathsf T$。KKT 方程为
$$
\begin{pmatrix}1&0&1\\0&1&1\\1&1&0\end{pmatrix}
\begin{pmatrix}x_1\\x_2\\\lambda\end{pmatrix}
=\begin{pmatrix}2\\0\\0\end{pmatrix}.
$$
由前两行得 $x_1=2-\lambda,x_2=-\lambda$，由约束得 $2-2\lambda=0$，故 $\lambda=1$，同样得到 $x=(1,-1)^\mathsf T$。零空间方法只需优化一个自由坐标；块线性系统同时包含参数、乘子及原约束。两种表示对应同一最优化问题，但求解所用变量和方程形式不同。

## 习题

<div data-mb-exercise="ch64-ex01">

**64.1** 令 $A=I_2,\ W=I_2,\ b=(3,1)^\mathsf T,\ C=(1\ \ 1),d=2$。先写出可行点的零空间参数化，再求唯一最优参数和目标函数最小值。

</div>

<div data-mb-exercise="ch64-ex02">

**64.2** 沿用上一题，用 KKT 方程组求参数和乘子，并通过定理 64.3 验证相应的三阶块矩阵可逆。

</div>

<div data-mb-exercise="ch64-ex03">

**64.3** 给 $A=(1\ \ 0\ \ 0)$、$W=(1)$、$b=2$、$C=(0\ \ 1\ \ 0)$、$d=3$。求全部最优参数、乘子，以及 $\ker A\cap\ker C$，据此说明 KKT 矩阵奇异的原因。

</div>

<div data-mb-exercise="ch64-ex04">

**64.4** 取 $A=I_2,\ W=I_2,\ b=(0,0)^\mathsf T$、$C=\begin{pmatrix}1&0\\2&0\end{pmatrix}$、$d=(1,2)^\mathsf T$。证明最优参数唯一，但乘子不唯一，并写出乘子的全部解。

</div>

<div data-mb-exercise="ch64-ex05">

**64.5** 令 $A=I_2,\ W=\operatorname{diag}(2,1)$、$b=(2,2)^\mathsf T$、$C=(1\ \ 1)$、$d=1$。用正定情形的 Schur 补公式求最优参数和乘子，并验证约束与第一乘子方程。

</div>
