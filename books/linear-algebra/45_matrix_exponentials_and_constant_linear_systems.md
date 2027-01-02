# 第四十五章　矩阵指数与常系数线性微分方程

标量指数可由幂级数定义，并用于求解微分方程 $u'=au$。相应的矩阵幂级数同样绝对收敛，当矩阵彼此交换时，指数加法律成立；不交换时该恒等式一般不成立。本章证明矩阵指数的收敛性、微分公式、相似变换公式与交换指数加法律，研究 Jordan 块的显式指数及指数的谱与行列式，最后推导常系数线性微分方程的初值解和变参数公式。

## 45.1 矩阵幂级数的绝对收敛

固定 $A\in\mathbb C^{n\times n}$，其中 $n\ge1$。实矩阵可视为复矩阵的特殊情形；若 $A$ 元素均实，则实参数下矩阵指数仍为实矩阵。采用第四十四章任意一个诱导矩阵范数 $\|\cdot\|$，它满足次乘性及 $\|I_n\|=1$。

**定义 45.1（矩阵指数）。** 定义
$$
e^A=\exp(A)=\sum_{k=0}^{\infty}\frac{A^k}{k!},
\qquad A^0=I_n.
$$

**命题 45.2（矩阵指数的收敛性与微分公式）。** 上述级数在有限维矩阵空间中绝对收敛，并且 $\|\exp(A)\|\le e^{\|A\|}$。对实参数 $t$，$\exp(tA)$ 由关于 $t$ 在任意有界闭区间上一致收敛的级数定义，其导数为
$$
\frac{d}{dt}e^{tA}=Ae^{tA}=e^{tA}A .
$$

**证明。** 由次乘性，
$$
\sum_{k\ge0}\left\|\frac{A^k}{k!}\right\|
\le\sum_{k\ge0}\frac{\|A\|^k}{k!}=e^{\|A\|}<\infty.
$$
矩阵空间有限维且完备，故级数收敛，并有范数上界。固定 $T>0$，对 $|t|\le T$ 将 $\|A\|$ 换成 $T\|A\|$，由 Weierstrass 判别法得一致收敛。逐项导数满足
$$
\left\|\frac{k t^{k-1} A^k}{k!}\right\|
\le \|A\|\frac{(T\|A\|)^{k-1}}{(k-1)!}\qquad (k\ge1).
$$
因此导数级数也在 $[-T,T]$ 一致收敛，故可逐项求导；更换求和指标 $j=k-1$ 得 $\sum_{j\ge0}t^jA^{j+1}/j!=Ae^{tA}=e^{tA}A$。$T$ 任意，导数公式对所有实 $t$ 成立。$\square$

任意可逆矩阵 $S$ 满足 $(S^{-1}AS)^k=S^{-1}A^kS$，并且左乘或右乘固定矩阵均为连续线性映射，所以逐项取极限得到相似变换公式
$$
e^{S^{-1}AS}=S^{-1}e^AS.
$$
同理对分块对角矩阵，矩阵指数可逐块计算。对实矩阵或复矩阵都可以这样计算。

## 45.2 交换矩阵的指数加法律

**定理 45.3（交换矩阵的指数加法律）。** 若矩阵 $A,B$ 同阶且满足 $AB=BA$，则
$$
e^{A+B}=e^Ae^B=e^Be^A.
$$

**证明。** 因两矩阵交换，二项式定理成立：
$$
(A+B)^k=\sum_{j=0}^k\binom{k}{j}A^jB^{k-j}.
$$
另一方面，指数级数乘积绝对收敛，因为
$$
\sum_{j,\ell\ge0}\frac{\|A^jB^\ell\|}{j!\,\ell!}
\le e^{\|A\|}e^{\|B\|}<\infty.
$$
因此按总幂次 $k=j+\ell$ 重排级数不改变其和，得
$$
e^Ae^B=\sum_{k\ge0}\frac1{k!}
\sum_{j=0}^k\binom{k}{j}A^jB^{k-j}
=e^{A+B}.
$$
交换 $A,B$ 的位置即得另一等式。$\square$

矩阵不交换时，指数乘积亦有定义，但上述二项式恒等式一般不成立。例如
$$
A=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
B=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$
两个矩阵的平方均为零，所以 $e^A=I+A,e^B=I+B$。于是
$$
e^Ae^B=\begin{pmatrix}2&1\\1&1\end{pmatrix}.
$$
然而 $A+B$ 的平方为 $I$，将级数按偶次项与奇次项分组得
$$
e^{A+B}=\cosh(1)I+\sinh(1)(A+B)
=\begin{pmatrix}\cosh(1)&\sinh(1)\\\sinh(1)&\cosh(1)\end{pmatrix}.
$$
该矩阵的两个对角元相等，而指数乘积的两个对角元不同。故一般不能将 $e^{A+B}$ 分解为 $e^Ae^B$。

同一个矩阵的不同标量倍数均交换，所以 $e^{(s+t)A}=e^{sA}e^{tA}$。尤其取 $t=-s$，由 $e^0=I_n$ 得 $e^{sA}$ 均可逆，逆为 $e^{-sA}$。原矩阵 $A$ 的可逆性并非矩阵指数可逆的前提。

## 45.3 Jordan 块的指数及谱映射

设 $N$ 为某个幂零矩阵，满足 $N^m=0$（$m\ge1$）。则
$$
e^{tN}=\sum_{k=0}^{m-1}\frac{t^kN^k}{k!}.
$$
其中全部较高次项恰为零，故该有限和是精确等式。

**命题 45.4（Jordan 块指数）。** 若 $J_m(\lambda)=\lambda I_m+N_m$ 是 $m$ 阶 Jordan 块（$N_m$ 的第一超对角线元素为一，其余元素为零），则
$$
e^{tJ_m(\lambda)}
=e^{t\lambda}\sum_{k=0}^{m-1}\frac{t^k N_m^k}{k!}. \tag{45.1}
$$
其矩阵元素为
$$
(e^{tJ_m(\lambda)})_{ij}=
\begin{cases}
e^{t\lambda}\,\dfrac{t^{j-i}}{(j-i)!},&1\le i\le j\le m,\\
0,&1\le j<i\le m.
\end{cases}
$$

**证明。** $\lambda I_m$ 与 $N_m$ 交换，由定理 45.3 得 $e^{tJ_m(\lambda)}=e^{t\lambda I_m}e^{tN_m}$。第一个因子为 $e^{t\lambda}I_m$，第二个因子由幂零性表示为上述有限和。$N_m^k$ 在第 $k$ 条超对角线的元素为一，其余元素为零（$k=0$ 表示主对角线），代入有限和即得逐元素公式。$\square$

因此若 $A=SJS^{-1}$ 为 Jordan 分解，可逐块计算并由相似关系得到 $e^{tA}=Se^{tJ}S^{-1}$。该公式表明非平凡 Jordan 块对应指数解中可能出现的多项式因子 $t,t^2,\ldots$：只有可对角化时，所有 Jordan 块均为一阶，全部块指数均无正次数多项式项。

**推论 45.5（谱与行列式）。** 若 $\lambda_1,\ldots,\lambda_n$ 是 $A$ 的全部特征值（按代数重数计），则 $e^A$ 的全部特征值按重数正是 $e^{\lambda_1},\ldots,e^{\lambda_n}$，且
$$
\det(e^A)=e^{\operatorname{tr}A}.
$$

**证明。** 每个 Jordan 块的指数仍上三角，对角元全为对应于该块特征值的 $e^\lambda$，故各块的对角元构成指数矩阵的全部特征值（即使不同 $\lambda$ 有相同的指数，仍根据各块的阶数计代数重数）。相似变换保持谱与行列式。因此 $\det(e^A)=\prod_{i=1}^n e^{\lambda_i}=e^{\sum_i\lambda_i}=e^{\operatorname{tr}A}$。$\square$

特别地，固定实矩阵 $A$ 时，$\det(e^A)=e^{\operatorname{tr}A}>0$。这会成为下一章判断某些实矩阵不存在实对数的一个必要条件。

## 45.4 常系数线性方程的初值解

设 $t$ 为实变量，固定矩阵 $A\in\mathbb F^{n\times n}$（$\mathbb F=\mathbb R$ 或 $\mathbb C$）以及初值 $x_0\in\mathbb F^n$。考察线性常微分方程
$$
x'(t)=Ax(t),\qquad x(0)=x_0.
$$

**定理 45.6（矩阵指数初值公式）。** 上述方程在全实轴上的唯一可微解为 $x(t)=e^{tA}x_0$。若右端再含一个连续已知函数 $b(t)$，即 $x'=Ax+b(t)$，则唯一解为
$$
x(t)=e^{tA}x_0+\int_0^t e^{(t-s)A}b(s)\,ds. \tag{45.2}
$$
积分按向量各坐标定义，对 $t<0$ 使用有向积分。

**证明。** 命题 45.2 表明 $e^{tA}x_0$ 的导数为 $Ae^{tA}x_0$，且 $e^0=I$，故满足微分方程及初值。若 $x$ 是任一解，考虑 $y(t)=e^{-tA}x(t)$。利用乘积求导公式和 $A$ 与 $e^{-tA}$ 的交换性，得到
$$
y'(t)=-Ae^{-tA}x(t)+e^{-tA}Ax(t)=0.
$$
因此 $y(t)$ 恒为 $y(0)=x_0$，左乘 $e^{tA}$ 即得唯一解。对非齐次方程，同样计算 $y'(t)=e^{-tA}b(t)$，由微积分基本定理得 $y(t)=x_0+\int_0^t e^{-sA}b(s)\,ds$；左乘 $e^{tA}$，使用同一矩阵的各标量倍数间的指数加法律，得到 (45.2)。反之，对所得公式求导即可验证原微分方程及初值条件。$\square$

**例 45.7（二阶 Jordan 块的线性方程初值解）。** 对 $A=\begin{pmatrix}2&1\\0&2\end{pmatrix}$，可由 (45.1) 直接算得
$$
e^{tA}=e^{2t}\begin{pmatrix}1&t\\0&1\end{pmatrix}.
$$
初值 $(0,1)^\mathsf T$ 的解为 $(te^{2t},e^{2t})^\mathsf T$。第一分量中的多项式因子 $t$ 来自非平凡 Jordan 块，仅有特征值 $2$ 并不意味着各解分量均为 $e^{2t}$ 的常数倍。

## 习题

<div data-mb-exercise="ch45-ex01">

**45.1** 设 $A=\operatorname{diag}(2,-1)$，求 $e^{tA}$、$e^{-tA}$ 与 $\det(e^{tA})$，检验指数矩阵的逆关系及行列式公式。

</div>

<div data-mb-exercise="ch45-ex02">

**45.2** 取 $A=\begin{pmatrix}0&1\\0&0\end{pmatrix}$、$B=2A$。分别求 $e^{A+B}$ 和 $e^Ae^B$，并说明为何交换性及幂零性使本题可以直接核对。

</div>

<div data-mb-exercise="ch45-ex03">

**45.3** 对三阶 Jordan 块 $J_3(1)$，计算 $e^{tJ_3(1)}$ 的全部矩阵元，求其行列式；将初值向量取 $(0,0,1)^\mathsf T$ 时写出齐次方程解。

</div>

<div data-mb-exercise="ch45-ex04">

**45.4** 令 $A=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，用 $A^2=-I_2$ 按偶、奇次幂分别求和，计算 $e^{tA}$，并验证它为实正交矩阵。

</div>

<div data-mb-exercise="ch45-ex05">

**45.5** 对 $A=\begin{pmatrix}0&1\\0&0\end{pmatrix}$、常数右端 $b=(0,1)^\mathsf T$ 与初值 $x_0=0$，按式 (45.2) 求 $x(t)$，再直接代回非齐次方程核对。

</div>
