# 第十七章　如何用一个半正定块保证椭球里的所有扰动

设定一个参数后，残差会随一整个椭球里的扰动变化。逐个测试扰动永远测不完，只试几条主轴也可能漏掉最坏方向。上一章的精确对偶给出一种更可靠的做法：不再搜索每个扰动，而是找一个非负乘子，使修正过的二次式在全空间非负。这个条件可以写成一个有限的半正定矩阵约束。

## 17.1 全空间非负与球形 S 引理

若 $M$ 是实对称矩阵，二次函数 $x^{\mathsf T}Mx+2b^{\mathsf T}x+\beta$ 在整个 $\mathbb R^n$ 非负，当且仅当
$$
\begin{pmatrix}M&b\\b^{\mathsf T}&\beta\end{pmatrix}\succeq0 .
\tag{17.1}
$$
充分性在该矩阵的二次型里取向量 $(x,1)$ 即得。必要性要核对最后坐标可为零：对 $(u,s)$ 且 $s\ne0$，将二次式在 $u/s$ 的值乘 $s^2$；对 $s=0$，由连续性得到非负。因此这个矩阵不是只在某个仿射截面上非负。

**定理 17.1（球形 S 引理）。** 对 $q(x)=x^{\mathsf T}Ax+2b^{\mathsf T}x+c$ 和 $r>0$，
$$
q(x)\ge0\quad\text{对所有 }\|x\|_2\le r
\quad\Longleftrightarrow\quad
\text{存在 }\lambda\ge0:\ {}
\begin{pmatrix}
A+\lambda I & b\\
b^{\mathsf T} & c-\lambda r^2
\end{pmatrix}\succeq0 .
\tag{17.2}
$$

**证明。** 若矩阵半正定，由式（17.1），$q(x)+\lambda(\|x\|_2^2-r^2)\ge0$ 在全空间成立。对球内点，附加项非正，故 $q(x)\ge0$。反向，若球内非负，则 $p(r)\ge0$。定理 16.3 给一个达成等号的乘子 $\lambda\ge0$，使得修正后二次式的下确界恰为 $p(r)$。因此修正后二次式处处非负，用式（17.1）得到证书。

球形版本不要求目标二次式凸；严格可行的点是球心，$r>0$ 不能默默丢掉。若 $r=0$，球只余一个点，半正定证书可能不能取到（见练习 17.4）。

## 17.2 先换坐标，再做鲁棒转换

设不确定变量集合为 $U=\{u_0+Lx:\|x\|_2\le1\}$，这里 $L$ 可以是长方矩阵，甚至秩不足。这种写法的含义是仿射像，不需要对 $L$ 求逆。若 $q(u)=u^{\mathsf T}Au+2b^{\mathsf T}u+c$，代入得到关于 $x$ 的三项数据
$$
A'=L^{\mathsf T}AL,\qquad b'=L^{\mathsf T}(Au_0+b),\qquad c'=q(u_0).
\tag{17.3}
$$
于是 $q(u)\ge0$ 对 $U$ 内全部 $u$ 成立，当且仅当式（17.2）对 $(A',b',c',1)$ 可行。虽然几何集合 $U$ 可能在环境空间里没有内点，参数球仍有严格内点；这不同于把半径误设为零。

同一转换也适用于最坏上界。若损失 $f(x)=x^{\mathsf T}Hx+2d^{\mathsf T}x+e$，则
$$
\sup_{\|x\|_2\le r}f(x)\le t
\quad\Longleftrightarrow\quad
\exists\lambda\ge0:\ {}
\begin{pmatrix}
\lambda I-H & -d\\
-d^{\mathsf T} & t-e-\lambda r^2
\end{pmatrix}\succeq0 .
\tag{17.4}
$$
这是把 $q$ 换成 $t-f$。若 $H,d,e$ 分别仿射依赖决策，增添一个乘子变量后的矩阵在决策和 $t,\lambda$ 中仿射。因而这样的约束可以作为线性矩阵不等式直接并入半正定规划。

## 17.3 残差平方不用真把参数平方

一个常见情形是给决策 $y$，使扰动引起的向量残差 $\|B(y)x+e(y)\|_2$ 都不超过阈值。即便 $B,e$ 都仿射依赖 $y$，直接展开平方也会在决策里产生二次项。

**定理 17.2（有仿射数据的鲁棒平方残差）。** 取 $r>0$，残差向量维数为 $m$，扰动 $x$ 的维数为 $n$。对每个决策 $y$，
$$
\|B(y)x+e(y)\|_2^2\le t\quad\text{对所有 }\|x\|_2\le r
$$
等价于存在 $\lambda\ge0$ 使
$$
\begin{pmatrix}
\lambda I_n & 0 & B(y)^{\mathsf T}\\
0 & t-\lambda r^2 & e(y)^{\mathsf T}\\
B(y) & e(y) & I_m
\end{pmatrix}\succeq0 .
\tag{17.5}
$$
因此当 $B,e$ 仿射时，矩阵确实在未知量中仿射。

**证明。** 固定 $y$，将 $t-\|B(y)x+e(y)\|_2^2$ 作为定理 17.1 的 $q$，得到
$$
\begin{pmatrix}\lambda I_n&0\\0&t-\lambda r^2\end{pmatrix}
-[B(y)\ \ e(y)]^{\mathsf T}[B(y)\ \ e(y)]\succeq0 .
$$
把式（17.5）的二次型作用在 $(x,s,v)$ 上，配方后得到 $\|v+B(y)x+e(y)s\|_2^2$ 加上上述差矩阵在 $(x,s)$ 上的二次型。若差矩阵半正定，式（17.5）成立；反之先选 $v=-B(y)x-e(y)s$，也就必得差矩阵半正定。这就是右下单位块的 Schur 补，所需结论不依赖差矩阵或 $B(y)$ 可逆。

这个转换的精确性来自**单个球约束**的对偶达成。如果不确定集合是多个二次不等式的交，给每个约束一个非负乘子仍给充分证书，却未必能认证每个真实成立的鲁棒不等式（见练习 17.5）。对更多椭球鲁棒模型的原始构造，见 [Ben-Tal–Nemirovski 1998](https://www2.isye.gatech.edu/~nemirovs/MOR_RCO_1998.pdf)。

## 习题

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 在单位球上考虑 $q(x)=-2x_1^2+x_2^2-2x_2+c$。求保证非负的最小 $c$，写出达到最小值时的矩阵证书，并说明乘子为何唯一。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 设 $U=\{(1,2)^{\mathsf T}+v(1,2)^{\mathsf T}:|v|\le1\}$，$q(u)=u_1^2-u_2^2+c$。这个不确定集合在平面中没有内点，仍用式（17.3）求最小 $c$ 及证书。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 求 $\sup_{\|x\|_2\le r}|a^{\mathsf T}x+b|^2$，其中 $r>0$。当 $a\ne0$ 时，为达到的最坏上界找一个证书乘子；另说明 $a=0$ 的情形。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 把式（17.2）的半径改成零，取一维 $q(x)=2x$。说明非负断言为什么成立，却找不到半正定证书。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 证明 $q(x)=1+x_1x_2+x_2x_3+x_3x_1$ 在 $[-1,1]^3$ 非负，却不存在三个 $\lambda_i\ge0$ 使 $q(x)+\sum_i\lambda_i(x_i^2-1)$ 在全空间非负。提示：考虑顶点，并用坐标置换平均乘子。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
