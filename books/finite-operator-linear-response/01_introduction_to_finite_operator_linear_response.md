# 第一章　矩阵不交换时怎样对 Gibbs 算符求导

考虑一个只有两个能级的系统。温度固定时，如果外加参数只改变两个能级的能量，那么先算各自的指数权重，再除以权重总和，就得到两个占据概率。要问这些概率怎样变化，用标量的求导规则就够了。现在换一种微扰：它把第一个能量基向量送到第二个方向，也把第二个送到第一个方向，却不改动 Hamiltonian 在原基底中的两个对角元。权重总和还能在一阶反映这次改动吗？如果某个测量恰好能读出两个方向之间的混合，它的平均值又会不会变？这两个问题的答案可以不同。要看清区别，得先求指数算符本身的导数，再决定什么时候取迹、什么时候除以权重总和。

## 1.1 标量的求导规则哪里出了问题

把放进指数的矩阵写成 $A+tB$。对每个正整数 $n$，记 $\mathcal H_n$ 为全体 $n$ 阶复自伴矩阵，即满足 $X^*=X$ 的矩阵，其中 $X^*$ 是共轭转置。取 $A,B\in\mathcal H_n$，参数 $t$ 只取实数，于是 $A+tB$ 始终自伴。

**定义 1.1（矩阵指数）。** 对任意正整数 $n$ 和 $X\in\mathcal H_n$，定义
$$
e^X=\sum_{k=0}^{\infty}\frac{X^k}{k!},\qquad X^0=I_n,
$$
其中 $I_n$ 是 $n$ 阶单位矩阵。

这里用矩阵乘法取幂，不是对每个矩阵元分别取指数。取欧氏长度诱导的算子范数 $\|X\|=\sup_{\|v\|_2=1}\|Xv\|_2$。把两个矩阵依次作用到向量上，得到 $\|XY\|\le \|X\|\|Y\|$。因此，只要 $\|X\|\le R$，各项范数就由 $R^k/k!$ 控制。标量级数 $\sum_{k=0}^{\infty}R^k/k!$ 收敛，所以矩阵级数绝对收敛，而且截断到第 $N$ 项的误差统一不超过 $\sum_{k>N}R^k/k!$。这个界不依赖于具体的 $X$。部分和都是自伴矩阵，所以极限也是自伴矩阵。

若照搬标量规则，很容易猜测 $e^{A+tB}$ 在 $t=0$ 处的导数是 $e^AB$。但只展开到二次幂，就已经碰到麻烦：
$$
(A+tB)^2=A^2+t(AB+BA)+t^2B^2.
$$
把括号里的线性项写成 $2AB$，就等于把 $BA$ 换成了 $AB$。更高次的幂中，唯一一个 $B$ 也可以出现在不同位置。我们要找的是一个矩阵 $D$，使 $e^{A+tB}-e^A-tD$ 的范数除以 $|t|$ 后趋于零；不同位置的贡献都要算进这个 $D$。

## 1.2 把微扰夹在两段指数之间

**命题 1.2（Duhamel 导数）。** 设 $n\ge 1$ 为整数，$A,B\in\mathcal H_n$。令 $K(t)=e^{A+tB}$，$t\in\mathbb R$。则 $K$ 在每个实数 $t$ 处按算子范数可导，且
$$
K'(t)=L_{A+tB}(B),\qquad
L_A(B)=\int_0^1 e^{(1-s)A}B e^{sA}\,ds .
$$
积分逐矩阵元计算，所得 $L_A(B)$ 属于 $\mathcal H_n$。

**证明。** 先只改变一个固定矩阵 $X\in\mathcal H_n$ 前的标量 $u$。在 $|u|\le R$（$R>0$）上，令 $M=1+\|X\|$。定义 1.1 中第 $k\ge 1$ 项 $u^kX^k/k!$ 的导数，其范数至多为 $M(RM)^{k-1}/(k-1)!$。这些界可求和，所以导数级数一致收敛；原级数也由定义 1.1 后的尾项估计一致收敛。对有限部分和应用微积分基本定理，把它在 $u$ 和 $0$ 处的差写成导数的积分。两边取极限后，导数级数的和仍是连续函数。再用微积分基本定理，并把求和指标移一位，得到
$$
\frac{d}{du}e^{uX}=Xe^{uX}=e^{uX}X.
$$

现在固定一个非零实数 $h$。为了比较 $e^{A+hB}$ 与 $e^A$，构造一个乘积，让它在两个端点分别等于这两个矩阵：
$$
F_h(s)=e^{(1-s)(A+hB)}e^{sA},\qquad 0\le s\le 1.
$$
此时 $h$ 不动，两个指数里变化的都只是标量倍数。由刚得到的求导式和乘积法则，
$$
\begin{aligned}
F_h'(s)
&=-e^{(1-s)(A+hB)}(A+hB)e^{sA}
  +e^{(1-s)(A+hB)}A e^{sA}\\
&=-h\,e^{(1-s)(A+hB)}B e^{sA}.
\end{aligned}
$$
两项中的 $A$ 能抵消，是因为它们本来就在相同的位置。这里没有让任何矩阵穿过另一个矩阵的指数。由 $F_h(0)=K(h)$、$F_h(1)=K(0)$，积分给出
$$
\frac{K(h)-K(0)}{h}
=\int_0^1 e^{(1-s)(A+hB)}B e^{sA}\,ds.
$$

当 $|h|\le 1$ 时，左边那段指数中的矩阵范数不超过 $\|A\|+\|B\|$，所以可用同一个尾项界覆盖所有 $s\in[0,1]$ 和这些 $h$。固定截断阶数后，部分和与其在 $h=0$ 处的差只含 $h$ 的正次幂，系数是 $s$ 的多项式，在 $[0,1]$ 上有界。因此，先用统一尾项界截断，再令 $h\to0$，可知 $e^{(1-s)(A+hB)}$ 对 $s$ 一致趋于 $e^{(1-s)A}$。右侧因子 $B e^{sA}$ 的范数不超过 $\|B\|e^{\|A\|}$，故整个被积函数也一致收敛。积分之差的范数不超过被积函数之差的最大范数，于是差商趋于 $L_A(B)$。实参数下的差商是自伴矩阵，其极限仍自伴。最后，把基点 $A$ 换成仍属 $\mathcal H_n$ 的 $A+tB$，就得到任意 $t$ 处的公式。

## 1.3 在特征基里看清哪一项不能挪动

下面用到有限维谱定理的自伴版本：每个复自伴矩阵都有一组标准正交特征基，且特征值都是实数。若 $A$ 在这组基里对角元为 $a_i$，则 $A^k$ 的对角元为 $a_i^k$，所以定义 1.1 给出的 $e^A$ 的对角元为 $e^{a_i}$。选这组基是为了简化 $A$，并不预先假定 $B$ 也对角。

**命题 1.3（矩阵元的差商）。** 设 $n\ge 1$ 为整数，$A,B\in\mathcal H_n$。在 $A$ 的任一组标准正交特征基中，写 $A=\operatorname{diag}(a_1,\ldots,a_n)$，$B=(b_{ij})$。则对所有 $1\le i,j\le n$，
$$
[L_A(B)]_{ij}=m(a_i,a_j)b_{ij},\qquad
m(x,y)=
\begin{cases}
\dfrac{e^x-e^y}{x-y},&x\ne y,\\[5pt]
e^x,&x=y.
\end{cases}
$$
对任意实数 $x,y$，系数 $m(x,y)$ 对称且严格为正。

**证明。** 由命题 1.2，取被积矩阵的第 $(i,j)$ 项。左边的对角指数乘第 $i$ 行，右边的对角指数乘第 $j$ 列，所以这一项是 $e^{(1-s)a_i+s a_j}b_{ij}$。若 $a_i=a_j$，指数因子恒为 $e^{a_i}$；若二者不同，其积分为
$$
e^{a_i}\int_0^1 e^{s(a_j-a_i)}\,ds
=e^{a_i}\frac{e^{a_j-a_i}-1}{a_j-a_i}.
$$
这就是所写的差商。对称性可从差商读出，严格为正则是因为指数因子在整个积分区间上为正。

相等分支不只用于 $i=j$：只要两个方向的特征值相同，即使 $i\ne j$ 也用这一支。又因为 $AB-BA$ 的第 $(i,j)$ 项是 $(a_i-a_j)b_{ij}$，所以若 $AB=BA$，只有 $a_i=a_j$ 的位置可以有非零的 $b_{ij}$。在这些位置，命题 1.3 的结果与左乘或右乘 $e^A$ 一致，故此时 $L_A(B)=e^AB=Be^A$。

**例题 1.4（把 $B$ 移出去会怎样）。** 取 $A=\operatorname{diag}(0,\log 2)$，$B=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，其中 $\log$ 为自然对数。比较 $L_A(B)$、$e^AB$ 和 $Be^A$。

**解。** 由命题 1.3，两个非对角元都乘上 $(2-1)/\log 2$，而两个对角元仍为零。因此
$$
L_A(B)=\frac{1}{\log 2}\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
e^AB=\begin{pmatrix}0&1\\2&0\end{pmatrix},\qquad
Be^A=\begin{pmatrix}0&2\\1&0\end{pmatrix}.
$$
后两个矩阵的非对角元都不相等，所以都不是导数。但三个矩阵的迹都是零。这个反例留下了一个线索：在算符层面错误的替换，取迹后未必看得出来。

## 1.4 取迹与归一化是两步

对同阶方阵 $P,Q$，把 $\operatorname{Tr}$ 定为对角元之和，不除以矩阵阶数。由
$$
\operatorname{Tr}(PQ)=\sum_{i,j}P_{ij}Q_{ji}=\operatorname{Tr}(QP)
$$
可知，迹允许把一个乘积的首因子移到末尾，也允许把末因子移到开头。这是循环移动，不是允许任意交换两个相邻因子。

**定义 1.5（Gibbs 态与静态线性系数）。** 设 $n\ge1$ 为整数，$A,B\in\mathcal H_n$，$t\in\mathbb R$。定义未归一化的 Gibbs 算符 $K(t)$、配分函数 $Z(t)$ 和归一化的 Gibbs 态 $\rho(t)$：
$$
K(t)=e^{A+tB},\qquad Z(t)=\operatorname{Tr}K(t),\qquad
\rho(t)=\frac{K(t)}{Z(t)}.
$$
在 $A+tB$ 的特征基里，$K(t)$ 的对角元是正实数，因此 $v^*K(t)v>0$ 对每个非零向量 $v$ 成立。特别地，$K(t)$ 在任一标准正交基中的对角元都为正，所以 $Z(t)>0$，且 $\operatorname{Tr}\rho(t)=1$。

对固定的测量矩阵 $C\in\mathcal H_n$，记 $\langle C\rangle_t=\operatorname{Tr}(C\rho(t))$。这个数是实数：取复共轭后得到 $\operatorname{Tr}(\rho(t)C)$，再用迹的循环性即可。若 $\langle C\rangle_t$ 在 $t=0$ 可导，称其导数 $\chi_C$ 为静态线性系数，即平均值变化中乘在 $t$ 前的一阶系数。

**命题 1.6（取迹后的导数与归一化后的导数）。** 设 $n\ge1$ 为整数，$A,B,C\in\mathcal H_n$，$C$ 与实参数 $t$ 无关。对定义 1.5 中的量，在 $t=0$ 处有
$$
Z'(0)=\operatorname{Tr}(Be^A),\qquad
\rho'(0)=\frac{L_A(B)}{Z(0)}-\langle B\rangle_0\,\rho(0),
\qquad \operatorname{Tr}\rho'(0)=0.
$$
静态线性系数存在，且
$$
\chi_C=\frac{\operatorname{Tr}(C L_A(B))}{Z(0)}
       -\langle C\rangle_0\langle B\rangle_0 .
$$

**证明。** 迹是有限和，可以通过命题 1.2 中的导数极限和积分。由本节开头的迹循环性，
$$
\operatorname{Tr}\!\left(e^{(1-s)A}B e^{sA}\right)
=\operatorname{Tr}\!\left(B e^{sA}e^{(1-s)A}\right)
=\operatorname{Tr}(Be^A).
$$
最后一步只合并了两个由同一个 $A$ 生成的指数；在 $A$ 的特征基里，对每个对角元有 $e^{s a_i}e^{(1-s)a_i}=e^{a_i}$。积分区间长度为 $1$，于是得到 $Z'(0)$。

因为 $Z(0)>0$，对 $K(t)/Z(t)$ 使用商法则，得到
$$
\rho'(0)=\frac{K'(0)}{Z(0)}-\rho(0)\frac{Z'(0)}{Z(0)}.
$$
代入命题 1.2 的 $K'(0)$ 以及刚算出的 $Z'(0)$，注意 $Z'(0)/Z(0)=\langle B\rangle_0$，即得所述公式。对 $\operatorname{Tr}\rho(t)=1$ 求导，得到 $\operatorname{Tr}\rho'(0)=0$；对 $\operatorname{Tr}(C\rho(t))$ 求导并代入 $\rho'(0)$，得到 $\chi_C$。

因此，取迹能让两段指数相邻，却不能把这个结论搬回算符等式里。即使仍在迹内，只要多了一个测量矩阵 $C$，也得重新检查：将 $\operatorname{Tr}(C e^{(1-s)A}B e^{sA})$ 循环改写为 $\operatorname{Tr}(e^{sA}C e^{(1-s)A}B)$，两段指数之间现在隔着 $C$，一般不能直接合并。

**例题 1.7（整体平移可以被归一化完全消去）。** 设 $n\ge1$ 为整数，$A\in\mathcal H_n$，$b\in\mathbb R$，取 $B=bI_n$。比较定义 1.5 的 $K(t)$ 与 $\rho(t)$ 对 $t$ 的依赖。

**解。** 在 $A$ 的特征基里，每个指数权重都变成 $e^{a_i+tb}=e^{tb}e^{a_i}$。因此 $K(t)=e^{tb}e^A$，$Z(t)=e^{tb}Z(0)$，而 $\rho(t)=\rho(0)$。若 $b\ne 0$，未归一化导数 $K'(0)=b e^A$ 非零，归一化导数却为零。这时商法则中的第二项恰好消去第一项。

## 1.5 二能级：配分函数不动，平均值会动

**例题 1.8（非对角微扰的静态线性系数）。** 固定逆温 $\beta>0$。设能级差 $\Delta\ge0$，外加参数 $h\in\mathbb R$，取
$$
H(h)=\begin{pmatrix}0&0\\0&\Delta\end{pmatrix}-hX,
\qquad X=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
由 $K(h)=e^{-\beta H(h)}$ 按定义 1.5 形成 $Z(h)$ 和 $\rho(h)$。求 $h=0$ 处的 $K'(0)$、$Z'(0)$、$\rho'(0)$ 以及测量 $X$ 的静态线性系数 $\chi_X$，并核对能级重合的情形。

**解。** 微扰在 $H(h)$ 中带负号，所以指数里的矩阵是 $A+hB$，其中 $A=\operatorname{diag}(0,-\beta\Delta)$，$B=\beta X$。若 $\Delta>0$，记 $q=e^{-\beta\Delta}$，则
$$
K(0)=\begin{pmatrix}1&0\\0&q\end{pmatrix},\qquad Z(0)=1+q.
$$
由命题 1.3，两个非对角元所乘的差商都是 $(1-q)/(\beta\Delta)$，而 $B$ 的两个对角元为零。因此
$$
K'(0)=\frac{1-q}{\Delta}X,\qquad Z'(0)=0.
$$
本例中归一化的修正项为零，但仍要除以 $Z(0)$。由命题 1.6，
$$
\rho'(0)=\frac{1-q}{\Delta(1+q)}X,\qquad
\chi_X=\operatorname{Tr}\!\left(X\rho'(0)\right)
      =\frac{2(1-q)}{\Delta(1+q)}.
$$
最后一步用到 $X^2=I_2$，故 $\operatorname{Tr}(X^2)=2$。未扰动时 $\rho(0)$ 是对角矩阵，$\langle X\rangle_0=0$；上式给出的正系数就是它离开零值时的斜率。

若 $\Delta=0$，则 $A=0$，命题 1.3 给出 $m(0,0)=1$。此时 $K'(0)=\beta X$，$Z(0)=2$，$Z'(0)=0$，所以 $\rho'(0)=\beta X/2$，$\chi_X=\beta$。这与 $\Delta\downarrow0$ 时的极限相符，因为 $(1-e^{-\beta\Delta})/\Delta\to\beta$，而 $1+e^{-\beta\Delta}\to2$。

在所选的基底里，$Z'(0)=0$ 只记录了对角权重的总和没有一阶变化。事实上，本例的两个对角元都没有一阶变化，改动全在非对角元中。只测这个基底下的对角量便读不到它，而 $X$ 恰好读出这部分变化。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 取
$$
A=\operatorname{diag}(\log 2,0),\qquad
B=\begin{pmatrix}3&\mathrm{i}\\-\mathrm{i}&0\end{pmatrix},\qquad
C=\begin{pmatrix}0&\mathrm{i}\\-\mathrm{i}&0\end{pmatrix}.
$$
按定义 1.5 计算 $K'(0)$、$Z'(0)$、$\rho'(0)$ 和 $\chi_C$。核对归一化后的导数是否无迹。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 设 $n\ge1$ 为整数，$A,B\in\mathcal H_n$。证明 $L_A(B)=e^AB$ 当且仅当 $AB=BA$。当 $A$ 有重特征值时，这个条件是否要求 $B$ 在任一组 $A$ 的标准正交特征基中都对角？

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 设 $n\ge1$ 为整数，$A,B,C\in\mathcal H_n$，且 $AC=CA$，不假设 $AB=BA$。证明
$$
\chi_C=\operatorname{Tr}(\rho(0)CB)-\langle C\rangle_0\langle B\rangle_0.
$$
再选取一组使 $A,C$ 同时对角的标准正交基，设它们的对角元分别为 $a_i,c_i$，$B$ 的对角元为 $b_i$。用 $p_i=e^{a_i}/\sum_j e^{a_j}$ 写出上式，说明为何此时不必知道 $B$ 的非对角元。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 设 $n\ge1$ 为整数，$A,B\in\mathcal H_n$。证明定义 1.5 的 $\rho'(0)$ 为零矩阵，当且仅当 $B=bI_n$ 对某个 $b\in\mathbb R$ 成立。说明 $n=1$ 的情形如何包含在结论中。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 设 $n\ge1$ 为整数，$A,B\in\mathcal H_n$。用同一个 $B$ 作为 $A+tB$ 中的微扰方向和测量矩阵。证明 $\chi_B\ge0$，且等号成立当且仅当 $B$ 是实标量矩阵。提示：在 $A$ 的特征基中，把对角项和非对角项分开。

</div>
