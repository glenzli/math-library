# 第三十章　把一面完整的旗子扫过去，下降方向为什么是排列的逆序

Grassmann 流形只选一个固定维数的子空间。完整旗则连续选一条线、一个平面，直到整张空间。用同一种迹函数去扫它，临界位置不再是挑几个坐标，而是把所有坐标排成一个序列。相邻的两个方向可以互换；但每一对的顺序都可能给 Hessian 带来一个下降平面。

**先修。** [Grassmann 流形上的迹函数](24_real_grassmannian_trace_morse_hessian_and_indices.md)、Hermitian 矩阵的谱分解、Morse 胞腔与整数同调。

## 30.1　用不同的特征值给旗的各层编号

完整复旗 $\mathcal F_n$ 是所有子空间链

$$
0=F_0\subset F_1\subset\cdots\subset F_n=\mathbb C^n,\qquad \dim_{\mathbb C}F_j=j.
$$

固定 $\mu_1<\cdots<\mu_n$。标准 Hermitian 内积把旗分为依次有序的正交直线 $F_j\ominus F_{j-1}$；让第 $j$ 根直线作为特征值 $\mu_j$ 的特征空间，便认出 $\mathcal F_n$ 是 $D=\operatorname{diag}(\mu_1,\ldots,\mu_n)$ 的酉共轭轨道。反向按同一特征值顺序累加特征空间即可找回旗；谱投影可写成 $X$ 的 Lagrange 插值多项式，因此逆构造也是光滑的。

固定 $A=\operatorname{diag}(a_1,\ldots,a_n)$，$a_1<\cdots<a_n$，取高度函数

$$
f(X)=-\operatorname{tr}(AX).
$$

在 $X$ 处，任意切方向由某个反 Hermitian 矩阵 $K$ 的共轭曲线 $e^{tK}Xe^{-tK}$ 给出。沿它的一阶导数是 $-\operatorname{tr}([X,A]K)$。若所有这种导数为零，就令 $K=[X,A]$；它也是反 Hermitian，且 $-\operatorname{tr}(K^2)=\operatorname{tr}(K^*K)$。故临界点等价于 $[X,A]=0$。由于 $A$ 对角项互不相同，临界 $X$ 只能是

$$
X_\sigma=\operatorname{diag}(\mu_{\sigma(1)},\ldots,\mu_{\sigma(n)}),\qquad \sigma\in S_n.
$$

## 30.2　每一对坐标贡献两个同号的实方向

记 $x_i=\mu_{\sigma(i)}$。临界点处，用 $K_{ij}$（$i<j$）作复切坐标，$K_{ji}=-\overline{K_{ij}}$；对角部分只给零切向。二阶导数有对角分解

$$
\frac{d^2}{dt^2}\,f(e^{tK}X_\sigma e^{-tK})\Big|_{t=0}
=2\sum_{i<j}(a_j-a_i)(x_j-x_i)|K_{ij}|^2. \tag{30.1}
$$

证明是展开 $[K,[K,X_\sigma]]$：第 $i$ 个对角项为 $2\sum_{j\ne i}|K_{ij}|^2(x_j-x_i)$；乘以 $-a_i$ 再按无序的坐标对合并，即得 (30.1)。也可只在一个 $i,j$ 块里转动，$-\operatorname{tr}(AX)$ 的变化为 $(a_j-a_i)(x_j-x_i)\sin^2t$，正好检验符号。

所有系数非零，故 $f$ 是 Morse 函数。对 $i<j$，系数为负恰在 $\sigma(i)>\sigma(j)$，即排列的一次逆序；每个复坐标占两个实维数。所以

$$
\operatorname{ind}(X_\sigma)=2\,\operatorname{inv}(\sigma). \tag{30.2}
$$

这还解释了一个区别：两个置换只交换一对坐标，也可能跨过不止两维。例如在三个坐标里，将 $123$ 的首尾换位成 $321$，同时生出三次逆序；固定其他特征线、只转动这两条特征线的二维球面，并不决定整个旗流形的指标差。

## 30.3　没有奇数维胞腔，整数同调而非仅 Betti 数可以直接读出

Morse 柄分解给一个同伦等价的 CW 复形，每个临界点对应一个胞腔，维数为 (30.2)。若部分临界值碰巧相等，可在保持 $a_1<\cdots<a_n$ 的区域中选一个很小的扰动，避开相等值的有限个超平面；所有指标不变。由于只有偶数维胞腔，整系数胞腔边界全部为零。故 $H_{2j}(\mathcal F_n;\mathbb Z)$ 自由，秩等于有 $j$ 次逆序的排列数；奇数维同调为零。

写 $t$ 记录一对实维数。把最大的数字 $n$ 插入一个 $n-1$ 排列，从最右一直插到最左，分别新增 $0,1,\ldots,n-1$ 个逆序。因此

$$
\sum_{j=0}^{n(n-1)/2}\operatorname{rank} H_{2j}(\mathcal F_n;\mathbb Z)t^j
=\prod_{r=1}^n(1+t+\cdots+t^{r-1}). \tag{30.3}
$$

这张表解决了加法结构，但没说两个次数二的类乘起来是什么。下一章将按选线的顺序做成射影丛塔，再把这个缺口补上。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 在 $\mathcal F_2=\mathbb{CP}^1$ 上写出两个临界排列与它们的指标，并用转动一个 $2\times2$ 块检查哪一个是极小。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 列出 $n=3$ 的六个排列、其逆序数与 Morse 指标。求各整系数同调群。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 以 $\operatorname{tr}(AX)$ 替换原高度，证明每个临界指标与原指标相加等于旗流形的实维数；从排列直接验证 (30.3) 的首尾对称。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 交换一个排列中相邻两个位置上的字，证明逆序数只改变一。说明固定其他坐标线、只在这两个位置转动时，能看到连接对应两排列的一张射影直线。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 在 $n=3$ 时改为 $a_1=a_2<a_3$，但 $\mu_j$ 仍互异。描述临界集为何不再由孤点组成，并指出有几个连通分量。

</div>
