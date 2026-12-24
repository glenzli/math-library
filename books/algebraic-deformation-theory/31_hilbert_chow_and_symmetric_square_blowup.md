# 第三十一章　对称平方的锥顶，怎样在 Hilbert–Chow 下打开

前一章用 $\delta$ 与方向坐标记录两个点。若只保留无序的一对位置，方向的符号与尺度并不能分别读取，能直接读的只是差向量的二阶乘积。于是对称平方里的碰撞点成了一个秩一对称锥的顶点。Hilbert–Chow 映射把零距离压回该顶点，但在它上方保留所有可能的方向。本章从局部环逐图证明，这正是沿对角线的吹胀。

## 31.1 无序对由中心和差向量的二次积描述

继续设 $\operatorname{char}k\ne2$。对有序两点的坐标 $x,y$，置 $c=(x+y)/2$、$z=(x-y)/2$。交换 $x,y$ 只使 $z$ 变号。仿射对称平方 $\operatorname{Sym}^2(\mathbb A^d_k)$ 是这项交换作用的仿射商。令 $Q=(q_{ij})$ 是形式对称矩阵（$q_{ij}=q_{ji}$），考虑 $q_{ij}\mapsto z_i z_j$。

**命题 31.1（秩一对称锥的坐标环）。** 对称平方的环为
$$
 k[c_1,\ldots,c_d]\otimes_k C_d,\qquad
 C_d=k[(q_{ij})_{i\le j}]/I_2(Q),
$$
其中 $I_2(Q)$ 由全部二阶子式生成。同态 $C_d\to k[z_1,\ldots,z_d]$ 将 $q_{ij}$ 送为 $z_i z_j$，是单射，像正好是偶总次数单项式张成的子环。对角线对应 $C_d$ 中由全部 $q_{ij}$ 生成的理想。

**证明。** 在差坐标中，变号保持且只保持偶总次数部分（特征不为二）。偶次单项式的指数可拆成一组指数对，故由所有 $z_i z_j$ 生成。每个二阶子式在代入后为零。反过来，一个关于 $q_{ij}$ 的单项式在代入后只记所有因子索引的多重集合，遗忘它们怎样两两配对。若配对的两对为 $(a,c),(b,d)$，可用二阶子式将乘积 $q_{ac}q_{bd}$ 换成 $q_{ab}q_{cd}$。因此把同一多重集合按标签大小排成串，先处理最小的两枚出现：若它们没有配在一起，用这次交换将它们配在一起；然后在余下部分递归。每个配对都与相邻配对的同一个标准单项式同余。不同索引多重集合代入得到不同的 $z$ 单项式，线性无关；所以核恰由二阶子式生成。最后，两点重合就是 $z=0$，对应所有正次 $z_i z_j$ 消失，即对角线理想。

## 31.2 把锥顶吹开：只看对角图就够了

记 $I=(q_{ij})\subset C_d$，锥顶为 $I$ 所定义的闭点。以下把沿 $I$ 的吹胀按 Rees 代数定义为 $\operatorname{Proj}(\bigoplus_{m\ge0}I^m T^m)$。坐标 $q_{jj}$ 的开图环是 $C_d[I/q_{jj}]$，即在分式域中加上所有比值 $q_{ab}/q_{jj}$。因为 $C_d$ 已嵌入多项式环，使用这些分式没有零因子问题。

**命题 31.2（锥顶吹胀的图册）。** 吹胀图由 $q_{jj}T\ne0$ 的开集覆盖。在第 $j$ 图，其坐标环为
$$
 k[\delta_j,(\lambda_i)_{i\ne j}],\qquad
 \delta_j=q_{jj},\quad \lambda_i=q_{ij}/q_{jj},\quad \lambda_j=1 .
$$
向原锥的映射为 $q_{ab}=\delta_j\lambda_a\lambda_b$。第 $h$ 图的重叠等价于 $\lambda_h$ 可逆，变换为 $\lambda_i'=\lambda_i/\lambda_h$、$\delta_h=\lambda_h^2\delta_j$。

**证明。** 在 Rees 代数中有 $(q_{ab}T)^2=(q_{aa}T)(q_{bb}T)$。若一个齐次素理想不含某个 $q_{ab}T$，则右边两因子都不在该素理想内。因此这些对角开图已覆盖 $\operatorname{Proj}$；这里的 $q_{jj}T\ne0$ 是**齐次开条件**，不要求原锥坐标 $q_{jj}$ 在例外纤维非零。

在第 $j$ 图，利用二阶子式关系 $q_{ab}q_{jj}=q_{aj}q_{jb}$，所有 $q_{ab}/q_{jj}$ 都等于 $\lambda_a\lambda_b$，原环里的 $q_{ab}$ 也可写成 $\delta_j\lambda_a\lambda_b$。所以这些新坐标生成开图。它们代入 $z$ 后为 $\delta_j=z_j^2$、$\lambda_i=z_i/z_j$。后者和 $z_j$ 是独立的 Laurent 坐标（反解 $z_i=\lambda_i z_j$）；因此 $z_j^2$ 和这些 $\lambda_i$ 没有代数关系，确得到多项式环。重叠上 $q_{hh}T/(q_{jj}T)=\lambda_h^2$ 是单位，等价于 $\lambda_h$ 是单位。将新图的比值改写为旧图的比值，给出变换式。

中心坐标 $c_i$ 只是一份多项式环因子；沿整个对角线吹胀时同样的 Rees 图带上这个因子即可。特别地在第 $j$ 图，对角线理想的拉回是 $(\delta_j)$，因为所有 $q_{ab}$ 都含公共因子 $\delta_j$ 而 $q_{jj}$ 恰等于它。故在锥顶之上的纤维由各 $\delta_j=0$ 图拼成 $\mathbb P^{d-1}$，且该纤维是约化的。

## 31.3 Hilbert–Chow 映射正是这些图之间的映射

**定理 31.3（Hilbert 平方吹胀解消）。** 对 $\operatorname{char}k\ne2$，在 $\mathbb A^d_k$ 上将长度二子概形送到其带重数的支撑对，所得 Hilbert–Chow 映射同构于对称平方沿对角线的吹胀。在第 $j$ 图，环坐标公式为
$$
 c_i=\tfrac12\operatorname{tr}(m_{\bar x_i}),\qquad
 q_{ab}=\tfrac12\operatorname{tr}\!\left(m_{(\bar x_a-c_a)(\bar x_b-c_b)}\right)
        =\delta_j\lambda_a\lambda_b .
$$

**证明。** 在 Hilbert 图中 $(\bar x_a-c_a)(\bar x_b-c_b)=\lambda_a\lambda_b\tau_j^2=\delta_j\lambda_a\lambda_b$ 是标量，乘法迹为其两倍。故公式在不同图上相容，也满足对称锥的全部二阶子式关系，定义一个概形态射。不同几何点的一对写成 $c\pm\sqrt{\delta_j}\lambda$，其差的一半是 $\sqrt{\delta_j}\lambda$，故所得 $q_{ab}$ 确是无序对的二次积。重合时 $\delta_j=0$，则读出中心处有重数二的对角点。于是这是所说的带重数支撑映射（公式同时给出了家族上的态射，而非仅在点集上赋值）。与命题 31.2 对照，图的生成元、变换函数和向对称平方的态射全部一致，所以按图拼接得到全局同构。

当 $d\ge2$，每个锥外点都落入某个 $q_{jj}\ne0$ 的普通仿射开集：由 $q_{ab}^2=q_{aa}q_{bb}$，若有某个非零的 $q_{ab}$ 就有非零的对角项。该开集与吹胀图中 $\delta_j\ne0$ 的部分同构，因而光滑。锥顶的切空间却有 $d(d+1)/2$ 个独立方向，原因是所有定义关系关于 $q$ 至少二次，而锥维数为 $d$（$C_d$ 包含多项式环 $k[z_1^2,\ldots,z_d^2]$，且每个生成元 $z_i z_j$ 的平方都在该环内，所以 $C_d$ 是其有限整扩张）。因此在 $d\ge2$ 时顶点奇异，吹胀把它换成光滑图册中的方向空间。$d=1$ 时锥是一条仿射线，吹胀理想为主理想，只有一个图且本来就光滑，没有需要分开的多种方向。关于更一般的光滑簇 Hilbert 平方与变形，可参看 [Belmans、Fu 与 Raedschelders，Hilbert squares: derived categories and deformations](https://link.springer.com/article/10.1007/s00029-019-0482-y)。

## 习题

<div data-mb-exercise="ch31-ex01">

在 $d=2$、固定中心的切片上，写出 $q_{11},q_{12},q_{22}$ 的唯一关系。计算两个对角吹胀图，特别写出它们的例外纤维怎样拼在一起。

</div>

<div data-mb-exercise="ch31-ex02">

将平面两点 $(0,1)$ 与 $(2,5)$ 看成无序对，求它的中心和 $Q$，然后用第一对角图恢复其 $\delta_1,\lambda_2$。检查交换两点为何不改变结果。

</div>

<div data-mb-exercise="ch31-ex03">

在 $d=3$ 时，两个单项式 $q_{12}q_{13}q_{23}$ 与 $q_{11}q_{22}q_{33}$ 代入 $z$ 后相同。不要直接代入后约去，明确写出用两个二阶子式把前者换成后者的过程。

</div>

<div data-mb-exercise="ch31-ex04">

在 $d=4$ 时，比较对称平方在对角点的 Zariski 切空间维数与其概形维数，然后写出 Hilbert 平方在其上方任一点的切空间维数、以及纤维本身的维数。

</div>

<div data-mb-exercise="ch31-ex05">

只在 $d=2$ 的固定中心切片上考虑例外曲线。由两个图的 $\delta$ 坐标过渡算例外曲线的法丛及自交数。不要把整个四维 Hilbert 平方的例外除子视为这条曲线。

</div>

[本章习题解答](SOLUTIONS.md#第三十一章)
