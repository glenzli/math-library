# 第三十三章　允许在后一个时刻填洞，哪个调和方向还留在原处

一条正方形边界在旧网格中围住一个洞。加入一条对角线和半张三角面，洞并没有消失；再加另一张三角面，两张面的对角线互相消掉，旧边界才成为真正的边界。要在旧网格上做 Laplace 计算，就不能把每张新面都各自投影回旧边：必须先让不属于旧网格的边相消。

**先修。** [持久同调的像与条带](03_persistence_interval_decomposition.md)、链复形及有限维正交投影。本章取实系数，不讨论整数挠元。

## 33.1　新的链才可以进来，旧边界仍要由旧单形组成

令 $K\subset L$ 为有限单纯复形，$q\ge0$。取定向单形为正交单位基（改变定向只改变坐标），$C_q(K)$ 视为 $C_q(L)$ 的子空间；约定未约化边界 $\partial_0=0$。行块 $I,O$ 分别收纳 $K$ 中的 $q$ 单形和 $L$ 中其余的 $q$ 单形，写

$$
B=\partial_{q+1}^L=\begin{pmatrix}B_I\\ B_O\end{pmatrix},
\qquad A=\partial_q^K,
\qquad V=\ker B_O\subset C_{q+1}(L).
$$

$V$ 包含恰好那些边界没有外部坐标的链，允许不同新单形一起参与抵消。令 $D=B_I|_V:V\to C_q(K)$，用 $V$ 的继承内积取伴随 $D^*$。于是

$$
\operatorname{im}D=\operatorname{im}\partial_{q+1}^L\cap C_q(K)\subset\ker A.
$$

第一个等号两边都说「有一条 $L$ 中的链，边界已经位于 $K$」，第二个包含来自 $\partial_q^L\partial_{q+1}^L=0$ 和边界与包含映射相容。

## 33.2　零模态正好是仍存活的同调

**定义 33.1。** $K\subset L$ 的 $q$ 次持久 Laplace 算子定义为

$$
\mathcal L_q^{K,L}=DD^*+A^*A\quad\text{作用在 }C_q(K).
$$

第一项表示哪些旧循环已在 $L$ 中被填；第二项排除那些原本就不是循环的方向。设 $P_V$ 是到 $V$ 的正交投影。$D^*v=P_VB_I^*v$，因为对 $u\in V$，$\langle B_Iu,v\rangle=\langle u,P_VB_I^*v\rangle$。所以

$$
\mathcal L_q^{K,L}=B_I P_V B_I^*+A^*A,\qquad
\langle \mathcal L_q^{K,L}v,v\rangle=\|D^*v\|^2+\|Av\|^2. \tag{33.1}
$$

**定理 33.2。** $\ker\mathcal L_q^{K,L}$ 通过取 $L$ 中的同调类，线性同构于 $\operatorname{im}(H_q(K;\mathbb R)\to H_q(L;\mathbb R))$。

**证明。** 由 (33.1)，零模态是 $\ker A\cap(\operatorname{im}D)^\perp$，故每个零模态是一个旧循环。把旧循环直接送到 $L$ 中的同调，其像与从 $H_q(K)$ 送去一样，核恰是可以在 $L$ 填掉的旧循环 $\operatorname{im}D$。因 $\operatorname{im}D\subset\ker A$，每个旧循环 $z$ 唯一分解为 $z=h+b$，其中 $h\in\ker A\cap(\operatorname{im}D)^\perp$、$b\in\operatorname{im}D$。取同调类时 $b$ 消失，而 $h$ 唯一，便给出所说的同构。$\square$

核的**维数**是持久 Betti 数；其正交代表和非零谱使用了指定的内积。和只记同调类的条带不同，不能把这些额外量当成纯拓扑不变量。

## 33.3　中间顶点被略去，路径仍能传递一项几何信息

$K$ 只含两个顶点 $a,c$，$L$ 增添 $b$ 和两条定向边 $a\to b\to c$。取 $I=(a,c)$、$O=(b)$，则

$$
B_I=\begin{pmatrix}-1&0\\0&1\end{pmatrix},
\quad B_O=(1,-1),\quad
P_V=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$

因为 $A=\partial_0=0$，持久算子就是

$$
\mathcal L_0^{K,L}=\tfrac12\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$

常量方向是唯一的零模态：$K$ 中的两个分量在 $L$ 合并了。反常量方向的特征值是 $1$。若直接压缩全图 Laplace 矩阵到 $a,c$ 两行两列，得到的却是恒等矩阵，把正确的零模态也丢了。缺的正是让 $b$ 处进入和出去相消这一步。

## 习题

[查看本章题解](SOLUTIONS.md#第三十三章)

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 取 $K=L$，核对算子化为普通的上下 Hodge Laplace 算子，并从分解证明核维数为通常的 Betti 数。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 按正文路径例直接验证两根单位特征向量与各自特征值。若只去掉 $b$ 的行列得到主子矩阵，为什么不代表持久同调？

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** $K$ 是带顶点 $0,1,2,3$ 的正方形边界。$L$ 加入对角线 $02$ 和三角形 $012,023$，均按顶点递增定向。用 $c=01+12+23-03$ 计算 $\mathcal L_1^{K,L}$ 在 $c$ 上的特征值。若只加对角线和三角形 $012$，又是多少？

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 若改变若干单形的定向，证明 $\mathcal L_q^{K,L}$ 的矩阵只是经正交矩阵共轭，核维数和全部特征值不变。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** $K$ 是两个不相交的三角形边界，$L$ 填实其中第一个三角形而不加其他单形。描述 $q=0,1$ 时持久算子的核，并给出一组明确的正交方向。

</div>
