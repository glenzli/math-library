# 第二十六章　同一个 Jordan 参数内，扩张还能把两段链接起来吗

两个不可分解块既然由参数与长度决定，接下来可以问：能不能把一块送到另一块，又能不能把它们粘成更长的一块？态射要求两条箭同时交换，这是两个线性方程。扩张则先在两个顶点分别把短正合列拆开，再记录两条箭的非对角小块；换拆法限制了哪些小块真正代表新的粘合。对于正则块，有可逆箭之后，这个问题变成在一个幂零算子下提升循环向量。本章把抽象的 Ext 与手上那一段不能消掉的链尾对应起来。

## 26.1 扩张由两条非对角小块记录

设 $M=(M_1,M_2;A_M,B_M)$、$N=(N_1,N_2;A_N,B_N)$ 为任意有限维表示。定义
$$
\mathcal D(f_1,f_2)=
\big(A_N f_1-f_2 A_M,\ B_N f_1-f_2 B_M\big),
\tag{26.1}
$$
其中 $f_i:M_i\to N_i$，而值域为 $\operatorname{Hom}_{\mathbb C}(M_1,N_2)^{\oplus2}$。核恰是两箭同时交换的态射。

**命题 26.1（两箭的 Hom 与 Ext）。** 有正合列
$$
0\longrightarrow\operatorname{Hom}(M,N)
\longrightarrow\bigoplus_{i=1}^2\operatorname{Hom}_{\mathbb C}(M_i,N_i)
\xrightarrow{\mathcal D}\operatorname{Hom}_{\mathbb C}(M_1,N_2)^{\oplus2}
\longrightarrow\operatorname{Ext}^1(M,N)\longrightarrow0 .
\tag{26.2}
$$
更高的 $\operatorname{Ext}^j(M,N)$ 在 $j\ge2$ 时均为零。

**证明。** 用第九章道路投射分解。两个箭都从 $1$ 到 $2$，所以它是一段投射分解，次零项为 $(P_1\otimes M_1)\oplus(P_2\otimes M_2)$，一次项为两份 $P_2\otimes M_1$。对分解施加 $\operatorname{Hom}(-,N)$，由 $\operatorname{Hom}(P_i,N)\simeq N_i$ 得到（26.1）和（26.2）；第九章分解里的“先走箭”项给 $A_N f_1$ 或 $B_N f_1$，另一项分别是减 $f_2 A_M$、减 $f_2B_M$。分解没有更高项，故更高 Ext 消失。

还可以直接看见余核中的元素。在 $0\to N\to E\to M\to0$ 中，先按向量空间分别将 $E_i$ 拆成 $N_i\oplus M_i$。于是两箭分别有矩阵
$$
\begin{pmatrix}A_N&X_a\\0&A_M\end{pmatrix},\qquad
\begin{pmatrix}B_N&X_b\\0&B_M\end{pmatrix}.
$$
任意 $X_a,X_b:M_1\to N_2$ 都给扩张，因为没有要求这两条箭满足额外关系。若把第 $i$ 个提升 $m_i\mapsto(0,m_i)$ 改为 $m_i\mapsto(f_i(m_i),m_i)$，重算两箭得到新小块 $(X_a,X_b)+\mathcal D(f_1,f_2)$。保持两个端点恒等的任一扩张等价，正是这样的逐点上三角换坐标。因而小块的余核确实描述扩张等价类；类为零恰对应能换到小块全零的分裂扩张。两组小块的和对应两条扩张沿商端对角拉回、沿子端加法推出后的和，所以这也是线性结构的识别。

取（26.2）维数，令 $m_i=\dim M_i,n_i=\dim N_i$，便有
$$
\dim\operatorname{Hom}(M,N)-\dim\operatorname{Ext}^1(M,N)
=m_1n_1+m_2n_2-2m_1n_2.
\tag{26.3}
$$
当两个表示都在两端维数相等时，右边恰为零。

## 26.2 参数不同不交织，参数相同要看短的那段链

**定理 26.2（正则块之间的 Hom 与 Ext 维数）。** 对 $h,k\ge1$ 与 $\lambda,\mu\in\mathbb C\cup\{\infty\}$，
$$
\dim\operatorname{Hom}(\mathcal R_{\lambda,h},\mathcal R_{\mu,k})
=\dim\operatorname{Ext}^1(\mathcal R_{\lambda,h},\mathcal R_{\mu,k})
=\begin{cases}\min(h,k),&\lambda=\mu,\\0,&\lambda\ne\mu.\end{cases}
\tag{26.4}
$$

**证明。** 若参数不同，先选共同可逆组合，再按上一章变成两个自同态；这两个 Jordan 块的特征值依然不同，因为原束的坏方向不同。若两个特征值记为 $\eta,\theta$，态射的唯一矩阵 $F$ 满足
$$
(\theta-\eta)F+N_k F-FN_h=0.
$$
左乘 $N_k$ 与右乘 $N_h$ 是互相交换的幂零算子，它们的差的 $h+k-1$ 次幂为零：二项式展开的每项至少有一个幂超出相应的长度。加上非零标量 $\theta-\eta$ 后得到可逆算子（用有限几何级数求逆），所以只有零态射。

若 $\lambda=\mu$ 为有限参数，两条中的第一条都是恒等，第二条标量部分相消；若同为无穷远参数，只须交换两箭的计算角色。统一地，态射是 $\mathbb C[z]/(z^h)\to\mathbb C[z]/(z^k)$ 的 $\mathbb C[z]$-线性映射。它由 $1$ 的像 $w$ 唯一决定，并要求 $z^hw=0$。满足条件的子空间由 $z^{\max(0,k-h)},\ldots,z^{k-1}$ 张成，维数是 $\min(h,k)$。最后（26.3）在这些方块上右边为零，于是给出相同的 Ext 维数。

## 26.3 看得见的同参数扩张

若短列两端为同参数的正则块，则其共同的恒等箭在中间表示是块三角、对角块恒等，所以仍可逆。用这一箭识别两边，再把另一个算子的共同特征值减去（无穷远时它已经幂零），得到恰当的 $\mathbb C[z]$-模短列
$$
0\longrightarrow W=\mathbb C[z]/(z^k)
\longrightarrow E
\longrightarrow \mathbb C[z]/(z^h)
\longrightarrow0 .
$$
中间的 $z$ 也是幂零算子，例如 $z^h E$ 落入 $W$，故 $z^{h+k}E=0$。取 $e$ 为商端生成元 $1$ 的任意提升，则 $w=z^h e$ 落在 $W$ 中；换提升只改 $w$ 一个 $z^h W$ 内的元素。

反过来，给 $w\in W$，在 $W\oplus\mathbb C[z]e$ 中加关系 $z^h e=w$。这个关系的任何非零多项式倍数在自由 $e$ 分量上都不为零，因此不会在 $W$ 内额外强加关系；商去 $W$ 后恰是 $\mathbb C[z]/(z^h)$。所以每个 $w$ 都给一个扩张。给定原扩张，由 $W$ 和 $e$ 生成的映射在两端都是恒等，所以比较短列可见中间亦同构。若两个 $w$ 相差 $z^h W$，改变提升给出等价；反向任何保持两端的等价也只能改变提升。由此扩张类具体是 $W/z^hW$。按商端对角拉回、子端加法推出时，两个 $z^h e$ 相加，故识别与 Ext 的加法相符。

例如，取 $w=1$ 时中间块由 $e$ 生成，$z^h e$ 生成子块，并且 $z^{h+k-1}e\ne0$、$z^{h+k}e=0$，因此中间是一个长度 $h+k$ 的 Jordan 块。取 $w=0$ 则原来的两个块并排保留。不同参数的扩张按（26.4）全都分裂；并不是所有两个块都有机会接成一条链。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 对同一有限参数 $\lambda$，取 $h=2,k=3$。在基 $(1,z)$ 与 $(1,z,z^2)$ 下写出从 $\mathcal R_{\lambda,2}$ 到 $\mathcal R_{\lambda,3}$ 的全部态射矩阵。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 取 $h=k=1$、有限参数 $\lambda\ne\mu$。直接把（26.1）写成两个标量方程，核对 Hom 与 $\operatorname{Ext}^1$ 都为零。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 仍取 $h=k=1$，但参数均为同一个有限 $\lambda$。若扩张的两条非对角小块是 $u,v$，找一个不随拆法改变的标量，判断何时分裂，何时中间表示同构于 $\mathcal R_{\lambda,2}$。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 验证 $\mathbb C[z]/(z^{h+k})$ 通过商到 $\mathbb C[z]/(z^h)$ 给出的扩张，它对应第三节中 $W/z^h W$ 的哪一类？为什么不分裂？

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 令 $S_1,S_2$ 是两个顶点的简单表示。分别计算 $\operatorname{Ext}^1(S_1,S_2)$ 和 $\operatorname{Ext}^1(S_2,S_1)$，说明箭方向如何出现在答案中。

</div>
