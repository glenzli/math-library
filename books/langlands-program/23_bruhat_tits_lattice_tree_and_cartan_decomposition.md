# 第二十三章　从二维格的包含关系长出一棵树

前面用上半平面理解无穷处的模形式。到了非 Archimedean 局部域，类似的几何对象不再是一张曲面：这里可以把二维格当作顶点，把模掉一个一致化元后可见的一维方向当作边。先说明两个格之间的简单距离公式，再证明这些边真的没有回路。一旦找到每个顶点朝根靠近的唯一邻居，随后球形求和的路径数也就有了直接的解释。

## 23.1　将一个格相对另一个格归一

取有限剩余域的完备离散赋值域 $F$，其赋值记为 $\nu$，赋值环记为 $\mathcal O$，取一致化元 $\varpi$ 使 $\nu(\varpi)=1$。剩余域 $\kappa=\mathcal O/\varpi\mathcal O$ 恰有 $q$ 个元素。第六、七章的 $F=\mathbb F_q((t))$、$\mathcal O=\mathbb F_q[[t]]$、$\varpi=t$ 是本章可始终使用的实例。每个非零元素可写为 $\varpi^n$ 乘单位；每个非零 $\mathcal O$-理想由赋值最小的元素生成，因而写作 $\varpi^n\mathcal O$。

**定义 23.1。** $F^2$ 中的格是形如 $\mathcal O u\oplus\mathcal O v$ 的子模，其中 $u,v$ 构成 $F^2$ 的一组基。若 $L'=aL$ 对某个 $a\in F^\times$ 成立，则称两个格相似，并用 $[L]$ 表示相似类。所有这样的类为图的顶点。两个不同类相邻，是指可选代表 $L,N$ 满足
$$
\varpi L\subsetneq N\subsetneq L.
\tag{23.1}
$$

**引理 23.2（秩二相对标准形）。** 选定格 $L$。另一相似类中恰有一个格 $M$ 满足 $M\subset L$ 但 $M\not\subset\varpi L$。存在 $L$ 的一组 $\mathcal O$-基 $u,v$ 及唯一 $d\ge0$，使
$$
M=\mathcal O u\oplus\varpi^d\mathcal O v .
\tag{23.2}
$$

**证明。** 相似类中的任一格的两个生成元，写在 $L$ 的一组基下，共有有限个非零坐标。将其同时乘上合适的 $\varpi$ 幂，使这些坐标的最小赋值恰为零，就得到所述 $M$。进一步乘单位不会改变格，乘非零次 $\varpi$ 幂则不再满足归一条件，故唯一。

取 $u\in M$ 在 $L$ 的某个坐标为单位；接上另一个标准基向量即可拼成 $L$ 的一组基 $u,v$。将 $M$ 投影到 $v$ 的系数得到 $\mathcal O$ 的非零理想（否则 $M$ 不能张成 $F^2$），记为 $\varpi^d\mathcal O$。因此有 $au+\varpi^d v\in M$，减掉 $au$ 便得 $\varpi^d v\in M$；同时每个 $M$ 的元素的第二坐标都在该理想内。这证明 (23.2)。从式中可读出 $d$ 是使 $\varpi^d L\subset M$ 的最小非负整数，故与所用基无关。另有 $|L/M|=q^d$，因为 $\mathcal O/\varpi^d\mathcal O$ 有 $d$ 个连续的商，每一商有 $q$ 个元素。$\square$

## 23.2　每个非根顶点恰有一个往回的邻居

固定根顶点 $o=[L_0]$。对任一顶点，用引理 23.2 相对 $L_0$ 归一，用 $d$ 暂记它的指数。对于固定代表 $M$，所有 (23.1) 的 $N$ 正对应二维空间 $M/\varpi M$ 的一维子空间：$N$ 是该线的逆像，故确是一个格，可由某个提升出的原始向量与另一基向量的 $\varpi$ 倍生成。这些逆像的指数都为 $q$，给出不同的相似类。事实上如果 $N'=\varpi^a N$，则它们相对 $M$ 的基行列式赋值相差 $2a$，而指数为 $q$ 对应的标准形是 $(0,1)$、行列式赋值为 $1$，故 $a=0$。此外 (23.1) 是对称的，因为 $\varpi N\subsetneq\varpi L\subsetneq N$，且 $[\varpi L]=[L]$。故枚举固定代表的逆像确实枚举了全部邻居。

**定理 23.3（Bruhat–Tits 树）。** 此图连通且无回路，每个顶点有 $q+1$ 个邻居。相对根用 (23.2) 得到的 $d$ 即图距离 $\operatorname{dist}(o,[M])$。若 $d>0$，唯一向根靠近的邻居是
$$
[\mathcal O u+\varpi^{d-1}\mathcal O v].
\tag{23.3}
$$

**证明。** 一维子空间共有 $(q^2-1)/(q-1)=q+1$ 条，故度数如上。设 $d>0$。在 $M/\varpi M$ 中，$\varpi^d v$ 的方向的逆像是 $N=\varpi\mathcal O u+\varpi^d\mathcal O v$。乘 $\varpi^{-1}$ 得 (23.3)，归一后的指数是 $d-1$。任何其余方向都有非零的 $u$ 分量，故逆像含有在 $L_0$ 中的原始向量，仍是归一格；又 $|L_0/N|=|L_0/M||M/N|=q^{d+1}$，指数为 $d+1$。根的邻居则都以指数一归一。

每个指数大于零的顶点可沿唯一的内邻居回到根，因此图连通。若有简单回路，取回路上指数最大的顶点；因沿边指数总改变一，它在回路上的两个相异邻居都必须有更小指数，矛盾。因此图是树。从根到一个指数为 $d$ 的顶点不能用少于 $d$ 条边，而逐次取内邻居恰用 $d$ 条，所以指数确是距离。$\square$

因此根的半径 $d$ 球面含有
$$
s_0=1,\qquad s_d=(q+1)q^{d-1}\quad(d\ge1)
$$
个顶点。第一层有 $q+1$ 个，后面每个顶点向外贡献 $q$ 个互不相同的顶点；若两个顶点贡献同一个，后者就有两个内邻居。

## 23.3　双陪集只记录距离

令 $G=\operatorname{PGL}_2(F)$，即 $\operatorname{GL}_2(F)$ 模去标量矩阵。它作用在相似类上：不同标量代表给同一个作用，并保持包含关系 (23.1)，故是保距离的图自同构。它传递地作用在顶点上，因为可把 $L_0$ 的一组基送成给定格的一组基。取 $L_0=\mathcal O e_1+\mathcal O e_2$，其稳定子 $K$ 是 $\operatorname{GL}_2(\mathcal O)$ 在 $G$ 中的像：若一个矩阵把 $L_0$ 送成与它相似的格，除掉适当标量后就保持 $L_0$，因此可逆且逆也整。于是顶点与 $G/K$ 一一对应。

由标准形 (23.2)，$K$ 传递地作用在每个根球面上。设 $a_d$ 是 $\operatorname{diag}(1,\varpi^d)$ 的像，球面 $d$ 正是 $K a_d K/K$，因此
$$
G=\coprod_{d\ge0}K a_d K .
$$
这就是此处的 Cartan 分解：左右使用整坐标变换后，只剩一个非负指数。若矩阵 $A$ 代表 $g\in G$，最小非无限的元素赋值为 $b$，则先乘 $\varpi^{-b}$ 归一其两列生成的格，再由 (23.2) 读出
$$
\operatorname{dist}(o,g o)=\nu(\det A)-2b.
$$
这在换标量代表时不变。下一章会把球面上的有限求和变成每个双陪集对应的 Hecke 算子。

进一步可参阅 [Bill Casselman，Geometry of the tree](https://personal.math.ubc.ca/~cass/research/pdf/Tree.pdf)。这里的树构造只用了离散赋值与二维线代；完备性在练习 23.5 辨认无穷射线时才额外用到。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 令 $L$ 由 $\varpi^2 e_1+\varpi^3e_2$ 和 $\varpi^5e_2$ 生成。求它相对 $L_0$ 的归一格、到根的距离，以及唯一向根靠近的邻居。用行列式公式复核距离。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 设 $q=2$，令 $M=\mathcal O e_1+\varpi^2\mathcal O e_2$。分别写出 $M/\varpi M$ 三条线的逆像，并给出三个邻居到根的距离。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 对 $x,y\in\mathcal O$、$r,s\ge1$，令 $L_x^{(r)}=\mathcal O(e_1+xe_2)+\varpi^r\mathcal Oe_2$，$L_y^{(s)}$ 同样定义。用 $\nu(x-y)$ 求这两个顶点的距离，约定 $\nu(0)=+\infty$。取 $r=3,s=5,x=0,y=\varpi^2+\varpi^4$ 复算一个例子。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 计算由
$$
A=\begin{pmatrix}\varpi^{-2}&\varpi^{-1}\\ 1&\varpi+\varpi^3\end{pmatrix}
$$
给出的根像的距离。证明 $\nu(\det A)\bmod 2$ 作为 $G$ 上的量良定义，并说明它怎样判断一个元素是否交换树的奇偶两类顶点。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 证明从 $o$ 出发的无穷测地射线与 $F^2$ 中的一维子空间一一对应。可先看半径 $d$ 的归一格模 $\varpi^d L_0$ 后给出的原始直线，再证明按祖先关系相容的这些直线能恢复一个方向。

</div>
