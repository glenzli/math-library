# 第二十章　把一棵树接到另一棵树上，为什么只产生一种结合差

结合代数要求三个输入的两种括号放法完全相同。但有些乘法的结合差并不为零，它只是对前两个输入具有对称性。把一棵有根树嫁接到另一棵树时，连接点可以选在任一个顶点：先接入的一棵树又可能接收下一棵，也可能和下一棵并列接在原树上。把前一种情况消掉，留下的对称性正是 pre-Lie 恒等式。这一章还要证明，非平面的根树恰好给这种代数的自由对象。

## 20.1 两次嫁接所差的是平行分枝

本章的树是非空有限根树，各顶点可以带取自给定集合 $C$ 的颜色。树的同构须保根、保顶点颜色；同一个父顶点的孩子没有预设的排列次序。令 $\mathcal T(C)$ 为以这些树的同构类为基的域 $k$ 上的向量空间，运算按双线性延拓。对基树 $S,T$ 定义
$$
 S\triangleright T=\sum_{v\in V(T)}
 \{\text{将 }S\text{ 的根连为 }T\text{ 中 }v\text{ 的一个新孩子所得的树}\}.
 \tag{20.1}
$$
所得整树的根仍为 $T$ 的根。不同连接顶点若产生同构的彩色树，仍按实际出现次数计系数，不自动除以对称度。

**定义 20.1（左 pre-Lie 代数）。** 一个向量空间及双线性乘法 $\triangleright$ 称为左 pre-Lie 代数，若结合差
$$
 A(x,y,z)=(x\triangleright y)\triangleright z-x\triangleright(y\triangleright z)
$$
满足 $A(x,y,z)=A(y,x,z)$。另一些资料使用相反乘法，使结合差在后两个输入间对称；两约定可通过把乘法的两个参数对换转化。

**命题 20.2（根树嫁接满足 pre-Lie 恒等式）。** 乘法 (20.1) 使 $\mathcal T(C)$ 成为左 pre-Lie 代数。

**证明。** 展开 $S\triangleright(T\triangleright U)$。先挑 $U$ 的一个顶点接入 $T$，再选择接入 $S$ 的位置。若第二次选在新接入的 $T$ 内部，恰对应先在 $T$ 中选一个顶点接 $S$，再把所得树接入 $U$，与 $(S\triangleright T)\triangleright U$ 的每一项一一对应。若第二次仍选在原来的 $U$ 上，则 $S,T$ 分别接到 $U$ 的两个顶点，允许选同一个顶点。这一批选择与交换 $S,T$ 后所得选择逐项对应，连重数也一样。因此两个乘积的差（带负号）在 $S,T$ 对换时不变，双线性便给所有输入上的恒等式。

特别地，记算子 $L_x y=x\triangleright y$，pre-Lie 恒等式等价于
$$
 [L_x,L_y]=L_{[x,y]},\qquad [x,y]=x\triangleright y-y\triangleright x.
 \tag{20.2}
$$
此处左侧是算子换位子，右侧是由乘法给出的反对称元素。后一反对称运算确实是 Lie 括号：展开 $\sum_{\mathrm{cyc}}[[x,y],z]$，正好得到 $\sum_{\mathrm{cyc}}(A(x,y,z)-A(y,x,z))=0$。根树嫁接先满足一个较强的三元恒等式，才进一步产生 Lie 结构。

## 20.2 同时接入多个分枝，可以在任意 pre-Lie 代数中定义

设 $B$ 是任意左 pre-Lie 代数。定义多线性运算 $M_j(x_1,\dots,x_j;z)$，最后分号右侧的 $z$ 是承接其他输入的对象。递推取 $M_0(;z)=z$，并令
$$
 \begin{aligned}
 M_{j+1}(x_1,\dots,x_j,x;z)
 &=x\triangleright M_j(x_1,\dots,x_j;z)\\
 &\quad-\sum_{i=1}^j M_j(x_1,\dots,x\triangleright x_i,\dots,x_j;z).
 \end{aligned}
 \tag{20.3}
$$
在根树代数中，这就是把编号为 $1,\dots,j+1$ 的分枝全接到原树 $z$ 的顶点上，并对各次独立顶点选择求和。

**引理 20.3（多分枝运算的对称性）。** 在任意左 pre-Lie 代数中，$M_j$ 在分号左侧的 $j$ 个输入间对称。在根树代数中，它恰是上述同时嫁接的运算。

**证明。** 先说根树的具体意义。若 $M_j$ 只允许前 $j$ 棵树各自接在原树上，那么把 $x$ 再嫁接到其每一可能顶点时，位置或者仍在原树，或者在某个新来的 $x_i$ 内。后一类型恰由 (20.3) 的第 $i$ 个减项收掉；留下的只是在原树中给每棵树独立选位置的和。从 $j=0$ 归纳即得，全程按编号选位置，重复同构也保留正确系数。

再对一般代数证明对称性。固定分号右侧 $z$，并考虑 $m$ 元多线性映射 $F$。定义算子
$$
 (\mathscr D_x F)(s_1,\dots,s_m)
 =L_x F(s_1,\dots,s_m)
  -\sum_{i=1}^mF(s_1,\dots,L_xs_i,\dots,s_m).
$$
由 (20.2)，有 $[\mathscr D_x,\mathscr D_y]=\mathscr D_{[x,y]}$。直接核对这个等式：作用在值上的左乘与在输入槽内预复合的左乘相互交换，不同输入槽的预复合也相互交换；同一槽的两次预复合按相反顺序相乘，故其换位子为预复合 $-[L_x,L_y]$。于是所有剩余项正组合成值上 $L_{[x,y]}$ 减各输入槽的 $L_{[x,y]}$。

已知 $M_{j+1}$ 由 (20.3) 对前 $j$ 个输入保持对称（归纳使用 $M_j$），要再交换最后两个，令 $\mathbf s$ 为前 $j-1$ 个输入，并记 $F(\mathbf s)=M_{j-1}(\mathbf s;z)$。由递推，
$$
 M_{j+1}(\mathbf s,x,y;z)
 =(\mathscr D_y\mathscr D_x F)(\mathbf s)-(\mathscr D_{y\triangleright x}F)(\mathbf s).
$$
交换 $x,y$ 后相减，得到 $([\mathscr D_y,\mathscr D_x]-\mathscr D_{y\triangleright x}+\mathscr D_{x\triangleright y})F=0$。基础情形 $M_0,M_1$ 不需交换；归纳完成。整个证明使用线性及换位子等式，不除以阶乘。

## 20.3 不只是一个例子，而是自由代数

将只有一个顶点且颜色为 $c$ 的树记为 $\bullet_c$。任意根树唯一由根的颜色 $c$ 与其无序的一组子树（允许重复）$T_1,\dots,T_j$ 决定，记为 $B_c(T_1,\dots,T_j)$。注意这个 $B_c$ 是树的记号，不是一般代数 $B$ 中预设的运算。

**定理 20.4（彩色根树的自由性质）。** 对每个左 pre-Lie 代数 $B$ 及任意映射 $\iota:C\to B$，存在唯一 pre-Lie 代数同态 $\mathcal T(C)\to B$，使 $\bullet_c$ 的像为 $\iota(c)$。即 $\mathcal T(C)$ 是以 $C$ 为自由生成元的左 pre-Lie 代数。

**证明。** 在根树代数中，引理 20.3 给
$$
 B_c(T_1,\dots,T_j)=M_j(T_1,\dots,T_j;\bullet_c),
$$
因为单顶点树只提供一个连接位置，每个编号分枝都接在这个根上，故只有一项，连重复分枝也不添阶乘。配合 (20.3)，按树大小归纳可知每棵树都是单顶点生成元的乘法表达式与线性组合。因此若同态存在，它必唯一。

为构造同态，对任意根树递归定义
$$
 F(B_c(T_1,\dots,T_j))
    =M_j(F(T_1),\dots,F(T_j);\iota(c)),
$$
右侧是在目标 $B$ 中的多分枝运算；没有子树时就是 $F(\bullet_c)=\iota(c)$。由于引理 20.3 的对称性，此定义不依赖对子树的排列。线性延拓后证明保乘法。对第二棵树 $T=B_c(T_1,\dots,T_j)$ 的顶点数归纳，同时允许第一棵树 $S$ 任意。$S\triangleright T$ 的项或者把 $S$ 作为根的新孩子，或者把它嫁接到某棵子树 $T_i$ 内。对前者应用定义得到 $M_{j+1}(F(T_1),\dots,F(T_j),F(S);\iota(c))$；对后者线性性与归纳假设给各项 $M_j(\dots,F(S)\triangleright F(T_i),\dots;\iota(c))$。这两类求和由 (20.3) 恰好等于 $F(S)\triangleright F(T)$。对第二棵树为单点的基础情形也正是 $j=0$ 的公式。故构造的 $F$ 为所需同态。

这一证明展示了如何在任何目标代数中解释树，而不需给树加人为的平面顺序。下一章将改用互不相同的顶点标签，进而证明根树的替换运算构成完整的 pre-Lie operad。

## 习题

<div data-mb-exercise="ch20-ex01">

先取单一颜色，令 $p$ 为单点，$q$ 为二顶点链。分别计算 $p\triangleright q$、$q\triangleright p$，以及对应 Lie 括号。

</div>

<div data-mb-exercise="ch20-ex02">

用三种互异颜色的单点表示 $x,y,z$，列出 $(x\triangleright y)\triangleright z$ 和 $x\triangleright(y\triangleright z)$ 的全部根树。直接辨认 $A(x,y,z)$ 与 $A(y,x,z)$ 相同的原因。

</div>

<div data-mb-exercise="ch20-ex03">

任意结合代数的原乘法自动满足左 pre-Lie 恒等式。证明向它求值时，$M_j$ 在 $j\ge2$ 时恒为零；进一步说明含分叉的根树在这种自由代数同态下必映为零，而不分叉链会映为什么。

</div>

<div data-mb-exercise="ch20-ex04">

在一元多项式 $k[s]$ 上（取 $k$ 特征零）定义 $f\triangleright g=f g'$。直接证明它为左 pre-Lie 代数，并从 (20.3) 推出 $M_j(f_1,\dots,f_j;g)$ 的导数公式。最后算出根的值为 $s^3$、两个孩子的值分别为 $s,s^2$ 的树的求值。

</div>

<div data-mb-exercise="ch20-ex05">

单一颜色时列出三、四顶点的所有非平面根树同构类。令 $f$ 为根有两个叶子的三点树，求 $p\triangleright f$。在特征二的域上，这个乘积发生什么变化？

</div>
