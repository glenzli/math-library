# 第二十六章　自由结合代数的 Hochschild 同调：一条循环单词留下什么

长度为三的单词 $xxy$ 有四个可以切开的空隙、三个可以标出的字母；将标出的字母放进左半或右半，得到两个相邻切口。这个最普通的线性差分，其实已经藏着自由结合代数的全部双模分解。再把两端连起来读，移动一个字母就成了旋转单词。这里的零次与一次同调是两种不同的对象：一个忘掉所选的起点，另一个要求所有起点的系数一致。

## 26.1　用相邻切口生成乘法的核

设 $k$ 为任意域，$V$ 为有限维 $k$ 向量空间，选一组字母基。自由结合代数是张量代数 $A=T_k(V)=\bigoplus_{m\ge0}V^{\otimes m}$；乘法接合两个单词，空词是单位。外侧的两个 $A$ 因子按通常左右乘法给出双模。定义乘法 $\mu(a\otimes c)=ac$ 及
$$
 \partial(a\otimes v\otimes c)=av\otimes c-a\otimes vc
 \qquad (a,c\in A,\ v\in V).
\tag{26.1}
$$

**定理 26.1（两项自由双模分解）。** 下列增广复形正合：
$$
 0\longrightarrow A\otimes_k V\otimes_k A
 \xrightarrow{\partial} A\otimes_k A\xrightarrow{\mu}A\longrightarrow0 .
\tag{26.2}
$$

**证明。** 两箭头均为双模态射。按乘接后得到的整词 $w$ 分组；每个箭头都保留整词。若 $|w|=m$，中间一项在这个分组中有 $m+1$ 个基切口 $c_0,\ldots,c_m$，下标表示左边已有几个字母；最右一项是由 $w$ 生成的一维空间。最左一项有 $m$ 个基向量，分别标出第 $i$ 个字母并把其前后记作左、右词。式（26.1）将它送到 $c_i-c_{i-1}$，$\mu$ 则把每个切口都送到同一个 $w$。

这些相邻差独立：若 $\sum_i\lambda_i(c_i-c_{i-1})=0$，先比较 $c_m$ 得 $\lambda_m=0$，再逐项向前。和为零的系数列也能用这些差写出；例如 $c_j-c_0$ 是前 $j$ 个差之和，所有这样的差张成 $\mu$ 的核。空词给出一条同构而左侧为零。各字分别处理后取直和，便得正合性。$A\otimes A$ 是一个自由双模，$A\otimes V\otimes A$ 由字母基给出有限个自由双模的直和，所以式（26.2）可用来算 Hochschild 同调。

## 26.2　切口合上以后，边界只旋转一个字母

令 $A^e=A\otimes_k A^{\mathrm{op}}$。取右 $A^e$ 模 $A$ 的作用为 $b\cdot(a\otimes c^{\mathrm{op}})=cba$。按[第二十四章](24_hochschild_homology_and_connes_operator.md)的 $\operatorname{Tor}^{A^e}(A,A)$ 口径，用它张量双模分解。识别
$$
 b\otimes_{A^e}(a\otimes v\otimes c)\longmapsto cba\otimes v,
 \qquad
 b\otimes_{A^e}(a\otimes c)\longmapsto cba ,
$$
边界变为 $b\otimes v\mapsto bv-vb$。在正长度 $m$ 上，再识别 $A_{m-1}\otimes V$ 与 $A_m$（把字母接到右边）。令 $\rho$ 把末字母移到最前，则该长度的链复形正是
$$
 A_m\xrightarrow{1-\rho}A_m ,
 \qquad\text{左列在同调次数 }1,\ \text{右列在同调次数 }0.
\tag{26.3}
$$

**推论 26.2（循环词计数）。** 对 $m\ge1$，$HH_0(A)$ 的长度 $m$ 部分，每个旋转轨道给一个基类；$HH_1(A)$ 的同长度部分，每个轨道给一个由轨道各词之和生成的基向量。长度零只有 $HH_0(A)$ 的一个方向 $k$，而 $HH_i(A)=0$ 对 $i\ge2$。

**证明。** 在轨道张成的向量空间里，$1-\rho$ 的像是相邻旋转词的差。这些差使所有同轨道的词在余核里相等，且系数和给一个非零的余核泛函。核中的向量必须在一次旋转下不变，即各个词的系数相等，因此由轨道和张成。固定空间的这个具体计算不需要除以轨道大小，正特征也成立。其余陈述由式（26.3）的次数范围与空词得到。

例如 $xyxy$ 的轨道只有 $xyxy$ 和 $yxyx$，虽然转四次才把四个可能被标出的位置都走过。零次类是 $[xyxy]=[yxyx]$，一次向量则是 $xyxy+yxyx$。两个对象都按同一个轨道计数，但把一次向量直接投到零次余核时会乘 $2$；在特征二甚至会变成零。

## 26.3　比较正规化 bar 链时，标记每一个字母

设 $w=v_1\cdots v_m$，令 $w_{<i}=v_1\cdots v_{i-1}$、$w_{>i}=v_{i+1}\cdots v_m$，定义
$$
 \nabla w=\sum_{i=1}^m w_{<i}\otimes v_i\otimes w_{>i}.
\tag{26.4}
$$
空词的值为零。按被选字母落在左词还是右词，立即得到 $\nabla(wz)=(\nabla w)z+w\nabla z$，左右乘法用外侧双模作用。

**命题 26.3（由 bar 到小复形的比较）。** 从正规化双模 bar 分解到式（26.2）的链映射，在次数零取恒等，在次数一取 $a[w]c\mapsto a(\nabla w)c$，在更高次数取零。张量后它在 Hochschild 同调上给同构，且次数一作用写为
$$
 \pi_1(a_0[w])=\sum_{i=1}^m w_{>i}a_0w_{<i}\otimes v_i .
\tag{26.5}
$$

**证明。** 正规化 bar 中 $w$ 只在模掉常数后使用，所以 $\nabla(1)=0$ 保证定义不受代表影响。式（26.1）作用于 $\nabla w$ 后，相邻切口互相抵消，余下 $w\otimes1-1\otimes w$，正是 bar 的次数一边界。次数二的边界为 $aw[z]c-a[wz]c+a[w]zc$；次数一映射将这三个项送到零的和，这是刚才的 Leibniz 式。更高次两边都为零。两条自由双模分解上这个比较都提升 $A$ 的恒等，并由[投射分解的链比较](04_projective_and_injective_resolutions.md)互为同伦逆（另取一个提升恒等的反向链映射，两个复合都同伦于恒等）。张量保持这些链同伦，故给出同调同构。最后把外侧右词移到左乘位置，正得到式（26.5）。

例如取 $a_0=xy,w=yx$。两次标记给 $xxy\otimes y$ 与 $xyy\otimes x$。识别成整词后是 $xxyy+xyyx$，其边界为 $xyyx-yxxy$，和正规化 Hochschild 边界的交换子相同。下一章会在 $a_0=1$ 时使用这份比较，读出 Connes 算子怎样把每一次可能的循环起点都数进去。

可对照 [Jean-Louis Loday，《Cyclic Homology》自由张量代数的小复形一节](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/loday-book.pdf#page=106)。

## 习题

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 对 $w=xyx$ 写出四个切口和三个标记的边界，再求将 $c_3-c_0$ 写成这些边界的系数。指出哪个箭头把所有四个切口识别成同一词。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 自由代数 $k\langle x,y\rangle$ 在长度二的 $HH_0,HH_1$ 各有多少维？分别写真正的基，不只写两个数。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 对有 $d$ 个字母的长度 $m$ 单词，按旋转不动的单词数推导轨道个数 $\frac1m\sum_{j=0}^{m-1}d^{\gcd(m,j)}$，并计算 $d=2,m=4$。这里的除法在整数计数中理解。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 取正规化 Hochschild 一次链 $y[xxy]$，用式（26.5）写其像，直接将像作边界，再与原链的边界比较。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 在特征二中使用 $xy,yx$ 的轨道，证明 $HH_1$ 的轨道和仍非零，但这个向量作为零次链在 $HH_0$ 中为零。写出两次链上 $1-\rho$ 的矩阵。

</div>

[核对本章题解](SOLUTIONS.md#第二十六章)
