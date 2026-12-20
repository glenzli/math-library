# 第三章　粗网格为什么能从能量里消掉一个正交分量

设想细网格上有两个未知量，而粗网格送回来的修正只许动第一个。最直接的想法是把第一个误差分量清零，第二个照旧。可是，两个未知量若在方程里相互耦合，误差的能量就可能含有两个分量的乘积。这样一来，第一个分量留有误差，反倒可能让总能量更小。既然只能沿某些方向改动，怎样知道已经改到了最好？

前一章从差分 Jacobi 迭代的平滑现象出发，先看高频误差为什么容易衰减，再问为什么还要把误差交给粗网格。第 2.2 节问粗网格该解哪个方程，第 2.3 节问校正之后还剩什么。现在不必再区分波的频率：只要知道粗网格允许沿哪些方向改动，就能说明它消掉的是哪个分量。这里的“正交”并不是坐标平面里通常所说的垂直。

## 3.1 用什么衡量校正的好坏

把细网格未知量排成列向量。设 $n\ge 1$，$A\in\mathbb R^{n\times n}$ 对称正定，$b\in\mathbb R^n$。若 $Av=0$，则 $v^{\mathsf T}Av=0$，由正定性得到 $v=0$。所以方阵 $A$ 可逆，$Ax_\ast=b$ 有唯一解 $x_\ast$。

沿用第 2.2 节的残差校正记法：当前近似为 $x\in\mathbb R^n$，误差为 $e=x_\ast-x$，可计算的残差为 $r=b-Ax=Ae$。若把修正 $w$ 加到 $x$ 上，新误差就是 $e-w$。要比较两个修正，得先决定怎样量这个剩余误差。

**定义 3.1（能量内积与正交补）。** 设 $A\in\mathbb R^{n\times n}$ 对称正定。对任意 $u,v\in\mathbb R^n$，定义
$$
\langle u,v\rangle_A=u^{\mathsf T}Av,\qquad
\|v\|_A=\sqrt{v^{\mathsf T}Av},\qquad
E(v)=\tfrac12\|v\|_A^2.
$$
前两项分别是能量内积及其诱导的范数，$E(v)$ 称为 $v$ 的能量。矩阵乘法给出双线性，$A$ 的对称性给出内积的对称性，正定性保证非零向量与自身的内积为正。对任意线性子空间 $S\subseteq\mathbb R^n$，定义它的 $A$-正交补为
$$
S^{\perp_A}=\{v\in\mathbb R^n:\langle w,v\rangle_A=0\ \text{对每个 }w\in S\}.
$$

这把尺子来自方程本身。令 $J(y)=\tfrac12 y^{\mathsf T}Ay-b^{\mathsf T}y$。把 $y=x_\ast+h$ 代入并展开，关于 $h$ 的一次项是 $h^{\mathsf T}(Ax_\ast-b)=0$，所以
$$
J(x_\ast+h)-J(x_\ast)=\tfrac12 h^{\mathsf T}Ah.
$$
因此 $J(x+w)-J(x_\ast)=E(e-w)$。在允许的修正中把 $J$ 降到最低，就是把剩余误差的能量降到最低。这也解释了为什么不能只看某个误差坐标有多大：$A$ 的非对角项会让不同坐标共同影响能量。

设延拓矩阵（prolongation）为 $P\in\mathbb R^{n\times m}$，其中 $m$ 是非负整数。它把粗系数 $c\in\mathbb R^m$ 送回细网格，得到修正 $Pc$。所有允许的修正组成粗空间
$$
S=\operatorname{im}P=\{Pc:c\in\mathbb R^m\}.
$$
$P$ 的每一列是一个单位粗坐标送回的方向，但实际校正可以把这些方向组合起来。没有粗坐标时，$\mathbb R^0$ 只有零向量，相应的粗空间是 $\{0\}$。

加上 $Pc$ 后，细网格残差变为 $r-APc$。用 $P^{\mathsf T}$ 限制新残差，就是用 $P$ 的每一列与它做普通点积。要求这些点积都为零，得到 Galerkin 粗方程
$$
Bc=P^{\mathsf T}r,\qquad B=P^{\mathsf T}AP.
\tag{3.1}
$$
这里用的是通常的转置；从误差到残差的关系 $r=Ae$ 已经带来了矩阵 $A$。关键是精确满足式（3.1），而不是只把某个较小的方程解到近似为止。

## 3.2 满列秩时，粗方程挑出正交分量

先让 $P$ 的列彼此独立。这样，同一个细网格修正不可能由两组不同的粗系数给出。接下来要看的，是粗方程挑中的修正有什么特别之处。

**命题 3.2（Galerkin 粗校正的正交分解）。** 设 $n,m$ 为正整数，$1\le m\le n$，$A\in\mathbb R^{n\times n}$ 对称正定，$P\in\mathbb R^{n\times m}$ 满列秩，$S=\operatorname{im}P$。对任意 $e\in\mathbb R^n$，取 $r=Ae$，则式（3.1）有唯一解 $c$。令 $z=Pc$、$e^+=e-z$，则
$$
e=z+e^+,\qquad z\in S,\qquad e^+\in S^{\perp_A},
$$
且满足这两个归属条件的分解唯一。对每个 $w\in S$，
$$
\|e-w\|_A^2=\|e^+\|_A^2+\|z-w\|_A^2.
\tag{3.2}
$$
因此 $z$ 是使 $\|e-w\|_A$ 最小的唯一 $w\in S$。取 $w=0$，可知误差能量恰好减少 $E(z)$。

**证明。** 由 $A$ 的对称性，$B=P^{\mathsf T}AP$ 对称。任取非零 $d\in\mathbb R^m$，满列秩保证 $Pd\ne0$，于是
$$
d^{\mathsf T}Bd=(Pd)^{\mathsf T}A(Pd)>0.
$$
因此 $B$ 的核只有零向量；它是方阵，故式（3.1）有唯一解。

代入 $r=Ae$，粗方程等价于 $P^{\mathsf T}A(e-Pc)=0$。任取 $w\in S$，写成 $w=Pd$。按定义 3.1，
$$
\langle w,e-Pc\rangle_A=d^{\mathsf T}P^{\mathsf T}A(e-Pc)=0.
$$
反过来，若 $e-Pc\in S^{\perp_A}$，上式对每个 $d\in\mathbb R^m$ 都为零；让 $d$ 逐个取坐标单位向量，便得到 $P^{\mathsf T}A(e-Pc)=0$。这个等价只用到了 $P$ 的列张成 $S$，没用到列独立。

若有两个满足条件的分解，它们在 $S$ 中的分量之差也在 $S^{\perp_A}$ 中。这个差向量与自身的 $A$-内积为零，正定性迫使它为零。因此两个分解相同。最后，对 $w\in S$，把 $e-w$ 写成 $e^++(z-w)$。由于 $z-w\in S$，展开范数平方时交叉项为零，得到式（3.2）。右边第二项仅在 $w=z$ 时为零，故最优修正唯一。

把命题 3.2 写成算子形式，送回的修正是 $\Pi_P e$，留下的误差是 $(I_n-\Pi_P)e$，其中
$$
\Pi_P=P(P^{\mathsf T}AP)^{-1}P^{\mathsf T}A.
$$
命题中的唯一分解说明，$\Pi_P$ 在 $S$ 上是恒等，在 $S^{\perp_A}$ 上为零，所以 $\Pi_P^2=\Pi_P$。对任意 $u,v\in\mathbb R^n$，利用两者的正交分解还有
$$
\langle\Pi_Pu,v\rangle_A
=\langle\Pi_Pu,\Pi_Pv\rangle_A
=\langle u,\Pi_Pv\rangle_A.
$$
这就是 $\Pi_P$ 在能量内积下的自伴性，矩阵形式为 $\Pi_P^{\mathsf T}A=A\Pi_P$。因此 $\Pi_P$ 是投到粗空间上的 $A$-正交投影，而误差传播算子 $I_n-\Pi_P$ 投到它的 $A$-正交补上。

校正并不总能严格降低能量。由式（3.2）取 $w=0$，能量不变恰好发生在 $z=0$、也就是 $e\in S^{\perp_A}$ 时。第一次校正留下的误差已经在这个正交补里。因此即使它非零，立刻再做一次相同的精确粗校正也不会改变它。

**例 3.3（新残差与粗方向垂直，剩余误差未必如此）。** 取
$$
A=\begin{pmatrix}3&1&0\\1&2&1\\0&1&3\end{pmatrix},
\qquad
P=\begin{pmatrix}1&0\\0&1\\1&1\end{pmatrix},
\qquad
x=0,\qquad b=\begin{pmatrix}0\\1\\3\end{pmatrix}.
$$
计算粗校正与剩余误差，并核对正交性和能量变化。

**解。** 对 $v=(v_1,v_2,v_3)^{\mathsf T}$，有
$$
v^{\mathsf T}Av=2v_1^2+2v_3^2+(v_1+v_2)^2+(v_2+v_3)^2.
$$
右边为零会迫使三个坐标都为零，所以 $A$ 对称正定。$P$ 的前两行构成单位矩阵，故它满列秩。这里 $r=b$，而 $b$ 是 $A$ 的第三列，所以原误差为 $e=(0,0,1)^{\mathsf T}$。

将 $r$ 限制到粗网格上并组装粗矩阵，得到
$$
P^{\mathsf T}AP=\begin{pmatrix}6&5\\5&7\end{pmatrix},
\qquad
P^{\mathsf T}r=\begin{pmatrix}3\\4\end{pmatrix}.
$$
粗矩阵的行列式为 $17$，解得 $c=(1,9)^{\mathsf T}/17$。于是
$$
z=\frac1{17}\begin{pmatrix}1\\9\\10\end{pmatrix},
\qquad
e^+=\frac1{17}\begin{pmatrix}-1\\-9\\7\end{pmatrix},
\qquad
Ae^+=\frac1{17}\begin{pmatrix}-12\\-12\\12\end{pmatrix}.
$$
新残差 $Ae^+$ 与 $P$ 的两列做点积都得零，但 $P^{\mathsf T}e^+=(6,-2)^{\mathsf T}/17$。也就是说，剩余误差与粗空间是 $A$-正交的，却不是欧氏正交的。再算范数平方：
$$
\|e\|_A^2=3,\qquad
\|z\|_A^2=c^{\mathsf T}P^{\mathsf T}r=\frac{39}{17},
\qquad
\|e^+\|_A^2=(e^+)^{\mathsf T}Ae^+=\frac{12}{17}.
$$
后两项恰好加成第一项。粗校正消掉的是能量里的一个正交分量，不是误差向量里的几个坐标。

## 3.3 粗基有冗余时，校正由像空间决定

所谓粗坐标，未必是在一组基下的坐标。如果新添的列已经能用原来的列拼出，粗网格并没有多出一个可改动的方向，但粗方程多了一个未知量。这时应当放弃的是求逆的写法，而不是原来的粗空间。

**例 3.4（反例：多写一列，粗矩阵就可能不可逆）。** 沿用例 3.3 的 $A,r$，记原来两列为 $p_1,p_2$。把延拓矩阵换成 $\widehat P=[\,p_1\ \ p_2\ \ p_1+p_2\,]$。它与 $P$ 有相同的像空间，但新的粗矩阵不可逆。

**计算。** 由例 3.3 的粗矩阵和右端可得
$$
\widehat P^{\mathsf T}A\widehat P=
\begin{pmatrix}6&5&11\\5&7&12\\11&12&23\end{pmatrix},
\qquad
\widehat P^{\mathsf T}r=\begin{pmatrix}3\\4\\7\end{pmatrix}.
$$
第三行是前两行之和，右端也满足同样的关系。若粗系数为 $(d_1,d_2,d_3)^{\mathsf T}$，前两式正是例 3.3 的方程，只是把原来的两个未知量换成了 $d_1+d_3$ 和 $d_2+d_3$。所以全部解为
$$
(d_1,d_2,d_3)=(1/17-t,\ 9/17-t,\ t),\qquad t\in\mathbb R.
$$
$t$ 虽可任取，送回的向量却固定为 $p_1/17+9p_2/17$。不唯一的是粗系数，不是细网格上的修正。

**命题 3.5（像空间校正与冗余表示不变性）。** 设 $n\ge1$、$m\ge0$ 为整数，$A\in\mathbb R^{n\times n}$ 对称正定，$P\in\mathbb R^{n\times m}$ 任意。记 $S=\operatorname{im}P$、$k=\dim S$。对任意 $e\in\mathbb R^n$，取 $r=Ae$。若 $k>0$，任取列向量构成 $S$ 的一组基的矩阵 $Q\in\mathbb R^{n\times k}$，令
$$
z=Q(Q^{\mathsf T}AQ)^{-1}Q^{\mathsf T}r.
\tag{3.3}
$$
若 $k=0$，令 $z=0$。则 $z$ 是唯一满足 $z\in S$ 且 $e-z\in S^{\perp_A}$ 的向量，式（3.2）仍成立，其中 $e^+=e-z$。

对原矩阵 $P$，式（3.1）始终有解，其解恰为满足 $Pc=z$ 的所有 $c$。任取一个解 $c_0$，全体解为 $c_0+\ker P$，并且 $\ker(P^{\mathsf T}AP)=\ker P$。对于同一个 $A$ 和 $e$，任意两个像空间相同的延拓矩阵，不论列数和冗余情况如何，都给出相同的修正和剩余误差。

**证明。** 若 $k>0$，$Q$ 的列独立，$1\le k\le n$，且式（3.3）的右端使用的是 $Q^{\mathsf T}r=Q^{\mathsf T}Ae$。因此命题 3.2 可用于 $Q$，给出所述正交分解和式（3.2）。若 $k=0$，唯一允许的修正是零向量，所有误差都与零子空间正交；式（3.2）的两边都等于 $\|e\|_A^2$。

对任意 $c\in\mathbb R^m$，命题 3.2 证明中关于限制残差的等价关系不要求列独立。因此
$$
P^{\mathsf T}APc=P^{\mathsf T}r
\quad\Longleftrightarrow\quad
e-Pc\in S^{\perp_A}
\quad\Longleftrightarrow\quad
Pc=z.
$$
最后一步用到了正交分解的唯一性。由于 $z\in\operatorname{im}P$，至少存在一个 $c_0$ 满足 $Pc_0=z$。而 $Pc=z$ 等价于 $P(c-c_0)=0$，这就给出了全部解。

若 $Pd=0$，则 $P^{\mathsf T}APd=0$。反过来，若 $P^{\mathsf T}APd=0$，左乘 $d^{\mathsf T}$ 得 $(Pd)^{\mathsf T}A(Pd)=0$，由正定性得到 $Pd=0$。所以两个核相等。最后，刻画 $z$ 的条件只涉及 $A,e,S$；换一个仍有同样像空间的矩阵，唯一的 $z$ 不会变。

纸笔计算时，可以从 $P$ 的列中删去能由其他列线性表示的列，直到留下独立的一组。这给出式（3.3）所需的 $Q$，每次删除都不改变像空间。要分清的是，删去冗余列与丢失一个独立方向并非一回事：若粗空间真变小了，原来恰好属于粗空间、现在却不属于的误差，就不能再被全部消去。两个极端也由此可见：$S=\{0\}$ 时什么也不校正；$S=\mathbb R^n$ 时误差全部消去，即使表示这个空间的列有冗余。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 设
$$
A=\begin{pmatrix}4&2\\2&3\end{pmatrix},\qquad
P=\begin{pmatrix}1\\0\end{pmatrix},\qquad
x=0,\qquad b=\begin{pmatrix}8\\8\end{pmatrix}.
$$
验证 $A$ 对称正定，从残差算出 Galerkin 修正 $z$，再求剩余误差 $e^+$。分别计算不校正、只把误差的第一个坐标清零、采用 Galerkin 校正这三种情形下的误差能量。核对 $P^{\mathsf T}Ae^+$ 与 $P^{\mathsf T}e^+$。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 取 $A=\operatorname{diag}(1,2,4)$，$e=(1,0,0)^{\mathsf T}$，并令
$$
p=(1,1,0)^{\mathsf T},\qquad q=(0,1,1)^{\mathsf T},\qquad
P=[\,p+q\ \ 2p-q\ \ q\ \ p-q\,].
$$
给出 $\operatorname{im}P$ 的一组基，不对四阶粗矩阵求逆，算出修正与剩余误差。写出原粗方程的全部系数解。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 设 $A\in\mathbb R^{n\times n}$ 对称正定，$S_1\subseteq S_2\subseteq\mathbb R^n$ 是两个线性子空间。对任意 $e\in\mathbb R^n$，记 $z_i$ 为用 $S_i$ 对 $e$ 作精确粗校正时送回的向量。证明
$$
\|e-z_1\|_A^2-\|e-z_2\|_A^2=\|z_2-z_1\|_A^2.
$$
对给定的 $e$，何时扩大粗空间并不进一步降低能量？若先用 $S_1$ 校正，再用 $S_2$ 校正第一次留下的误差，第二次送回的向量是什么？

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 设 $A\in\mathbb R^{n\times n}$ 对称正定，$P\in\mathbb R^{n\times m}$ 满列秩，$1\le m\le n$。对给定误差 $e$，记 $B=P^{\mathsf T}AP$、$d=P^{\mathsf T}Ae$，并令 $c_\ast$ 为 $Bc_\ast=d$ 的精确解。现只得到近似粗解 $\widetilde c$，其粗残差为 $g=d-B\widetilde c$。证明
$$
\|e-P\widetilde c\|_A^2
=\|e-Pc_\ast\|_A^2+g^{\mathsf T}B^{-1}g.
$$
给出这次近似校正不增加误差能量的充要条件。若 $d\ne0$ 且 $\widetilde c=\alpha c_\ast$，哪些 $\alpha\in\mathbb R$ 能严格降低能量？

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 去掉正定性，但保留对称、可逆以及延拓矩阵满列秩。取
$$
A=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
P=\begin{pmatrix}1\\0\end{pmatrix},\qquad
e=\begin{pmatrix}s\\t\end{pmatrix}.
$$
对哪些 $s,t$，方程 $P^{\mathsf T}APc=P^{\mathsf T}Ae$ 无解？何时有解，修正 $Pc$ 是否唯一？把 $P$ 换成同一像空间的另一组基能否改变这些结论？指出命题 3.2 的证明在此例中哪一步失效。

</div>
