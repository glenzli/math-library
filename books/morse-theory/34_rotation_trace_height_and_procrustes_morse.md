# 第三十四章　只用两根轴转一点，怎样读出旋转群上的 Morse 指标

把一组带权坐标与旋转矩阵配对，可以测出两个对象对齐得有多好。若把这份配对限制在旋转群上，不是每个坐标矩阵方向都允许改变；真正的微小变动由两根轴之间的转动组成。在每一处临界点，这些平面转动竟然能把 Hessian 完全分开，还能把整个旋转群的模二 Betti 数一次数出来。

## 34.1 一个迹函数的临界点为什么全是对角符号

取 $D=\operatorname{diag}(d_1,\ldots,d_n)$，其中 $0<d_1<\cdots<d_n$，考虑
$$
F(Q)=-\operatorname{tr}(DQ),\qquad Q\in O^\epsilon(n)=\{Q\in O(n):\det Q=\epsilon\},
\quad \epsilon\in\{1,-1\}.
$$
当 $\epsilon=1$ 时就是 $SO(n)$；另一分支也可用同样的变分。在 $Q$ 处，每一切向都可写成 $QA$，其中 $A^{\mathsf T}=-A$，用曲线 $Qe^{tA}$ 实现。一次导数为 $-\operatorname{tr}(DQA)$，对所有反对称矩阵都为零，当且仅当 $S=DQ$ 对称。此时
$$
S^2=SS^{\mathsf T}=D^2.
$$
所以 $S$ 与 $D^2$ 交换。$D^2$ 的各特征空间都只有一维，$S$ 必须是对角矩阵，且其第 $i$ 个对角值是 $d_i$ 或 $-d_i$。反过来每个对角符号矩阵都满足临界条件。因此临界点为 $Q=\operatorname{diag}(s_i)$、$s_i=\pm1$、$\prod_i s_i=\epsilon$。行列式条件只限制一个符号，不改变各临界点的切空间维数。

## 34.2 在每一对轴上，较大权重那一端决定符号

沿 $Qe^{tA}$ 再求一次导数。因为已在临界点，该二次型就是 Hessian，不需要再纠正曲线的加速度。写 $a_{ij}=A_{ij}$（$i<j$），由 $(A^2)_{ii}=-\sum_{j\ne i}A_{ij}^2$ 得
$$
\operatorname{Hess}_Q F(QA,QA)
=-\operatorname{tr}(DQA^2)
=\sum_{i<j}(s_i d_i+s_j d_j)a_{ij}^2 .
\tag{34.1}
$$
每个系数非零，因为两权重大小不同；对于 $i<j$，其符号由 $s_jd_j$ 决定。因此 $F$ 是 Morse 函数，在该临界点的指标为
$$
\operatorname{ind}(Q)=\sum_{j:\,s_j=-1}(j-1).
\tag{34.2}
$$
决定指标的只有 $s_2,\ldots,s_n$；$s_1$ 由所在分支补定。这与对称矩阵参数产生的 Hessian 不同：旋转群的切坐标不会在单个轴上出现额外的对角变动，因此权重是 $j-1$ 而不是 $j$。

## 34.3 为什么这些临界点恰好够用

以每根坐标轴的反射 $R_j$ 作用在 $Q$ 上，取共轭 $Q\mapsto R_j Q R_j$。这些是互相交换的对合，保留分支和 $F$。共同固定点是与所有 $R_j$ 交换的正交矩阵，恰好是上面的对角符号矩阵。沿用[逐个对合的 Smith 不等式](33_lagrangian_grassmannian_smith_perfectness_and_orientation.md)，固定点总数 $2^{n-1}$ 不超过整个分支的模二 Betti 数之和。另一方面，Morse 不等式给每阶 Betti 数不超过同指标临界点数；后者的总数也正是 $2^{n-1}$。两边相等迫使每一阶都相等。因此
$$
\sum_i b_i(O^\epsilon(n);\mathbb F_2)t^i=\prod_{j=1}^{n-1}(1+t^j).
\tag{34.3}
$$
这里得到的是模二 Betti 数及这一个函数的模二完美性，并未从这个计数推出整数挠元或杯积乘法。

## 34.4 最好的一次刚性对齐落在哪个符号上

例如对可逆实矩阵 $B=UDV^{\mathsf T}$ 的奇异值分解，寻找离 $B$ 最近的旋转矩阵，等价于最大化 $\operatorname{tr}(B^{\mathsf T}Q)$，因为两者平方 Frobenius 范数的其他项固定。令 $W=U^{\mathsf T}QV$，该迹化为 $\operatorname{tr}(DW)$，而 $\det W=\det(UV^{\mathsf T})$。若此符号是正，所有符号取正最优；若是负，唯一最优是把最小奇异值所在的第一轴取负，其他全正。这是从临界点中直接比较损失：每个负号从全正迹扣去 $2d_i$，而负分支至少要有一个负号。允许反射与只允许旋转的区别，恰在这一笔扣款。

## 习题

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 取 $n=3$、$D=\operatorname{diag}(1,2,4)$。在 $SO(3)$ 中列出所有临界符号、临界值及指标。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 用 (34.2) 列出 $SO(4)$ 每个指标的临界点数。哪些不同的负号选择给出相同指标三？

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 对 $B=\operatorname{diag}(-1,2,5)$，求离它最近的旋转矩阵，及只允许旋转与允许任意正交矩阵时的平方距离之差。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 若改用 $+\operatorname{tr}(DQ)$ 为高度函数，临界点集合和各自指标怎样变化？为何 (34.3) 仍对同一个分支成立？

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 对 $n\ge3$，指出唯一的指标一临界符号（分别说明正负分支如何补 $s_1$）。从本章论证得 $b_1$ 是多少？能否只凭这一数值断定整系数 $H_1$ 的群结构？

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
