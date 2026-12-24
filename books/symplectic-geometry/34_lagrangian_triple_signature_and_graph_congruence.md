# 第三十四章　三张 Lagrange 平面之间的关系，怎样变成一个二次型

两个 Lagrange 平面是否横截，只能说明它们有没有共同的方向。加入第三张以后，即便三对都横截，还可能有一个带正负号的信息：在一个二维辛平面里，三条直线在射影方向圆上的次序不同，这个信息也会改变。高维中不用挑每条直线的角度，而是直接在三张子空间的直和上写出实二次型，再由正负惯性数之差记录它。关键是这个型即便在几张平面不横截时也仍然可以计算。

## 34.1 不依赖坐标的三元二次型

设 $(W,\omega)$ 是实 $2n$ 维辛向量空间（$n\ge1$），$L_0,L_1,L_2$ 是其三个 Lagrange 子空间。在**外直和** $L_0\oplus L_1\oplus L_2$ 上定义
$$
Q(x,y,z)=\omega(x,y)+\omega(y,z)+\omega(z,x),\qquad
\tau(L_0,L_1,L_2)=\operatorname{sgn}Q .
\tag{34.1}
$$
这里即使三张平面在 $W$ 中有重合方向，它们在外直和里也各有独立的参数；符号差 $\operatorname{sgn}$ 是实对称二次型的正惯性数减负惯性数，零方向不计。循环置换不改变 $Q$，交换两张平面则变成负型，因此 $\tau$ 是交替三元量。对三张平面同时施加同一个辛线性变换，$Q$ 保持不变，所以 $\tau$ 是辛不变量。

沿用 [Lagrange 图的坐标约定](20_lagrangian_grassmannian_and_maslov_crossing.md)，在 $W=\mathbb R^n_q\oplus\mathbb R^n_p$ 中写 $\omega((q,p),(q',p'))=q\cdot p'-p\cdot q'$，记 $H=\{p=0\}$、$N=\{q=0\}$。与 $N$ 横截的 Lagrange 平面恰写成 $L_S=\{(q,Sq)\}$，其中 $S$ 是实对称矩阵；对图上两向量直接代入 $\omega$ 就能验证对称条件。考虑 $(H,N,L_S)$，以 $x,y,z\in\mathbb R^n$ 分别参数化，得到
$$
Q=x\cdot y-y\cdot z-z\cdot Sx .
$$
令 $u=x-z,\ v=y-Sz$，保留 $z$，这是可逆线性变换，且 $Q=u\cdot v-z^{\mathsf T}Sz$。$u\cdot v$ 可改写成正负个数各为 $n$ 的平方和差，故
$$
\tau(H,N,L_S)=-\operatorname{sgn} S.
\tag{34.2}
$$
这个运算没有要求 $S$ 可逆：若 $S$ 有核，交叠的零方向保留下来，但仍不计入符号差。

## 34.2 三张都写成图，不要求差矩阵可逆

设三张平面都对竖直平面横截，分别写成 $L_A,L_B,L_C$。令 $D=B-A,\ E=C-B$，则 (34.1) 中的式子是
$$
Q=x^{\mathsf T}D y+y^{\mathsf T}E z-z^{\mathsf T}(D+E)x .
$$
取新的参数 $u=x+y-z,\ v=-x+y+z,\ w=x-y+z$。它们可反解出 $x=(u+w)/2,\ y=(u+v)/2,\ z=(v+w)/2$。因 $u,w$ 分别为 $x$ 加减 $y-z$，平方展开差给 $4x^{\mathsf T}D(y-z)$；$v,w$ 则为 $z$ 加减 $y-x$，同理给 $4z^{\mathsf T}E(y-x)$。相加得到
$$
4Q=u^{\mathsf T}D u+v^{\mathsf T}E v-w^{\mathsf T}(D+E)w .
$$
由惯性定律，正比例缩放和可逆实线性换元均不改符号差，故
$$
\tau(L_A,L_B,L_C)=\operatorname{sgn}(B-A)
+\operatorname{sgn}(C-B)+\operatorname{sgn}(A-C).
\tag{34.3}
$$
这是一个完全不需对矩阵取逆的恒等式。特别是相邻两图共享方向时，也不会因形式消元需要逆而丢掉定义。其非对称性来自差的顺序，不需要假设这三张对称矩阵彼此可交换。

## 34.3 有限多个平面总可以放进同一张图坐标

为了把 (34.3) 用到任意多个给定 Lagrange 平面上，须先找到一个同时与它们横截的 Lagrange 补空间。可以直接在现有任意标准辛坐标中寻找 $N_t=\{(q,tq)\}$。给定一张平面的列基矩阵写成 $\binom{X}{Y}$，它满列秩且 $X^{\mathsf T}Y=Y^{\mathsf T}X$。当且仅当 $Y-tX$ 奇异时，$N_t$ 与这张平面不横截。多项式 $\det(Y-tX)$ 不恒为零：代入复数 $t=i$，有
$$
(Y-iX)^*(Y-iX)=Y^{\mathsf T}Y+X^{\mathsf T}X
$$
为正定矩阵，故行列式非零。每张给定平面只排除有限个实 $t$，那么对有限多张，仍可选到一个未被排除的 $t$。用辛坐标把这张 $N_t$ 化为竖直平面，所有原来的平面皆能同时写成对称图。

最后还有一个不依赖图坐标的范围界。将 $Q$ 限制在前两个外直和分量，所得二次型只含交叉项 $\omega(x,y)$。把这份双线性配对化为秩标准型，即知其正负惯性数相等。加入第三个 $n$ 维分量后，正、负惯性数各至多比原来增加 $n$：任一正定（或负定）子空间与原来余维 $n$ 的子空间相交，维数至多损失 $n$。二者也各不减。因此 $|\tau|\le n$。反过来，取 $L_0,L_I,L_{2I}$，公式 (34.3) 给 $\tau=n$，所以这个界是可达的。

## 习题

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 令 $S=\operatorname{diag}(2,-3,0)$，计算 $\tau(H,N,L_S)$，并给出三元二次型的正、负、零惯性数。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 在 $n=1$ 的标准辛平面，取斜率分别为 $-2,0,3$ 的三张直线图。算其三元符号差，再分别循环置换和交换最后两张直线，比较结果。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 令 $A=0$、$B=\operatorname{diag}(1,0)$、$C=\begin{pmatrix}2&1\\1&1\end{pmatrix}$。求三份差矩阵的符号差，并给出 $\tau(L_A,L_B,L_C)$。其中哪些平面并不横截？

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 对 $H,N,L_{\operatorname{diag}(2,-1)}$，寻找 $N_t=\{(q,tq)\}$ 作为同时横截平面。写出被排除的全部实 $t$，给一个具体可用值。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 若三张平面两两横截，利用 (34.3) 及共横截图的存在，说明 $\tau$ 与 $n$ 同奇偶。再给出 $|\tau|=n$ 的例子并与一般范围界核对。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
