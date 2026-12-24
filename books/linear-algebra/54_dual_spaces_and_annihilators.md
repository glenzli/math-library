# 第五十四章　对偶空间与湮灭子：用线性测量描述子空间与商空间

上一章借助像和核的相对位置研究秩。本章改用另一个同样基本的视角：一个线性泛函输出一个标量，可以用来检测给定方向是否存在。有限维空间的子空间由一组线性齐次方程完全刻画；这些方程组成了对偶空间中的一个子空间，即湮灭子。借助对偶基、双对偶、限制与下降，我们将证明这个对应怎样交换交与和，以及为什么子空间与商空间在对偶的一侧互换。这里使用的是纯代数对偶，不预设内积或复共轭。

## 54.1 对偶空间及坐标基

固定一个有限维 $\mathbb F$-向量空间 $V$，$\mathbb F=\mathbb R$ 或 $\mathbb C$，记 $\dim V=n$。其对偶空间定义为
$$
V^*=\operatorname{Hom}_{\mathbb F}(V,\mathbb F),
$$
元素为从 $V$ 到底域的线性泛函，按逐点加法和数乘形成向量空间。即使底域是复数，这里也要求 $\mathbb C$-线性，而不是共轭线性。

取 $V$ 的一组基 $e_1,\dots,e_n$。对每个 $1\le i\le n$，定义 $e^i\in V^*$ 使
$$
e^i\left(\sum_{j=1}^n x_j e_j\right)=x_i.
$$
则 $e^i(e_j)=\delta_{ij}$。这些称为给定基的对偶基。

**命题 54.1（对偶基展开）。** 对任意 $\varphi\in V^*$，有唯一展开
$$
\varphi=\sum_{i=1}^n \varphi(e_i)e^i.
$$
因此 $\dim V^*=n$。

**证明。** 对任意向量 $v=\sum_i x_i e_i$，线性性给 $\varphi(v)=\sum_i x_i\varphi(e_i)$，而右侧泛函施加到 $v$ 也给同样数值。因此两个泛函相等。若 $\sum_i c_i e^i=0$，施加到 $e_j$ 即得 $c_j=0$，故展开唯一。$\square$

例如若 $V=\mathbb R^2$，取基 $e_1=(1,1)^\mathsf T,e_2=(1,-1)^\mathsf T$，则新的两个对偶基泛函在标准坐标中为 $(x,y)\mapsto (x+y)/2,(x,y)\mapsto(x-y)/2$。新基向量不是标准单位向量，不能简单用各自转置代替新对偶基；实际需要满足全部配对 $e^i(e_j)=\delta_{ij}$。

还有一个不需要选择基的自然映射。

**命题 54.2（双对偶识别）。** 定义 $J_V:V\to V^{**}$，对每个 $v\in V$ 规定
$$
J_V(v)(\varphi)=\varphi(v),\qquad \varphi\in V^*.
$$
则 $J_V$ 为线性同构。

**证明。** 对固定 $v$，右侧对 $\varphi$ 线性，确实定义了 $V^{**}$ 中的元素；该定义对 $v$ 也线性。若 $v\ne0$，在任一基下至少有一个坐标不为零，取相应的对偶基泛函即得 $\varphi(v)\ne0$，因此 $J_V(v)\ne0$。所以 $J_V$ 单射。又由命题 54.1 应用两次，有 $\dim V^{**}=\dim V$，故 $J_V$ 为同构。$\square$

任意基都能构造某个 $V\cong V^*$，但这些识别一般依赖基；$J_V$ 的定义只用评价配对，没有任何这种选择。

## 54.2 湮灭子刻画全部齐次约束

固定子空间 $U\subseteq V$，定义它在 $V^*$ 中的湮灭子
$$
U^\circ=\{\varphi\in V^*: \text{对所有 }u\in U,\;\varphi(u)=0\}.
$$
同样，对任意子空间 $L\subseteq V^*$，定义它在 $V$ 中的公共零空间
$$
L_\circ=\{v\in V: \text{对所有 }\varphi\in L,\;\varphi(v)=0\}.
$$
上、下标记用来提醒这两个集合位于不同空间，二者不是自动依赖内积的正交补。

**定理 54.3（湮灭子的维数与双重作用）。** 对上述子空间，有
$$
\begin{aligned}
\dim U^\circ&=n-\dim U,& (U^\circ)_\circ&=U,\\
\dim L_\circ&=n-\dim L,& (L_\circ)^\circ&=L.
\end{aligned}
$$

**证明。** 设 $\dim U=r$，先取 $U$ 的基 $e_1,\dots,e_r$，再延拓成 $V$ 的基 $e_1,\dots,e_n$。一个泛函 $\varphi$ 在 $U$ 上为零当且仅当 $\varphi(e_i)=0$ 对 $1\le i\le r$ 均成立。利用对偶基展开可得 $U^\circ=\operatorname{span}(e^{r+1},\dots,e^n)$，所以维数为 $n-r$。一个向量被所有这些对偶基泛函消去当且仅当其第 $r+1$ 到第 $n$ 个坐标全零，亦即该向量在 $U$ 中，因此 $(U^\circ)_\circ=U$。

对 $L\subseteq V^*$，将刚才的结论应用于空间 $V^*$ 及其子空间 $L$。$L$ 的湮灭子原本位于 $V^{**}$ 中，通过 $J_V$ 识别，其条件 $J_V(v)(\varphi)=0$ 对所有 $\varphi\in L$ 成立，恰好就是 $v\in L_\circ$。由双对偶同构把维数和双重湮灭关系转回 $V,V^*$，得到后两个式子。$\square$

这告诉我们：每个子空间既可由一组生成向量给出，也可由余维数个线性无关的齐次方程给出，而且全体在它上面恒为零的线性方程张成一个确定的约束空间。

**推论 54.4（和与交互换）。** 对任意子空间 $U,W\subseteq V$，
$$
(U+W)^\circ=U^\circ\cap W^\circ,\qquad
(U\cap W)^\circ=U^\circ+W^\circ.
$$

**证明。** 一个泛函在 $U+W$ 上为零，当且仅当它同时在 $U,W$ 上为零，直接得到第一式。第二式右侧每个元素都在 $U\cap W$ 上为零，所以右侧包含于左侧。又由第一式、定理 54.3 和子空间维数公式，
$$
\begin{aligned}
\dim(U^\circ+W^\circ)
&=(n-\dim U)+(n-\dim W)
  -(n-\dim(U+W))\\
&=n-\dim(U\cap W).
\end{aligned}
$$
此值正是 $\dim((U\cap W)^\circ)$，包含和同维共同给出相等。$\square$

## 54.3 线性映射的对偶：方向反转与矩阵转置

设 $A:V\to W$ 为有限维线性空间之间的线性映射。定义它的代数对偶映射
$$
A^\vee:W^*\to V^*,\qquad
A^\vee(\psi)=\psi\circ A.
$$
方向反转是因为要先将 $V$ 中的向量通过 $A$ 送到 $W$，之后才可用 $W$ 上的泛函 $\psi$ 测量。用符号 $\vee$ 区别于在内积空间中常用 $*$ 表示的伴随算子。

**命题 54.5（对偶映射的矩阵及复合）。** 设 $A$ 在 $V,W$ 的指定基中的矩阵为 $M$。则 $A^\vee$ 在相应对偶基中的矩阵为 $M^\mathsf T$，不含复共轭。对任意第二个线性映射 $B:W\to Z$ 有 $(BA)^\vee=A^\vee B^\vee$。

**证明。** 设基为 $(e_j)_{j=1}^{n}$ 和 $(f_i)_{i=1}^{m}$，写 $Ae_j=\sum_{i=1}^m M_{ij}f_i$。对固定 $i,j$，
$$
(A^\vee f^i)(e_j)=f^i(Ae_j)=M_{ij}.
$$
所以 $A^\vee f^i=\sum_j M_{ij}e^j$，其第 $i$ 列是原矩阵的第 $i$ 行转置。对于任意 $\eta\in Z^*$，有
$$
(BA)^\vee(\eta)=\eta\circ B\circ A
=A^\vee(B^\vee(\eta)).
$$
故复合反序。$\square$

**定理 54.6（像、核的对偶描述）。** 有
$$
\ker A^\vee=(\operatorname{ran}A)^\circ,\qquad
\operatorname{ran}A^\vee=(\ker A)^\circ.
$$
特别地 $\operatorname{rank}A^\vee=\operatorname{rank}A$。

**证明。** $\psi\in W^*$ 满足 $A^\vee\psi=0$ 当且仅当 $\psi(Av)=0$ 对每个 $v\in V$ 都成立，亦即 $\psi$ 在 $\operatorname{ran}A$ 上为零，这证明第一式。由秩–零度与定理 54.3，
$$
\operatorname{rank}A^\vee
=\dim W-\dim(\operatorname{ran}A)^\circ
=\operatorname{rank}A.
$$
任何 $A^\vee\psi$ 在 $\ker A$ 上都为零，因此 $\operatorname{ran}A^\vee\subseteq(\ker A)^\circ$。右边空间的维数由定理 54.3 等于 $\dim V-\dim\ker A=\operatorname{rank}A$。两边同维，得第二式。$\square$

从而 $A$ 的满射性等价于 $A^\vee$ 的单射性，$A$ 的单射性等价于 $A^\vee$ 的满射性。矩阵的行秩与列秩相等也可从此得到：原矩阵的列秩是 $\operatorname{rank}A$，其行秩则是转置矩阵的列秩，即 $\operatorname{rank}A^\vee$。

## 54.4 子空间与商空间如何在对偶下互换

令 $i:U\hookrightarrow V$ 为包含映射，$q:V\to V/U$ 为商映射。商空间中的向量记为 $v+U$；同一个陪集可有不同代表元 $v$。

**定理 54.7（限制与下降）。** 包含映射和商映射给出
$$
i^\vee:V^*\to U^*,\quad i^\vee(\varphi)=\varphi|_U,
\qquad
q^\vee:(V/U)^*\to V^*,\quad q^\vee(\lambda)=\lambda\circ q.
$$
其中 $i^\vee$ 是满射且核为 $U^\circ$；$q^\vee$ 为单射且像为 $U^\circ$。因此有自然同构
$$
(V/U)^*\cong U^\circ,\qquad
V^*/U^\circ\cong U^*.
$$

**证明。** 限制映射的核恰是所有在 $U$ 上为零的泛函。给任意 $\rho\in U^*$，选 $U$ 的一组基并延拓为 $V$ 的基。在原有基向量上规定泛函值为 $\rho$ 所取的值，在新补入基向量上规定为零，即得到 $V^*$ 中的一个泛函 $\varphi$ 满足 $\varphi|_U=\rho$，所以限制满射。线性映射的商同构定理给第二个同构。

再考虑商映射的对偶。因为 $q$ 满射，$\lambda_1\circ q=\lambda_2\circ q$ 蕴含 $\lambda_1=\lambda_2$，故 $q^\vee$ 单射。其像中的泛函都在 $U$ 上为零，因为对 $u\in U$ 有 $q(u)=0$。反过来给 $\varphi\in U^\circ$，定义
$$
\lambda(v+U)=\varphi(v).
$$
若 $v+U=w+U$，则 $v-w\in U$，所以 $\varphi(v-w)=0$，该定义与代表元的选择无关。它显然线性且满足 $\lambda\circ q=\varphi$，故 $q^\vee$ 的像恰为 $U^\circ$。得到第一个同构。$\square$

整个关系也可以用短正合列写成
$$
0\longrightarrow(V/U)^*
\xrightarrow{q^\vee}V^*
\xrightarrow{i^\vee}U^*
\longrightarrow0,
$$
这里的“正合”逐处表示前一映射的像等于后一映射的核。其几何意义是：与 $U$ 中内部坐标有关的测量通过限制保留下来，与这些坐标无关的测量恰能下降到商空间。两个同构的定义没有选择补空间；只有若要选一个特定的泛函延拓时，才需要额外的选择。

## 习题

<div data-mb-exercise="ch54-ex01">

**54.1** 在 $\mathbb R^2$ 中取基 $v_1=(1,2)^\mathsf T,v_2=(3,1)^\mathsf T$。写出两个对偶基泛函在标准坐标下的表达式，再将 $\varphi(x,y)=2x+y$ 展开成它们的线性组合。

</div>

<div data-mb-exercise="ch54-ex02">

**54.2** 在 $\mathbb R^3$ 中取 $U=\operatorname{span}((1,1,0)^\mathsf T,(0,1,1)^\mathsf T)$。求 $U^\circ$ 的一组基，写出 $(U^\circ)_\circ$ 的方程，并通过参数表示验证它等于 $U$。

</div>

<div data-mb-exercise="ch54-ex03">

**54.3** 在 $\mathbb R^3$ 中取 $U=\operatorname{span}(e_1,e_2)$、$W=\operatorname{span}(e_2,e_3)$。计算二者以及其和与交的湮灭子，直接核对推论 54.4 的两个等式。

</div>

<div data-mb-exercise="ch54-ex04">

**54.4** 令 $A:\mathbb R^3\to\mathbb R^2$ 的矩阵为 $\begin{pmatrix}1&2&3\\2&4&6\end{pmatrix}$。求代数对偶矩阵的像和核，并分别验证它们与 $\ker A,\operatorname{ran}A$ 的湮灭子关系。

</div>

<div data-mb-exercise="ch54-ex05">

**54.5** 在 $\mathbb R^2$ 中取 $U=\operatorname{span}((1,1)^\mathsf T)$。写出所有能下降到 $\mathbb R^2/U$ 的线性泛函，并给出商空间与 $\mathbb R$ 的一个显式线性同构；再为 $U$ 上的泛函 $\rho(t,t)=t$ 构造两个不同的延拓并解释其差属于哪里。

</div>
