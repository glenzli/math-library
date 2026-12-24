# 第二十八章　二层分支覆盖的阶怎样读出 Arf 不变量

上一章从 Seifert 曲面推出一个模二二次型，已经排除了换基的影响。这一章要排除换曲面的影响。关键是：把 Seifert 矩阵与其转置相加以后，各把手之间的矩阵块都是偶数，消去这些块时不会改变用来计算 Arf 值的对角信息。这样不用比较两张曲面的具体形状，只须比较二层分支覆盖的同调群阶。

## 28.1 两种矩阵共享同一个模二交形式

设 $V$ 为一张亏格 $g$ 的 Seifert 曲面的矩阵，取按把手排列的整辛基 $e_1,f_1,\ldots,e_g,f_g$。设
$$
B=V+V^{\mathsf T},\qquad
\alpha_i=V_{e_i,e_i}\bmod2,\qquad
\beta_i=V_{f_i,f_i}\bmod2.
$$
$B$ 的对角元全偶，且 $B\bmod2=(V-V^{\mathsf T})\bmod2$。所以第 $i$ 对坐标之间的非对角元是奇数，不同对之间每个条目都是偶数。这一小块的形状是
$$
E_i=\begin{pmatrix}2a_i&c_i\\c_i&2b_i\end{pmatrix},\qquad
c_i\ \text{为奇数},\quad
a_i\bmod2=\alpha_i,\quad b_i\bmod2=\beta_i.
\tag{28.1}
$$
若只算 $E_i$ 的行列式，因为任意奇数的平方模八为 $1$，便有
$$
\det E_i=4a_i b_i-c_i^2\equiv-1+4\alpha_i\beta_i\pmod8.
$$
但这些二阶小块不是相互独立的；真正要证明的是，其他偶数条目不会通过消元改变上面恰好保留的模四对角信息。

**引理 28.1（偶耦合不改变对角）。** 在 $\mathbb Z/8$ 上把 $B$ 写成 $\begin{pmatrix}E&C\\C^{\mathsf T}&D\end{pmatrix}$，其中 $E$ 是第一对的二阶块而 $C$ 条目皆偶。则 $E$ 可逆，且
$$
\det B=(\det E)\det D',\qquad D'=D-C^{\mathsf T}E^{-1}C .
\tag{28.2}
$$
$D'$ 在模二与 $D$ 相同，并且每个对角条目在模八都未改变。

**证明。** $E$ 的行列式为奇数，在 $\mathbb Z/8$ 上是单位。下块行减去 $C^{\mathsf T}E^{-1}$ 倍的上块行，左下角即零；这个块三角行操作的行列式是 $1$，所以有 (28.2)。写 $C=2X$，则被减去的矩阵是 $4X^{\mathsf T}E^{-1}X$，逐项为 $4$ 的倍数。对于 $X$ 的任一列 $x=(u,v)^{\mathsf T}$，所减对角量为 $4x^{\mathsf T}E^{-1}x$。然而在模二上，$E$ 与 $E^{-1}$ 都是交换两坐标的矩阵，所以 $x^{\mathsf T}E^{-1}x=uv+vu=0$ 于 $\mathbb F_2$。这说明对角量是八的倍数，即在模八中为零。此证明不需要把偶数条目除以非单位：$X$ 取任意整数的半值代表，改变其选取不会改变模二计算。

## 28.2 模八判据与曲面无关性

**定理 28.2（Arf 的行列式判据）。** 令 $D_K=|\det(V+V^{\mathsf T})|=|H_1(M_2(K);\mathbb Z)|$，其中 $M_2(K)$ 是结的二层分支覆盖。则
$$
\det(V+V^{\mathsf T})\equiv (-1)^g\bigl(1+4\operatorname{Arf}(q_V)\bigr)\pmod8,
\tag{28.3}
$$
以及
$$
\operatorname{Arf}(q_V)=
\begin{cases}
0,&D_K\equiv1,7\pmod8,\\
1,&D_K\equiv3,5\pmod8.
\end{cases}
\tag{28.4}
$$
因此可将它记作 $\operatorname{Arf}(K)$，不依赖 Seifert 曲面的选择。用[第八章](08_infinite_cyclic_cover_and_alexander_polynomial.md)的对称归一化，则 $\Delta_K(-1)\equiv1+4\operatorname{Arf}(K)\pmod8$。

**证明。** 逐对使用引理 28.1。Schur 补 $D'$ 仍按原来的模二把手模式排列；所有还未消去的对角条目保持原值。下一对的非对角元仍为奇数，行列式仍为 $-1+4\alpha_i\beta_i$ 模八。结果是
$$
\det B\equiv\prod_{i=1}^g(-1+4\alpha_i\beta_i)
\equiv(-1)^g\left(1+4\sum_{i=1}^g \alpha_i\beta_i\right)\pmod8 .
$$
第二式因两个四倍项相乘为十六的倍数，且 $-4\equiv4\bmod8$。空矩阵的行列式约为 $1$，也满足公式。由[第十六章](16_branched_cover_homology_and_alexander_specialization.md)，$D_K$ 是二层分支覆盖一阶同调的阶，因此不随 $F$ 改变；取绝对值只可能换符号，不会把 $\{1,7\}$ 和 $\{3,5\}$ 混在一起。这就证明 (28.4) 与曲面无关性。最后按第八章归一化，$\Delta_K(-1)=(-1)^g\det B$，代入 (28.3) 即得结论。

**例题 28.3（三叶结与其连通和）。** 三叶结的 $B=\begin{pmatrix}-2&1\\1&-2\end{pmatrix}$ 有行列式 $3$，所以 $\operatorname{Arf}=1$，和上章直接枚举一致。两个三叶结取连通和时，把分处两个球内的两张曲面用边界短带连接；原两组基圈仍处在各自球内，交叉块的链接数为零，Seifert 矩阵因而是块直和。新的 $B$ 行列式是 $9$，所以 Arf 值变为零。一般地，同一条几何构造和上章 (27.5) 给
$$
\operatorname{Arf}(K\#K')=\operatorname{Arf}(K)+\operatorname{Arf}(K')\quad\text{于 }\mathbb F_2 .
$$
镜射把二层分支覆盖的全空间也作镜射（可能倒换定向），不改变它的一阶同调阶，故镜像结有同一 Arf 值。由此可见 Arf 辨不出三叶结的左右手性，而第九章的整数签名能做到。

## 28.3 从 Alexander 系数直接计算

对称 Laurent 多项式满足 $\Delta_K(1)=1$，所以可写为
$$
\Delta_K(t)=1+\sum_{j=1}^d c_j(t^j+t^{-j}-2),
\qquad c_j\in\mathbb Z.
$$
代 $t=-1$ 后，偶数 $j$ 贡献零，奇数 $j$ 的括号是 $-4$，故
$$
\operatorname{Arf}(K)\equiv\sum_{j\text{ 奇}}c_j
\equiv \frac12\Delta_K''(1)\pmod2 .
\tag{28.5}
$$
后一式是因为 $t^j+t^{-j}$ 在 $1$ 处的二阶导数为 $j(j-1)+(-j)(-j-1)=2j^2$，而 $j^2$ 的奇偶和 $j$ 相同。这个导数公式一定要用对称归一化后的多项式；若只取相差 $t$ 的另一项代表，导数不能随意照搬。Arf 值因此比 Alexander 多项式的信息少：这里只保留若干系数之和的一个比特，不声称它能完整识别结型或判断切片性。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 对 $V=\begin{pmatrix}a&m+1\\m&c\end{pmatrix}$，直接算 $\operatorname{Arf}(q_V)$ 与 $\det B$，说明 $m$ 改变时为何 $\det B\bmod8$ 不变。取 $(a,c)=(2,3)$ 和 $(1,3)$ 各算一次两种模八结果。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 取
$$
V=\begin{pmatrix}
1&1&1&0\\
0&1&1&1\\
1&1&1&1\\
0&1&0&0
\end{pmatrix}.
$$
验证 $V-V^{\mathsf T}$ 已按两对辛基排列，先由 (27.4) 计算 $\operatorname{Arf}(q_V)$，再用一次实际的模八 Schur 消元算 $\det B\bmod8$；注意检验被改变的是哪个条目。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 四个结的二层分支覆盖一次同调群阶分别是 $3,11,7,9$。不需要知道群的结构，分别算它们的 Arf 值；再算前两者的连通和的 Arf 值与群阶，用直和相加与群阶判据两种办法验算。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 若在某整基下有 $V=\begin{pmatrix}0&P\\Q&R\end{pmatrix}$（各块大小 $g$），且 $V-V^{\mathsf T}$ 幺模，证明 $\operatorname{Arf}(q_V)=0$ 且 $|\det(V+V^{\mathsf T})|$ 是奇数平方。再举一个 Arf 为零、但不能通过整数换基写成这种形式的二阶矩阵，说明这两个条件的强弱。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 若某两个结的对称归一化多项式分别为
$$
-2(t^3+t^{-3})+(t^2+t^{-2})+3,\qquad
(t^2+t^{-2})+(t+t^{-1})-3,
$$
用奇次系数公式与在 $-1$ 取值的方法分别算它们的 Arf 值。然后把第二个多项式乘以 $t^2$，比较新旧多项式在 $1$ 处的半二阶导数；这一操作为什么说明不能省略归一化？

</div>
