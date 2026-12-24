# 第四十章　从复子空间换到四元数子空间，为什么核心盘的维数每次跳四格

复 Grassmann 流形的迹高度将 Morse 指标变为偶数，而四元数空间中的每个混合坐标则有四个实分量。表面上这只是将以前的指数倍数由二改为四，但四元数乘法不交换，不能直接复制复矩阵的迹运算。我们会明确使用实迹来计算临界点与 Hessian，再通过四元数射影空间的单位球丛得到其整上同调环，并把这个环计算推广为四元数射影丛公式，为后面更复杂的四元数旗流形保留足够的乘法信息。

## 40.1 右四元数线性空间与实迹

记 $\mathbb H$ 为四元数除环，采用右向量空间，线性映射以矩阵左乘表示。标准内积为 $\langle x,y\rangle=\sum_i\overline{x_i}y_i$，矩阵伴随 $X^*$ 取共轭转置。普通四元数迹不满足任意循环交换，但是

$$
\operatorname{Re}\operatorname{tr}(BC)
=\operatorname{Re}\operatorname{tr}(CB)
$$

对可乘的矩形矩阵成立，因为任意两个四元数 $b,c$ 有 $\operatorname{Re}(bc)=\operatorname{Re}(cb)$，逐项求和即可。下文所有依赖迹循环性的计算都使用实迹。

令 $M=\operatorname{Gr}_{\mathbb H}(k,n)$ 是 $\mathbb H^n$ 的右四元数 $k$ 维子空间的集合。借助正交投影 $P_E$ 将其识别为 $P=P^*=P^2,\operatorname{Re}\operatorname{tr}P=k$ 的矩阵集合。四元数 Hermitian 矩阵具有实特征值的谱定理对此处投影亦可由像核正交分解直接得到。集合在有限维实矩阵空间内闭且有界，故紧致。一个子空间附近可以用图映射 $Z:E\to E^\perp$ 作为局部坐标，分块投影可逆给坐标开集，矩阵乘法及求逆给光滑转移映射。因此 $M$ 是无边界实流形，实维数 $4k(n-k)$。

## 40.2 Hermitian 迹高度和四倍指标

给定四元数 Hermitian 矩阵 $A$，定义函数 $f(E)=\operatorname{Re}\operatorname{tr}(AP_E)$。在 $E\oplus E^\perp$ 的正交分解中令

$$
A=\begin{pmatrix}A_0&C^*\\ C&A_1\end{pmatrix}.
$$

图 $Z$ 的列框 $U=\binom{I}{Z}$ 给正交投影 $U(U^*U)^{-1}U^*$。由实迹的循环性，

$$
f(\operatorname{graph}Z)=\operatorname{Re}\operatorname{tr}
\left[(I+Z^*Z)^{-1}(A_0+C^*Z+Z^*C+Z^*A_1Z)\right].
\tag{40.1}
$$

对实参数令 $Z=tY$，一阶系数为 $2\operatorname{Re}\operatorname{tr}(C^*Y)$。取 $Y=C$ 可见 $df=0$ 当且仅当 $C=0$，即 $A$ 保持 $E$，此时也保持 $E^\perp$。

现在取 $A=\operatorname{diag}(\lambda_1,\ldots,\lambda_n)$，其中实数 $\lambda_1<\cdots<\lambda_n$ 互异。其各坐标投影为 $A$ 的实系数多项式，所以被 $A$ 保持的子空间必分解为与各本征线的交。每条右四元数本征线只有零和整条线两种右线性子空间。因此临界点恰为 $E_I=\operatorname{span}_{\mathbb H}(e_i:i\in I)$，其中 $I=\{i_1<\cdots<i_k\}$。由 (40.1) 的二阶展开，临界点处的 Hessian 为

$$
\operatorname{Hess}_{E_I}f(Y,Y)=2\sum_{i\in I,j\notin I}(\lambda_j-\lambda_i)|Y_{ji}|^2.
$$

这里只使用实对角项 $\lambda_i$ 可通过四元数乘法、以及 $(I+Z^*Z)^{-1}=I-Z^*Z+O(\|Z\|^4)$，没有交换两个一般的四元数矩阵。每个模平方是四个独立实坐标的平方和；故 Hessian 非退化，Morse 指标为

$$
\boxed{\operatorname{ind}(E_I)=4\sum_{a=1}^k (i_a-a).}
\tag{40.2}
$$

择 $\lambda_i=2^{i-1}$ 可以令不同子集的临界值不同。所有指标皆为四的倍数，由[第二十七章的偶维核心盘归纳](27_complex_grassmannians_even_handles_and_integral_homology.md)，整数同调全部自由，且在每个次数等于对应的 Morse 核心盘计数。特别地，

$$
\sum_j b_jt^j=G_{n,k}(t^4)
=\prod_{a=1}^k\frac{1-t^{4(n-k+a)}}{1-t^{4a}},
\tag{40.3}
$$

其中 $G_{n,k}$ 是[第二十五章](25_grassmannian_linear_gradient_flow_and_echelon_cells.md)的子集指标生成多项式，积式按多项式理解。这证明 Morse 计数在整数系数下就是精确 Betti 数；但尚未刻画一般 Grassmannian 的杯积环。

## 40.3 四元数射影空间的环，由一个球面丛计算

取 $k=1$ 给 $\mathbb HP^{r-1}$，整数同调在 $0,4,\ldots,4(r-1)$ 次各一个生成元。令 $S$ 为射影空间上的重言四元数线丛。将任意四元数向量丛限制右标量域为 $\mathbb C=\operatorname{span}_{\mathbb R}(1,\mathrm i)$，得到复向量丛；四元数线变成复二阶丛。其单位标架变换属于 $\operatorname{Sp}(1)$，作为复矩阵正是 $\operatorname{SU}(2)$，故 $c_1(S_{\mathbb C})=0$。令 $u=c_2(S_{\mathbb C})$。由实向量丛的复定向，$u$ 等于 $S$ 底层四维实丛的 Euler 类。

$S$ 的单位球面丛就是 $S^{4r-1}$：单位向量唯一记录它所在右四元数线及该线的单位向量。纤维为 $S^3$。Gysin 正合序列包含

$$
H^{j-1}(S^{4r-1};\mathbb Z)\longrightarrow
H^{j-4}(\mathbb HP^{r-1};\mathbb Z)
\xrightarrow{\ \smile u\ }
H^j(\mathbb HP^{r-1};\mathbb Z)
\longrightarrow H^j(S^{4r-1};\mathbb Z).
$$

当 $j=4,8,\ldots,4(r-1)$，两端球面上同调皆零，所以中间乘以 $u$ 为同构。于是 $1,u,\ldots,u^{r-1}$ 是逐次数整数生成元，又因实维限制 $u^r=0$，得到

$$
\boxed{H^*(\mathbb HP^{r-1};\mathbb Z)=\mathbb Z[u]/(u^r),\qquad |u|=4.}
\tag{40.4}
$$

$r=1$ 情形直接为点，公式仍正确。取 $\mathbb HP^{r-1}$ 的定向使 $\int u^{r-1}=1$；这种选择可能与其他习惯的符号不同，但后续积分公式将始终使用这一约定。

## 40.4 四元数射影丛与特征类

令 $E$ 是有限 CW 型空间 $B$ 上有 Hermitian 度量的秩 $r$ 四元数向量丛（$r\ge1$），$\pi:P_{\mathbb H}(E)\to B$ 是右四元数线的射影丛，$S$ 为总空间上的重言线丛。记 $x=c_2(S_{\mathbb C})$。这个类在每个纤维恰是上节的 $u$，从而 Leray–Hirsch 定理给

$$
H^*(P_{\mathbb H}(E);\mathbb Z)
=\bigoplus_{a=0}^{r-1}\pi^*H^{*-4a}(B;\mathbb Z)x^a
\tag{40.5}
$$

作为分次模的同构。尤其 $\pi^*$ 在整系数下单射，不需要除以任何整数。

现在解释四元数丛的奇数编号 Chern 类为何为零（不是仅仅证明它们二倍为零）。在 $P_{\mathbb H}(E)$ 上，$\pi^*E=S\oplus S^\perp$ 是四元数直和。继续取剩余补丛的射影丛，得到一个有限的迭代射影丛，总拉回后的 $E$ 逐步分裂为四元数线。每一步都有 (40.5) 给出的整上同调单射；在线丛上 $c_1=0$，因此直和 Chern 乘积只含偶数编号。由单射，原丛也有 $c_{2j+1}(E_{\mathbb C})=0$。定义

$$
q_j(E)=c_{2j}(E_{\mathbb C})\in H^{4j}(B;\mathbb Z),\quad
q(E;z)=1+q_1(E)z+\cdots+q_r(E)z^r.
$$

这里 $q_j$ 的符号约定就是偶编号 Chern 类本身；它们满足直和乘法 $q(E\oplus F;z)=q(E;z)q(F;z)$。由 $\pi^*E=S\oplus S^\perp$，有

$$
q(S^\perp;z)=\frac{\pi^* q(E;z)}{1+xz}.
$$

左边是最高 $r-1$ 次的多项式。令右边形式幂级数的 $z^r$ 项为零，乘 $(-1)^r$ 得关系

$$
x^r-\pi^*q_1(E)x^{r-1}+\pi^*q_2(E)x^{r-2}
-\cdots+(-1)^r\pi^*q_r(E)=0.
\tag{40.6}
$$

单项最高系数为一，所以由多项式带余除法，它使任意高幂降到次数小于 $r$。再由 (40.5) 的整系数自由模基知无其他关系，得到完整射影丛环

$$
H^*(P_{\mathbb H}(E);\mathbb Z)
\cong H^*(B;\mathbb Z)[x]/(x^r-q_1(E)x^{r-1}+\cdots+(-1)^rq_r(E)).
$$

此处 $B$ 的环可能有挠，公式仍有效；$x$ 为偶次，所以与所有基底类交换。下一章将从平凡大丛开始逐次选线，使用此公式得到四元数完整旗的全部杯积。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 在 $\operatorname{Gr}_{\mathbb H}(2,4)$ 上按六个坐标二平面逐一求 Morse 指标，写出实际实维数和全部非零整数 Betti 数。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 取 $\mathbb HP^2$ 上的 $A=\operatorname{diag}(0,1,4)$。以中间本征线为基准，把图参数写为两个四元数 $z_1,z_3$，求高度函数的精确表达、该临界点的 Hessian 与实指标。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 在 $\mathbb HP^3$ 上用单位球丛 Gysin 序列逐步说明 $u,u^2,u^3$ 是相应次数的整数生成元。为何只有 Betti 数并不能推出这一环结论？

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 若 $E=L_1\oplus L_2$ 是两个四元数线丛的直和，记 $v_i=c_2((L_i)_{\mathbb C})$，求射影丛的关系。将关系分别拉回由 $L_1,L_2$ 选线定义的截面，核对结果。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 对平凡秩三四元数丛 $\underline{\mathbb H}^3$，说明射影丛环为何是基底环的三项自由模，若基底为 $\mathbb HP^1$，求总空间的 Poincaré 多项式及整环。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
