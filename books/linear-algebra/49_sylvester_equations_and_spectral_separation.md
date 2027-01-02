# 第四十九章　Sylvester 方程与谱分离

在线性方程 $Ax=b$ 中，已知矩阵左乘未知向量。若未知量为矩形矩阵 $X$，可考虑已知矩阵分别从左侧和右侧作用于未知矩阵，得到 $AX-XB=C$ 这一关于未知矩阵的线性方程。其系数算子的谱由两侧矩阵的谱确定。本章从两个对角矩阵的情形开始，推导向量化的线性算子表示，并利用 Jordan 块求谱分离情形的显式解。对于谱相交的情形，则建立齐次解空间维数和任意右端相容性的准确判据；由此区分算子的不可逆性与给定右端的不相容性。

## 49.1 Sylvester 算子与矩阵方程

固定两个方阵
$$
A\in M_m(\mathbb C),\qquad B\in M_n(\mathbb C),
\qquad m,n\ge1,
$$
以及给定矩形矩阵 $C\in\mathbb C^{m\times n}$。未知量是同样大小的矩形矩阵 $X$。定义线性算子
$$
\mathcal S_{A,B}:\mathbb C^{m\times n}\to\mathbb C^{m\times n},
\qquad X\mapsto AX-XB.
$$
它的定义域和值域都有复维数 $mn$。方程
$$
\mathcal S_{A,B}(X)=C \tag{49.1}
$$
称为 Sylvester 方程（另一种符号约定是 $AX+XB=C$，相应地将本章的 $B$ 换为 $-B$）。

若 $A,B$ 为对角矩阵，设 $A=\operatorname{diag}(\alpha_1,\ldots,\alpha_m)$、$B=\operatorname{diag}(\beta_1,\ldots,\beta_n)$，则 (49.1) 对每对指标 $(i,j)$ 都是一个标量方程：
$$
(\alpha_i-\beta_j)x_{ij}=c_{ij}
\qquad(1\le i\le m,\ 1\le j\le n).
$$
当 $\alpha_i\ne\beta_j$ 时，方程唯一确定 $x_{ij}$；当 $\alpha_i=\beta_j$ 时，需要 $c_{ij}=0$ 才有解，而且 $x_{ij}$ 可自由选择。因此，对角情形的相容性由共同特征值对应的元素决定，而不取决于 $A$ 或 $B$ 各自是否可逆。

若有相似变换 $A=S A_0 S^{-1}$、$B=T B_0 T^{-1}$（$S,T$ 分别可逆），取
$$
Y=S^{-1}XT,\qquad D=S^{-1}CT.
$$
则原方程等价于 $A_0Y-YB_0=D$，这是将方程两端分别左乘 $S^{-1}$、右乘 $T$ 所得。由 $X=SYT^{-1}$ 可恢复原方程的全部解。左、右两侧的基可分别选择，$T$ 不要求等于 $S$，且 $m,n$ 也未必相同。

## 49.2 向量化与 Sylvester 算子的谱

采用第十七章的按列向量化约定：$\operatorname{vec}(X)$ 将 $X$ 的各列依次排列为 $mn$ 维列向量。对固定矩阵 $A,B$，
$$
\operatorname{vec}(AX)=(I_n\otimes A)\operatorname{vec}(X),
\qquad
\operatorname{vec}(XB)=(B^{\mathsf T}\otimes I_m)\operatorname{vec}(X).
$$
第一式由各列分别左乘 $A$ 得到；第二式来自矩阵乘法，其第 $j$ 个输出列由各输入列按 $B$ 的第 $j$ 列系数线性组合得到。这里使用普通转置，因为向量化是线性运算，不涉及复共轭。

因此方程 (49.1) 等价于
$$
(I_n\otimes A-B^{\mathsf T}\otimes I_m)\operatorname{vec}(X)
=\operatorname{vec}(C).
$$

**定理 49.2（Sylvester 算子的谱）。** 若 $\alpha_1,\ldots,\alpha_m$ 与 $\beta_1,\ldots,\beta_n$ 分别是 $A,B$ 的全部特征值，按代数重数计，则 $\mathcal S_{A,B}$ 的全部特征值按代数重数是
$$
\alpha_i-\beta_j\qquad(1\le i\le m,\ 1\le j\le n).
$$
特别地，$\mathcal S_{A,B}$ 可逆当且仅当 $\sigma(A)\cap\sigma(B)=\varnothing$。这等价于任意右端 $C$ 的 Sylvester 方程都有唯一解。

**证明。** 选择 $A,B^{\mathsf T}$ 的复上三角相似形式 $A_0,B_0'$，并分别记相应可逆变换为 $S,T$。使用 Kronecker 乘积恒等式得到
$$
(T\otimes S)^{-1}(I_n\otimes A-B^{\mathsf T}\otimes I_m)(T\otimes S)
=I_n\otimes A_0-B_0'\otimes I_m.
$$
右端的两项均为上三角矩阵：第一项为上三角块的块对角矩阵，第二项的对角块为标量倍的单位矩阵、严格下三角块为零。其差仍上三角，对角元依次是各 $\alpha_i-\beta_j$，并且每对指标恰好出现一次。$B^{\mathsf T}$ 与 $B$ 有相同特征多项式，因此得到定理中的 $\beta_j$。上三角矩阵的特征多项式由其对角元给出，结论成立。因而零不在该算子的谱中等价于所有差均非零，也等价于其可逆。有限维线性算子的可逆性又等价于每个右端都有唯一解。$\square$

这里的结论既不要求 $A,B$ 正规，也不要求它们可对角化。在谱分离条件下，即使存在非平凡 Jordan 链，方程仍有唯一解。

## 49.3 谱分离时 Jordan 块的显式解

对于复矩阵可分别采用 Jordan 形式。固定左侧块 $J_a(\alpha)=\alpha I_a+N_a$ 和右侧块 $J_b(\beta)=\beta I_b+N_b$，其中 $N_a^a=0,N_b^b=0$。该块对应的未知矩形矩阵 $X_{ab}$ 满足
$$
(\alpha-\beta)X_{ab}+N_aX_{ab}-X_{ab}N_b=C_{ab}.
$$
记 $\Delta=\alpha-\beta$，在矩阵空间 $\mathbb C^{a\times b}$ 上定义左乘算子 $\mathcal L(X)=N_aX$ 和右乘算子 $\mathcal R(X)=XN_b$。二者交换，因为
$$
\mathcal L\mathcal R(X)=N_a X N_b=\mathcal R\mathcal L(X).
$$
并且各自的 $a$ 次幂、$b$ 次幂为零。

**命题 49.3（不同谱块的有限逆公式）。** 若 $\Delta\ne0$，则块方程唯一解为
$$
X_{ab}
=\sum_{k=0}^{a+b-2}\frac{(-1)^k}{\Delta^{k+1}}
(\mathcal L-\mathcal R)^k(C_{ab}).
$$

**证明。** 因 $\mathcal L,\mathcal R$ 交换，由二项式定理，$(\mathcal L-\mathcal R)^{a+b-1}$ 展开的各项均为常数倍的 $\mathcal L^i\mathcal R^{a+b-1-i}$。若 $i<a$，则 $a+b-1-i\ge b$，右侧因子为零；若 $i\ge a$，左侧因子为零。因此 $K=\mathcal L-\mathcal R$ 满足 $K^{a+b-1}=0$。将 $\Delta I+K$ 与所给有限算子和相乘，所有中间次幂抵消，得到恒等算子，因为最高余项含 $K^{a+b-1}=0$。故该公式给出逆算子的有限表达式，无须考虑无穷级数的收敛性。$\square$

**例 49.4（二阶 Jordan 块的 Sylvester 方程）。** 对 $A=J_2(3)=\begin{pmatrix}3&1\\0&3\end{pmatrix}$、$B=(1)$，右端 $C=(4,2)^\mathsf T$。此时 $a=2,b=1,\Delta=2$，右乘幂零部分为零，故
$$
X=\tfrac12C-\tfrac14N_2C
=\binom{2}{1}-\binom{1/2}{0}
=\binom{3/2}{1}.
$$
代入验证 $AX-XB$ 等于 $C$。保持 $A=J_2(3)$ 与右端 $C$ 不变，将右矩阵取为 $B=(3-\Delta)$。对每个 $\Delta\ne0$，解为 $X=(4/\Delta-2/\Delta^2,\,2/\Delta)^\mathsf T$。当 $\Delta\to0$ 时，其第二个分量的绝对值趋于无穷，故在谱差趋零时解不一定有统一范数上界。谱差等于零时应用下节的相容性判据。

## 49.4 齐次解空间与迹相容条件

若左右 Jordan 块的特征值相同，即 $\alpha=\beta$，齐次块方程正是前面第四十七章的交织方程 $N_aX=XN_b$。因此其解空间维数为 $\min(a,b)$。在一般矩阵中，将所有 Jordan 块组合起来，就得到齐次 Sylvester 方程解空间的维数。

**推论 49.5（齐次解的维数）。** 固定 $\lambda$ 同时属于 $A,B$ 的谱，设它在 $A$ 的 Jordan 块长度为 $a_{\lambda,i}$，在 $B$ 的 Jordan 块长度为 $b_{\lambda,j}$。则
$$
\dim\ker\mathcal S_{A,B}
=\sum_{\lambda\in\sigma(A)\cap\sigma(B)}
\sum_i\sum_j \min(a_{\lambda,i},b_{\lambda,j}).
$$

**证明。** 分别选择两矩阵的 Jordan 基，齐次方程逐块独立。不同谱块仅零解；相同谱块由第四十七章定理 47.3 有所示维数。将全部独立块的维数相加即得公式。$\square$

下面给出固定右端 $C$ 的相容性判据。引入矩形矩阵之间的非退化双线性迹配对。对 $Y\in\mathbb C^{n\times m}$ 与 $X\in\mathbb C^{m\times n}$，定义 $(Y,X)=\operatorname{tr}_n(YX)$，下标表示在 $n\times n$ 方阵上取迹。这是非退化双线性配对，因为将一个矩阵与适当的矩阵单位配对即可得到其各个元素。

**定理 49.6（任意右端的迹相容条件）。** 方程 $AX-XB=C$ 有解，当且仅当
$$
\operatorname{tr}_n(YC)=0
\quad\text{对每个 }Y\in\mathbb C^{n\times m}\text{ 满足 }YA=BY\text{ 成立}.
$$

**证明。** 对任意相应维数的 $X,Y$，利用方阵乘积的迹循环恒等式得到
$$
\begin{aligned}
\operatorname{tr}_n(Y(AX-XB))
&=\operatorname{tr}_n(YAX)-\operatorname{tr}_n(BYX)\\
&=\operatorname{tr}_n((YA-BY)X).
\end{aligned}
$$
因此 $Y$ 在迹配对下湮灭 $\mathcal S_{A,B}$ 的值域，等价于 $YA-BY=0$，其中反向利用了配对的非退化性。有限维空间的任意子空间等于其湮灭子的再湮灭空间：可选其一组基并扩充为全空间基，利用新增基向量对应的对偶泛函即可证明。于是给定 $C$ 属于原算子值域当且仅当它与所有上述 $Y$ 的迹配对为零，即所述条件。$\square$

若 $C$ 满足相容条件并求得一个特解 $X_0$，全部解为 $X_0+\ker\mathcal S_{A,B}$。右端不满足条件时没有解；右端满足且核非零时有多个解。该仿射解集描述也适用于谱相交的相容情形。下一章取 $B=A$ 进一步研究交换子方程，并将迹相容条件写成更具体的形式。

## 习题

<div data-mb-exercise="ch49-ex01">

**49.1** 取 $A=\operatorname{diag}(1,3)$、$B=\operatorname{diag}(0,2,4)$，$C=\begin{pmatrix}1&2&3\\4&5&6\end{pmatrix}$。用逐元素差谱公式求唯一的 $2\times3$ 解，核对谱分离条件。

</div>

<div data-mb-exercise="ch49-ex02">

**49.2** 取 $A=J_2(2)$、$B=(0)$、$C=(2,4)^\mathsf T$。用命题 49.3 的有限逆公式求解，直接代回 $AX-XB=C$。

</div>

<div data-mb-exercise="ch49-ex03">

**49.3** 取 $A=\operatorname{diag}(1,2)$、$B=\operatorname{diag}(1,3)$。判断右端 $C_1=\begin{pmatrix}0&2\\4&6\end{pmatrix}$ 和 $C_2=\begin{pmatrix}1&2\\4&6\end{pmatrix}$ 是否相容，并给出相容情形的全部解。

</div>

<div data-mb-exercise="ch49-ex04">

**49.4** 设 $A$ 的 Jordan 块为 $J_3(0),J_1(0),J_2(2)$，$B$ 的 Jordan 块为 $J_2(0),J_2(3)$。求齐次 Sylvester 方程的解空间维数及线性算子 $\mathcal S_{A,B}$ 的秩。

</div>

<div data-mb-exercise="ch49-ex05">

**49.5** 取 $A=(2)$、$B=\operatorname{diag}(2,5)$。直接求所有满足 $YA=BY$ 的 $2\times1$ 矩阵 $Y$，由定理 49.6 判断右端 $C=(c_1,c_2)$ 的相容条件，并在相容时直接求全部 $X$。

</div>
