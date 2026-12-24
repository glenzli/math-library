# 第四十九章　Sylvester 方程：两个矩阵之间的谱分离如何决定唯一解

普通线性方程 $Ax=b$ 只有未知向量被左边矩阵作用一次。如果未知对象本身是一个矩形矩阵 $X$，且左边、右边各有一个已知矩阵，便出现了 $AX-XB=C$ 这样仍然完全线性的方程。它虽然可以展开成很多标量未知数，却具有由两侧矩阵的谱决定的特殊结构。本章从两个对角矩阵的情形开始，推导向量化后的线性算子表示，随后通过 Jordan 块计算当两侧谱不交时的精确解。对于谱相交的情形，则建立齐次解空间维数和任意右端相容性的准确判据；这样可以区分“不能保证所有右端都唯一可解”与“当前右端没有解”。

## 49.1 矩阵方程本身是一个有限维线性方程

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
称为 Sylvester 方程之一种符号约定（也常写成 $AX+XB=C$，那只需把本章的 $B$ 换成 $-B$）。

若 $A,B$ 已经是对角矩阵，例如 $A=\operatorname{diag}(\alpha_1,\ldots,\alpha_m)$、$B=\operatorname{diag}(\beta_1,\ldots,\beta_n)$，则 (49.1) 对每一对固定指标 $(i,j)$ 都是一个标量方程：
$$
(\alpha_i-\beta_j)x_{ij}=c_{ij}
\qquad(1\le i\le m,\ 1\le j\le n).
$$
当 $\alpha_i\ne\beta_j$ 时唯一决定 $x_{ij}$；当 $\alpha_i=\beta_j$ 时，需要 $c_{ij}=0$ 才有解，而且 $x_{ij}$ 可自由选择。因此对角情形中，真正的障碍在谱的重叠位置，而不是简单地问 $A$ 或 $B$ 各自是否可逆。

若有相似变换 $A=S A_0 S^{-1}$、$B=T B_0 T^{-1}$（$S,T$ 分别可逆），取
$$
Y=S^{-1}XT,\qquad D=S^{-1}CT.
$$
则原方程等价于 $A_0Y-YB_0=D$，因为左乘 $S^{-1}$、右乘 $T$ 把两边同时变换即可。反向 $X=SYT^{-1}$ 恢复全部解。注意左、右两侧的基可分别选择，$T$ 不要求等于 $S$，且 $m,n$ 也未必相同。

## 49.2 向量化揭示差谱的完整结构

采用第十七章的按列向量化约定：$\operatorname{vec}(X)$ 将 $X$ 的第一列、第二列等按顺序堆成 $mn$ 维列向量。对固定矩阵 $A,B$，
$$
\operatorname{vec}(AX)=(I_n\otimes A)\operatorname{vec}(X),
\qquad
\operatorname{vec}(XB)=(B^{\mathsf T}\otimes I_m)\operatorname{vec}(X).
$$
第一式来自每列各左乘 $A$，第二式来自第 $j$ 个输出列是所有输入列按 $B$ 的第 $j$ 个列系数作线性组合。这里使用普通转置，因为向量化的是线性方程，不包含共轭。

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
两个右端项均为上三角矩阵：前一者为上三角块的块对角矩阵，后一者的对角块为标量倍的单位矩阵、严格下三角块为零。其差仍上三角，对角元依次是各 $\alpha_i-\beta_j$，并且每对指标恰出现一次。$B^{\mathsf T}$ 与 $B$ 有相同特征多项式，所以这正是题目中的 $\beta_j$。上三角矩阵的特征多项式由其对角元给出，结论成立。因而零不在该算子的谱中恰等价于所有差均非零，也等价于其可逆。有限维线性算子的可逆性又等价于每个右端都有唯一解。$\square$

这里的结论既不要求 $A,B$ 正规，也不要求它们可对角化。若满足谱分离，即使它们含非平凡 Jordan 链，小系统仍然严格唯一可解。

## 49.3 对不同特征值的 Jordan 块显式求解

对于复矩阵可分别采用 Jordan 形式。固定左侧块 $J_a(\alpha)=\alpha I_a+N_a$ 和右侧块 $J_b(\beta)=\beta I_b+N_b$，其中 $N_a^a=0,N_b^b=0$。该块对应的未知矩形矩阵 $X_{ab}$ 满足
$$
(\alpha-\beta)X_{ab}+N_aX_{ab}-X_{ab}N_b=C_{ab}.
$$
记 $\Delta=\alpha-\beta$，在这一固定空间 $\mathbb C^{a\times b}$ 上定义左乘算子 $\mathcal L(X)=N_aX$ 和右乘算子 $\mathcal R(X)=XN_b$。二者交换，因为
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

**证明。** 因 $\mathcal L,\mathcal R$ 交换，二项式定理给 $(\mathcal L-\mathcal R)^{a+b-1}$ 的每一项都形如常数倍 $\mathcal L^i\mathcal R^{a+b-1-i}$。若 $i<a$，则 $a+b-1-i\ge b$，右侧因子为零；若 $i\ge a$，左侧因子已经为零。因此 $K=\mathcal L-\mathcal R$ 满足 $K^{a+b-1}=0$。以 $\Delta I+K$ 乘命题中的有限算子和，所有中间次幂抵消，恰得到恒等算子，因为最高余项含 $K^{a+b-1}=0$。这证明所给公式是精确逆，且不需要无穷级数收敛。$\square$

**例 49.4。** 对 $A=J_2(3)=\begin{pmatrix}3&1\\0&3\end{pmatrix}$、$B=(1)$，右端 $C=(4,2)^\mathsf T$。此时 $a=2,b=1,\Delta=2$，右乘幂零部分为零，故
$$
X=\tfrac12C-\tfrac14N_2C
=\binom{2}{1}-\binom{1/2}{0}
=\binom{3/2}{1}.
$$
直接计算 $AX-XB$ 就得到 $C$。如果误将 $\Delta$ 替换成零附近的一个不明确量，有限逆公式也不再保证有界；当两特征值真正重合时，应采用下节的相容性检验，而非试图除以零。

## 49.4 共同特征值时的齐次空间与相容性

若左右 Jordan 块的特征值相同，即 $\alpha=\beta$，齐次块方程正是前面第四十七章的交织方程 $N_aX=XN_b$。因此其解空间维数为 $\min(a,b)$。在一般矩阵中，将所有 Jordan 块组合起来，就得到整个齐次 Sylvester 方程的自由参数数目。

**推论 49.5（齐次解的维数）。** 固定 $\lambda$ 同时属于 $A,B$ 的谱，设它在 $A$ 的 Jordan 块长度为 $a_{\lambda,i}$，在 $B$ 的 Jordan 块长度为 $b_{\lambda,j}$。则
$$
\dim\ker\mathcal S_{A,B}
=\sum_{\lambda\in\sigma(A)\cap\sigma(B)}
\sum_i\sum_j \min(a_{\lambda,i},b_{\lambda,j}).
$$

**证明。** 分别选择两矩阵的 Jordan 基，齐次方程逐块独立。不同谱块仅零解；相同谱块由第四十七章定理 47.3 有所示维数。将全部独立块的维数相加即得公式。$\square$

那么对一个确定的非零右端 $C$，如何准确判断相容性？引入与同阶矩阵常用内积稍有不同的双线性迹配对。对 $Y\in\mathbb C^{n\times m}$ 与 $X\in\mathbb C^{m\times n}$，定义 $(Y,X)=\operatorname{tr}_n(YX)$，下标表示在 $n\times n$ 方阵上取迹。这是非退化双线性配对，因为取适当矩阵单位作为另一项可分别读出每个元素。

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
因此 $Y$ 消去 $\mathcal S_{A,B}$ 的整个值域（在迹配对意义下），恰等价于 $YA-BY=0$，其中反向利用了配对的非退化性。有限维空间的任意子空间等于其消除子空间的再消除空间：可选其一组基并扩充为全空间基，在扩充方向逐项写出对偶泛函即可证明这一事实。于是给定 $C$ 属于原算子值域恰当它消去所有上述 $Y$，即所述条件。$\square$

若 $C$ 满足相容条件并找到一份特解 $X_0$，所有解恰为 $X_0+\ker\mathcal S_{A,B}$。右端不满足条件时没有解；右端满足且核非零时有多个解。这一表述保留了谱相交情形中实际可用的全部信息。下一章取 $B=A$ 进一步研究交换子方程，并将迹相容条件写成更具体的形式。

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
