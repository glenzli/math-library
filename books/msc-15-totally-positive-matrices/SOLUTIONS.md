# 习题解答

## 第一章

[返回第一章习题](01_ordered_minors_and_products.md#习题)

<div data-mb-solution="answer-tp-01-classification" data-mb-for="tp-01-classification">

**1.1。** 三个矩阵的一阶子式都为正。第一个的行列式为 $1\cdot4-2\cdot2=0$，所以仅 TN。第二个的行列式为 $1\cdot4-3\cdot2=-2$，所以不 TN。第三个的行列式为 $2\cdot2-1\cdot1=3>0$，它是 TP。

</div>

<div data-mb-solution="answer-tp-01-adjacent-order" data-mb-for="tp-01-adjacent-order">

**1.2。** 因 $E_{12}E_{23}=E_{13}$，而 $E_{23}E_{12}=0$，两个乘积分别为
$$
\begin{pmatrix}1&a&ab\\0&1&b\\0&0&1\end{pmatrix},
\qquad
\begin{pmatrix}1&a&0\\0&1&b\\0&0&1\end{pmatrix}.
$$
指定位点的子式分别是 $ab-ab=0$ 和 $ab-0=ab$。命题 1.5 给出两个因子都 TN，所以用推论 1.4 可判定这两个乘积都是 TN。

</div>

<div data-mb-solution="answer-tp-01-two-by-two" data-mb-for="tp-01-two-by-two">

**1.3。** 将左下项用第一列的主元 $2$ 消成零，倍数为 $3/2$，留下右下项 $10-(3/2)\cdot6=1$。从第一行提出对角元 $2$，右上系数为 $3$，得到
$$
\begin{pmatrix}2&6\\3&10\end{pmatrix}
=\begin{pmatrix}1&0\\3/2&1\end{pmatrix}
 \begin{pmatrix}2&0\\0&1\end{pmatrix}
 \begin{pmatrix}1&3\\0&1\end{pmatrix}.
$$
前后两个因子是非负的相邻双对角矩阵，中间正对角，所以乘积 TN。四格均正，行列式为 $2\cdot1=2$，故进一步是 TP。

</div>

<div data-mb-solution="answer-tp-01-rectangular-product" data-mb-for="tp-01-rectangular-product">

**1.4。** $AB=\left(\begin{smallmatrix}3&7\\6&17\end{smallmatrix}\right)$，行列式为 $51-42=9$。对 $K=\{1,2\},\{1,3\},\{2,3\}$，从 $A$ 取前述两列得行列式 $1,2,1$，从 $B$ 取对应两行得 $1,3,2$。式 (1.1) 的和就是 $1\cdot1+2\cdot3+1\cdot2=9$。

</div>

<div data-mb-solution="answer-tp-01-skipping-row" data-mb-for="tp-01-skipping-row">

**1.5。** $j=i+1$ 时应用命题 1.5。若 $j>i+1$，取 $h$ 严格介于 $i,j$，用行 $\{i,h\}$、列 $\{h,j\}$ 得到子矩阵 $\left(\begin{smallmatrix}0&t\\1&0\end{smallmatrix}\right)$。它的行列式为 $-t<0$，所以原矩阵不 TN。

</div>

## 第二章

[返回第二章习题](02_generalized_vandermonde_and_smoothing.md#习题)

<div data-mb-solution="answer-tp-02-two-powers" data-mb-for="tp-02-two-powers">

**2.1。** 行列式为 $x^ay^b-x^by^a=x^ay^a(y^{b-a}-x^{b-a})$。因 $x,y$ 正且 $b-a>0$，两因子都严格正。交换两列使行列式乘 $-1$，所以严格为负。

</div>

<div data-mb-solution="answer-tp-02-gapped-powers" data-mb-for="tp-02-gapped-powers">

**2.2。** 所得矩阵为 $\left(\begin{smallmatrix}1&1&1\\1&2&8\\1&4&64\end{smallmatrix}\right)$。以第一行消去第二和第三行的首项后，行列式为 $1\cdot63-7\cdot3=42$。交换后两列得 $-42$。原矩阵的点和指数各自递增，符合定理 2.2。交换后指数成为 $(0,3,1)$，已不满足列序假设。

</div>

<div data-mb-solution="answer-tp-02-small-smoothing" data-mb-for="tp-02-small-smoothing">

**2.3。** 各格按 $(i-j)^2$ 取幂可得
$$
S_3(1/2)=
\begin{pmatrix}1&1/2&1/16\\1/2&1&1/2\\1/16&1/2&1\end{pmatrix}.
$$
指定二阶子式为 $(1/2)^2-1/16=3/16$。写 $a=1/2$、$b=1/16$，三阶行列式沿第一行展开为
$$
1-a^2-a(a-ab)+b(a^2-b)=1-2a^2+2a^2b-b^2=135/256.
$$
两值都严格正。

</div>

<div data-mb-solution="answer-tp-02-rank-one-smoothing" data-mb-for="tp-02-rank-one-smoothing">

**2.4。** $S_2(t)e_1=(1,t)^{\mathsf T}$，而 $e_2^{\mathsf T}S_3(t)=(t,1,t)$，因此乘积为
$$
\begin{pmatrix}1\\t\end{pmatrix}
\begin{pmatrix}t&1&t\end{pmatrix}.
$$
一阶子式全正，所有二阶子式均为零，因为两列总成比例。这也与 $A$ 的秩为 $1$ 相符。

</div>

<div data-mb-solution="answer-tp-02-approximation-boundary" data-mb-for="tp-02-approximation-boundary">

**2.5。** 固定任一行列指标处，子式连续，所以其正值序列的极限非负。对所有子式重复这个论证，就得到 TN 极限。取
$$
A_k=\begin{pmatrix}1+1/k&1\\1&1+1/k\end{pmatrix},\qquad k\ge1.
$$
矩阵元全正，行列式为 $2/k+1/k^2>0$，故 $A_k$ 是秩 $2$ 的 TP 矩阵。其极限是各格等于 $1$ 的秩 $1$ 矩阵。另一方面，两个 $S$ 矩阵可逆，所以将这个极限左右各乘一个 $S$，秩继续为 $1$。

</div>

## 第三章

[返回第三章习题](03_variation_diminution.md#习题)

<div data-mb-solution="answer-tp-03-polynomial-evaluation" data-mb-for="tp-03-polynomial-evaluation">

**3.1。** $Ax$ 是 $-2+3t-t^2=-(t-1)(t-2)$ 在 $1,2,3$ 的值，故为 $(0,0,-2)^{\mathsf T}$。输入的符号依次是负、正、负，所以 $V(x)=2$。输出删去两个零后只剩一个负项，故 $V(Ax)=0$。

</div>

<div data-mb-solution="answer-tp-03-compressed-columns" data-mb-for="tp-03-compressed-columns">

**3.2。** 两块的绝对值系数为 $(2,1)$ 和 $(1,2)$，所以两列是在 $t=1,2,3$ 处取样的 $2+t$ 与 $t^2+2t^3$，即 $(3,4,5)^{\mathsf T}$ 和 $(3,20,63)^{\mathsf T}$。最前两行得 $3\cdot20-3\cdot4=48$。输出为第一列减第二列，等于 $(0,-16,-58)^{\mathsf T}$。

</div>

<div data-mb-solution="answer-tp-03-rank-two" data-mb-for="tp-03-rank-two">

**3.3。** 所有矩阵元非负。取两行对应 $s<t$，三种两列组合的行列式依次是 $t-s$、$2(t-s)$、$0$。第三列是第二列的两倍，故三阶子式均为零。前两列不成比例，所以秩为 $2$。取 $x=(1,-2,0)^{\mathsf T}$，则输出为 $(1,-1,-3,-5)^{\mathsf T}$，正好有一次变号。

</div>

<div data-mb-solution="answer-tp-03-zero-convention" data-mb-for="tp-03-zero-convention">

**3.4。** 用 $A=I_3$ 与 $x=(1,0,1)^{\mathsf T}$。单位阵 TN，$Ax=x$。删去零后只剩两个正项，因此 $V(x)=V(Ax)=0$。若把中间零换成 $-1$，符号变成正、负、正，得到最大的 $V^+(Ax)=2$。定理 3.4 对 $V$ 给出上界，此处 $V(Ax)=0$ 仍符合它。

</div>

<div data-mb-solution="answer-tp-03-zigzag-input" data-mb-for="tp-03-zigzag-input">

**3.5。** $V(x)=1$，而 $Bx=(2,-2,1,-3)^{\mathsf T}$，$V(Bx)=3$。取第二和第三行、全部两列，其行列式为 $1\cdot2-3\cdot3=-7$。若存在 TP 序列收敛到 $B$，这处子式的数值就从正数收敛到 $-7$，与子式的连续性矛盾。

</div>
