# 第一百四十二章　张量展开、多线性秩与张量秩

矩阵的秩既可定义为列空间维数，也表示将矩阵写成若干秩一矩阵之和所需的最少项数。对于三阶及更高阶张量，上述两种刻画不再等价。可以固定一个因子，将其他因子指标合并为矩阵的列指标，得到一个展开矩阵及其秩；也可以直接要求将张量写成若干纯张量之和。本章证明各因子展开秩刻画包含原张量的最小乘积子空间，并通过一个具体三阶张量说明展开秩与张量秩可以不同。

## 142.1 固定一个因子的矩阵展开

设 $V_1,\ldots,V_k$ 为有限维实或复向量空间，$k\ge2$，$\dim V_i=n_i\ge1$。固定各空间的一组基，用坐标表示张量
$$
T\in V_1\otimes\cdots\otimes V_k,\qquad
T=(T_{j_1,\ldots,j_k}).
$$
对每个固定的因子索引 $i\in\{1,\ldots,k\}$，定义第 $i$ 模展开矩阵 $T_{(i)}$：其行指标为 $j_i\in\{1,\ldots,n_i\}$，列指标为其余因子的有序组合 $(j_h)_{h\ne i}$（按固定字典序），对应矩阵元素为原张量的坐标 $T_{j_1,\ldots,j_k}$。故矩阵大小为
$$
n_i\times\left(\prod_{h\ne i}n_h\right).
$$
称 $r_i=\operatorname{rank}T_{(i)}$ 为该模的展开秩，序列 $(r_1,\ldots,r_k)$ 称为多线性秩。

不依赖坐标地表述，这个展开矩阵表示线性映射
$$
\left(\bigotimes_{h\ne i}V_h\right)^*\to V_i,
$$
该映射将其余因子上的线性泛函与张量缩并，保留第 $i$ 个因子。定义 $W_i\subseteq V_i$ 为该映射的像。则 $\dim W_i=r_i$，因此上述各秩不依赖坐标基及其余指标的排列次序。

## 142.2 最小的因子空间

**定理 142.1。** 对每个张量 $T$，其展开像空间 $W_1,\ldots,W_k$ 满足
$$
T\in W_1\otimes\cdots\otimes W_k.
\tag{142.1}
$$
并且若存在子空间 $U_i\subseteq V_i$ 使 $T\in U_1\otimes\cdots\otimes U_k$，则对每个 $i$ 都有 $W_i\subseteq U_i$。

**证明。** 先固定任意因子 $i$。取其余张量积空间 $\bigotimes_{h\ne i}V_h$ 的一组基，并将 $T$ 视为 $V_i$ 与其余因子的二阶张量。它可写成 $\sum_\ell w_\ell\otimes f_\ell$，其中 $f_\ell$ 为该基，$w_\ell$ 为展开矩阵的列向量（因子在原来顺序中还原）。因此每个 $w_\ell$ 属于展开像 $W_i$，故张量在第 $i$ 个因子方向上限制在 $W_i$。

在各 $V_i$ 上任取内积，令 $P_i$ 为到 $W_i$ 的正交投影。把第 $i$ 个因子上的 $P_i$ 延伸成整个张量空间上的算子
$$
\widetilde P_i=I\otimes\cdots\otimes P_i\otimes\cdots\otimes I,
$$
则由上述表示 $\widetilde P_iT=T$。这些算子作用于不同因子，因而互相交换，且其乘积等于 $P_1\otimes\cdots\otimes P_k$。于是
$$
T=(P_1\otimes\cdots\otimes P_k)T.
$$
右侧必属于各 $W_i$ 的张量积，得 (142.1)。

反过来若 $T\in U_1\otimes\cdots\otimes U_k$，则以各 $U_h$ 中向量构成的纯张量线性组合表示 $T$。任意其他因子的线性泛函缩并后，剩余第 $i$ 因子始终属于 $U_i$，故整个缩并像 $W_i$ 含于 $U_i$。$\square$

因此展开秩刻画每个因子方向上的最小支撑维数。选 $W_i$ 的基并把 $T$ 用这些基重写，可用大小为 $r_1\times\cdots\times r_k$ 的系数数组完整表示原张量。不过这些维数还不足以确定将张量分解为纯张量之和所需的项数。

## 142.3 张量秩的上界与下界

定义张量秩 $\operatorname{rank}_{\otimes}T$ 为使
$$
T=\sum_{\ell=1}^R v_{1,\ell}\otimes\cdots\otimes v_{k,\ell}
$$
成立的最少项数 $R$；约定零张量的秩为零。有限维张量都可由有限个标准纯张量表示，因此这一最小值定义良好。

**命题 142.2。** 对任意非零张量 $T$，有
$$
\max_{1\le i\le k}r_i\le\operatorname{rank}_{\otimes}T
\le\min_{1\le i\le k}\prod_{h\ne i}r_h.
\tag{142.2}
$$
对零张量，两侧按实际展开秩均为零，亦成立。

**证明。** 若 $T$ 已写为 $R$ 个纯张量之和，则每个纯张量沿任一因子展开都是秩至多一的矩阵。由矩阵秩的次可加性，每个展开秩 $r_i\le R$，对所有表示取最小的 $R$ 和最大的 $r_i$ 得左侧界。

为证明上界，固定因子 $i$，由定理 142.1 可在 $W_h$ 中各选基。将除 $i$ 外的所有指标固定，每一组指标决定一个 $W_i$ 中的系数向量，将该向量与其余因子对应的基向量张量相乘。对全部指标组合求和即可得到原张量，这种表示至多有 $\prod_{h\ne i}r_h$ 项。对于每个因子均成立相应上界，故可取最小值。零张量的全部展开矩阵都为零，$k\ge2$ 保证每个乘积至少含一个零因子，因此零张量也满足上下界。$\square$

当 $k=2$ 时，两个展开矩阵互为转置，故展开秩相同，两边界恰一致，与普通矩阵秩等于最少秩一项数的结论相符。当 $k\ge3$ 时，通常不能据此确定张量秩。

## 142.4 展开秩不能确定张量秩

在 $\mathbb F^2\otimes\mathbb F^2\otimes\mathbb F^2$ 中（$\mathbb F=\mathbb R$ 或 $\mathbb C$），取
$$
T=e_1\otimes e_1\otimes e_2
+e_1\otimes e_2\otimes e_1
+e_2\otimes e_1\otimes e_1.
\tag{142.3}
$$
固定第一因子，将 $T$ 写成二阶矩阵切片
$$
T=e_1\otimes M_1+e_2\otimes M_2,\quad
M_1=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
M_2=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$
两个矩阵线性无关，故第一模展开秩为二。因 (142.3) 对三个因子的排列完全对称，其余两个展开秩也为二。

**命题 142.3。** (142.3) 中的张量秩恰为三。

**证明。** 式 (142.3) 给出了三项表示，故张量秩不超过三。若可写成两个纯张量之和，则有形式
$$
T=a_1\otimes (b_1\otimes c_1)+a_2\otimes(b_2\otimes c_2).
$$
第一模展开秩等于二，意味着 $a_1,a_2$ 线性无关，而矩阵 $b_1c_1^{\mathsf T},b_2c_2^{\mathsf T}$ 也非零且线性无关：如果其中一组相关，第一模展开矩阵的秩便至多一。由于 $a_1,a_2$ 在第一因子中构成一组基，使用其对偶基缩并第一因子可得两个独立的秩一矩阵，且它们张成的空间恰为 $\operatorname{span}(M_1,M_2)$。

然而该空间中的任意矩阵为
$$
sM_1+tM_2=\begin{pmatrix}t&s\\s&0\end{pmatrix},
\qquad \det(sM_1+tM_2)=-s^2.
$$
要成为非零秩一矩阵必须 $s=0$，此时只剩 $M_2$ 的一个标量倍数。故该切片空间中的非零秩一矩阵均属于同一一维子空间，不能包含两个线性无关的秩一矩阵，矛盾。因此张量秩至少为三，结合显式表示即得等号。$\square$

这个例子在实数和复数域中都成立，因为两个数域中 $s^2=0$ 都推出 $s=0$。所以即使三个展开矩阵的秩都等于二，也不能据此推出张量秩等于二。

## 习题

<div data-mb-exercise="ch142-ex01">

**142.1** 在 $\mathbb R^2\otimes\mathbb R^3\otimes\mathbb R^2$ 中取非零纯张量 $a\otimes b\otimes c$。求三个展开秩、相应最小因子空间和张量秩。

</div>

<div data-mb-exercise="ch142-ex02">

**142.2** 对三阶张量 $T=e_1\otimes f_1\otimes g_1+e_1\otimes f_2\otimes g_2$，其中三因子的基均按所示指标独立，求各模的展开秩与张量秩，明确最小第一因子空间。

</div>

<div data-mb-exercise="ch142-ex03">

**142.3** 对三阶张量 $T=e_1\otimes e_1\otimes e_1+e_2\otimes e_2\otimes e_2$，写出第一模展开矩阵（其余两指标按字典序排列），求多线性秩和张量秩。

</div>

<div data-mb-exercise="ch142-ex04">

**142.4** 对命题 142.3 中的张量，直接写出第一模展开矩阵，求秩；再利用两个矩阵切片的行列式说明为何不能仅用两个纯张量表示。

</div>

<div data-mb-exercise="ch142-ex05">

**142.5** 设非零三阶张量的多线性秩是 $(2,3,4)$。仅利用 (142.2) 给出其张量秩的整数下、上界，并说明它为什么必属于某个 $2\times3\times4$ 的因子子空间张量积。

</div>
