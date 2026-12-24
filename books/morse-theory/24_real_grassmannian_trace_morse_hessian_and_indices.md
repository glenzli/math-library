# 第二十四章　实 Grassmann 流形上的迹函数与 Morse 指标

从线性代数的角度看，选择一个 $k$ 维子空间使若干二次型读数之和最大的答案是选择最大的几个特征值方向。但从 Morse 理论的角度看，最大值和最小值只是这个函数的两个临界点，其他不稳定或混合的临界子空间也记录了流形的形状。以下使用子空间的局部图坐标直接求出迹函数的微分和 Hessian，将每个临界点的指标化成一组整数下标之间的次序关系。这样得到的不仅是极值，还包括整个函数的临界结构。

## 24.1 子空间的局部图坐标

记 $\operatorname{Gr}(k,n)$ 为 $\mathbb R^n$ 中全体 $k$ 维线性子空间构成的实 Grassmann 流形，假定 $1\le k<n$。在这里我们需要它的两个基本事实，可以从正交分解直接理解。一个子空间 $E$ 由其正交投影 $P_E$ 唯一确定，因而全空间可识别为实矩阵空间中满足

$$
P=P^\mathsf T,\qquad P^2=P,\qquad\operatorname{tr}P=k
$$

的集合。它闭、有界，故紧。

固定一个子空间 $E$，正交分解 $\mathbb R^n=E\oplus E^\perp$。在 $E$ 的一个邻域，每个子空间 $E'$ 到 $E$ 的正交投影限制 $P_E|_{E'}:E'\to E$ 可逆，因而 $E'$ 唯一写为某个线性映射 $X:E\to E^\perp$ 的图：

$$
E_X=\{v+Xv:v\in E\}.
$$

投影可逆是开条件，且在 $E'=E$ 当然成立。因此 $(n-k)\times k$ 的实矩阵 $X$ 提供一个以零矩阵为原点的局部坐标；不同图坐标之间通过线性映射的复合、分块矩阵求逆建立光滑坐标变换。这也解释了流形的维数 $k(n-k)$。

取固定的正交基，把 $E$ 与 $E^\perp$ 的坐标分别放在前后两部分，则图空间由矩阵

$$
B_X=\begin{pmatrix}\operatorname{Id}_k\\X\end{pmatrix}
$$

的列张成。它的投影矩阵为

$$
P_{E_X}=B_X(B_X^\mathsf TB_X)^{-1}B_X^\mathsf T
=\begin{pmatrix}\operatorname{Id}_k\\X\end{pmatrix}
(\operatorname{Id}_k+X^\mathsf TX)^{-1}
\begin{pmatrix}\operatorname{Id}_k&X^\mathsf T\end{pmatrix}.
$$

因为 $B_X$ 满列秩，$B_X^\mathsf T B_X$ 正定。直接乘法可验上述投影自伴、幂等且在 $B_X$ 的像上作用为恒等，因此确实不是任意一个到该空间的斜投影。

## 24.2 迹函数的一阶导数与临界子空间

取一个实对称矩阵 $A:\mathbb R^n\to\mathbb R^n$，定义

$$
f(E)=\operatorname{tr}(P_EA).
$$

在局部正交分解下，将 $A$ 写成

$$
A=\begin{pmatrix}A_0&C^\mathsf T\\C&A_1\end{pmatrix},
$$

其中 $C:E\to E^\perp$。利用上面的投影公式和迹循环性，

$$
f(E_X)=\operatorname{tr}\left[(\operatorname{Id}+X^\mathsf TX)^{-1}
(A_0+C^\mathsf TX+X^\mathsf TC+X^\mathsf TA_1X)\right].
$$

该表达式说明函数光滑，并提供直接微分的方法。

**命题 24.1（临界点条件）。** 子空间 $E$ 是 $f$ 的临界点，当且仅当 $AE\subseteq E$。对于实对称矩阵，这还等价于 $AP_E=P_EA$。

**证明。** 在图坐标原点，第一部分 $(\operatorname{Id}+X^\mathsf TX)^{-1}$ 没有线性项。因此对切方向 $Y:E\to E^\perp$，

$$
(df)_E(Y)=\operatorname{tr}(C^\mathsf TY+Y^\mathsf TC)=2\operatorname{tr}(C^\mathsf TY).
$$

若导数在所有 $Y$ 上为零，取 $Y=C$ 即得 $2\|C\|_{\mathrm F}^2=0$，故 $C=0$。反之当 $C=0$ 时导数显然为零。条件 $C=0$ 正是 $AE\subseteq E$；由于 $A$ 对称，此时也有 $AE^\perp\subseteq E^\perp$，故与直和分解上的投影交换。反过来，若交换成立，对任意 $v\in E$，$P_E Av=A P_Ev=Av$，所以 $Av\in E$。$\square$

接下来假设 $A$ 的本征值互异，按严格递增次序排列

$$
\lambda_1<\lambda_2<\cdots<\lambda_n,
$$

对应一组标准正交特征向量 $e_1,\ldots,e_n$。任何 $A$ 不变的子空间都由某些特征向量张成：事实上，对每个 $i$，谱投影到 $\mathbb R e_i$ 可写为多项式

$$
p_i(A)=\prod_{j\ne i}\frac{A-\lambda_j\operatorname{Id}}{\lambda_i-\lambda_j}.
$$

因为不变子空间被 $A$ 及其任意多项式保留，所以其中每个向量的所有谱分量也属于该子空间。由这些谱直线张成原子空间，得到全部临界子空间恰为

$$
E_I=\operatorname{span}(e_i:i\in I),\qquad I\subset\{1,\ldots,n\},\quad|I|=k.
$$

其总数为 $\binom nk$，临界值为 $\sum_{i\in I}\lambda_i$。不同临界点的临界值可能相同（例如若存在两个相同的特征值和），这不妨碍 Morse 函数的非退化性条件，后者要查看每点的 Hessian。

## 24.3 在临界子空间中求 Hessian

固定临界子空间 $E_I$，并按特征向量选取两侧正交基。此时 $C=0$，两对角块 $A_0,A_1$ 分别由 $i\in I$、$j\notin I$ 的特征值组成。由

$$
(\operatorname{Id}+X^\mathsf TX)^{-1}
=\operatorname{Id}-X^\mathsf TX+O(\|X\|^4)
$$

得到临界点附近的函数展开。

**定理 24.2（实 Grassmann 迹函数的 Morse 指标）。** 当特征值互异时，$f$ 是 Morse 函数。在临界点 $E_I$ 的图坐标中，其二次项为

$$
f(E_X)=f(E_I)+
\sum_{\substack{i\in I\\j\notin I}}(\lambda_j-\lambda_i)X_{ji}^2+O(\|X\|^4).
$$

所以 Hessian 的本征方向系数为 $2(\lambda_j-\lambda_i)$。若把 $I$ 写成 $i_1<\cdots<i_k$，Morse 指标为

$$
\operatorname{ind}(E_I)=\#\{(i,j):i\in I,j\notin I,j<i\}
=\sum_{l=1}^k(i_l-l).
$$

**证明。** 将逆矩阵展开和 $C=0$ 代回迹函数公式，得常数项 $\operatorname{tr}A_0$、二次项

$$
\operatorname{tr}(X^\mathsf TA_1X)-\operatorname{tr}(X^\mathsf TX A_0)
$$

以及至少四阶的余项。在所选特征坐标中，第一项为 $\sum_{i\in I,j\notin I}\lambda_j X_{ji}^2$，第二项为同样平方和加权 $\lambda_i$，相减得陈述的对角二次项。由于所有 $\lambda_j-\lambda_i$ 非零，Hessian 无零方向，故临界点非退化。

Hessian 的负方向恰对应 $\lambda_j<\lambda_i$，按递增次序就是 $j<i$。对第 $l$ 个选中的下标 $i_l$，它前面共有 $i_l-1$ 个下标，其中已有 $l-1$ 个属于 $I$，故可提供负方向的未选下标有 $i_l-l$ 个。相加即得指标。$\square$

这里 Hessian 系数中的倍数二来自二次展开的通常约定：若某个实坐标的二次项为 $a t^2$，其二阶导数为 $2a$。Morse 指标只计负号，所以不能因为遗漏倍数就声称 Hessian 的具体数值也正确。

## 24.4 临界点的极值、鞍点及重根边界

从指标公式可见，最小指标零仅在 $I=\{1,\ldots,k\}$ 时取得；最大指标 $k(n-k)$ 仅在 $I=\{n-k+1,\ldots,n\}$ 时取得。其他临界点指数介于其间，因此 Hessian 同时包含正负方向。由于 Grassmann 流形紧，$f$ 达到全局最大与最小，且极值必为临界点。结合临界值由特征值和给出，可以得到

$$
\min_E f(E)=\sum_{i=1}^k\lambda_i,\qquad
\max_E f(E)=\sum_{i=n-k+1}^n\lambda_i.
$$

例如在 $\operatorname{Gr}(2,4)$ 中，六个指标集为

$$
\begin{array}{c|cccccc}
I&(1,2)&(1,3)&(1,4)&(2,3)&(2,4)&(3,4)\\\hline
\operatorname{ind}(E_I)&0&1&2&2&3&4
\end{array}
$$

两处指标为二的鞍点提示即使只有六个临界点，也不能把全部中间临界点当成同一种拓扑变化。其临界值的顺序还依赖具体的特征值数列。

如果 $A$ 有重根，临界点条件仍适用，但临界子空间可能连续成族，此时并不一定是 Morse 函数。具体地，若一个临界子空间内部与其正交补都包含同一特征值的方向，则混合它们的图坐标方向有 $\lambda_j-\lambda_i=0$，Hessian 退化；完整的 Morse–Bott 处理需要考察临界子流形及法向 Hessian，而不能直接沿用本章的互异谱指标表。

## 习题

<div data-mb-exercise="ch24-ex01">

在 $\operatorname{Gr}(2,5)$ 上取互异递增谱，求临界子空间 $I=\{2,4\}$、$\{3,5\}$ 的指标，并写出分别对应的最大与最小临界子空间。

</div>

<div data-mb-exercise="ch24-ex02">

在 $k=1,n=3$ 中，令 $A=\operatorname{diag}(1,3,7)$。研究临界直线 $E_{\{2\}}$，用图坐标 $(x,y)$ 表示它附近的直线，并直接求迹函数的精确表达式和二次项。

</div>

<div data-mb-exercise="ch24-ex03">

令 $A=\begin{pmatrix}1&2\\2&3\end{pmatrix}$，取 $E=\operatorname{span}(e_1)$（这里 $e_1,e_2$ 是标准坐标基，不是特征基）。用图坐标 $X=(t)$ 求迹函数在 $t=0$ 的导数，说明该直线是否临界。

</div>

<div data-mb-exercise="ch24-ex04">

在 $\operatorname{Gr}(1,3)$ 中取 $A=\operatorname{diag}(1,1,4)$。找出全部临界直线，并说明为什么该函数不是 Morse 函数。给出任意一条位于二维低特征空间中的直线处的零 Hessian 方向。

</div>

<div data-mb-exercise="ch24-ex05">

证明互异谱情况下，对补集指标 $I^c$ 所对应的 $(n-k)$ 维临界子空间，有 $\operatorname{ind}(E_I)+\operatorname{ind}(E_{I^c})=k(n-k)$。解释这个结论如何对应正投影互补关系下的迹函数。

</div>
