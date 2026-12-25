# 第二百九十四章　行列式基测度的条件核更新：已固定若干元素后，剩余选择仍能用一个投影控制吗？

上一章证明，带行列式平方权的随机基可通过投影矩阵的主子式描述全部包含概率。实际采样或约束推断时，我们往往已经知道某些元素入选或者没有入选，需要处理条件分布。本章将导出包含与排除两种简单的核更新：前者减去一个秩一矩阵，后者加上一个秩一矩阵。它们维持投影性质，使条件后仍有可计算的行列式概率，并给出逐元素的精确采样过程。

## 294.1 一般投影核分布及其确定性

设 $E$ 是有限元素集，$B\subseteq E$ 为随机子集。若存在实对称投影矩阵 $K$（即 $K^2=K$），使
$$
 \mathbb P(S\subseteq B)=\det K_{S,S}\qquad(S\subseteq E),
 \tag{294.1}
$$
称其为投影型行列式子集分布。上一章的行列式加权随机基提供了此定义的具体例子。

全部包含概率唯一决定该分布。事实上对任意 $T\subseteq E$，由容斥原理，
$$
 \mathbb P(B=T)
 =\sum_{U\subseteq E\setminus T}(-1)^{|U|}
      \mathbb P(T\cup U\subseteq B).
 \tag{294.2}
$$
理由是事件 $B=T$ 要求 $T\subseteq B$ 并且其余元素全部不出现，逐个对这些禁止出现事件容斥即可。因此若我们为某个条件分布计算出全部包含概率，也就确定了该条件分布，不必列举指数多个精确子集概率。

另一个有用性质是，若投影秩为 $r$，则随机子集的大小几乎必为 $r$。由式 (294.1) 以及投影核的性质，
$$
 \mathbb E|B|=\sum_i K_{ii}=\operatorname{tr}K=r.
$$
而任意两不同元素的包含变量协方差为 $-K_{ij}^2$，单元素方差为 $K_{ii}(1-K_{ii})$，因此
$$
 \operatorname{Var}|B|
 =\sum_i K_{ii}-\sum_{i,j}K_{ij}^2
 =\operatorname{tr}K-\operatorname{tr}K^2=0.
$$
从而大小为常数 $r$。这也可通过式 (293.4) 的全一变量特化来核对具体随机基分布。

## 294.2 条件包含：Schur 补更新

固定元素 $e\in E$，记 $J=E\setminus\{e\}$，按这个划分写核矩阵为
$$
 K=\begin{pmatrix}p&v^{\mathsf T}\\v&L\end{pmatrix},
 \qquad p=K_{ee},\quad v=K_{J,e},\quad L=K_{J,J}.
$$
当 $p>0$ 时，事件 $e\in B$ 的概率为 $p$，有意义定义条件剩余子集 $B'=B\setminus\{e\}$。

**定理（包含更新）。** 条件于 $e\in B$，剩余的包含概率由核
$$
 K^{+}=L-\frac{vv^{\mathsf T}}p
 \tag{294.3}
$$
给出，并且 $K^+$ 是投影，秩为 $\operatorname{rank}K-1$。

**证明。** 对任意 $S\subseteq J$，
$$
 \mathbb P(S\subseteq B'\mid e\in B)
 =\frac{\det K_{S\cup\{e\},S\cup\{e\}}}{p}
 =\det\left(L_{S,S}-\frac{v_Sv_S^{\mathsf T}}p\right).
$$
最后一步由块矩阵的 Schur 补公式：因 $p\ne0$，用首行消去首列的其他元素后，行列式分解成 $p$ 乘后续块的行列式。即得到式 (294.3) 的所有主子式表示。

再由 $K^2=K$ 的块关系，
$$
 \|v\|^2=p(1-p),\qquad Lv=(1-p)v,\qquad L^2=L-vv^{\mathsf T}.
 \tag{294.4}
$$
令 $D=vv^{\mathsf T}$，可得 $LD=DL=(1-p)D$、$D^2=p(1-p)D$。于是
$$
 \begin{aligned}
 (K^+)^2
 &=L-D-\tfrac{2(1-p)}pD+\tfrac{1-p}pD\\
 &=L-\tfrac1pD=K^+.
 \end{aligned}
$$
它对称且幂等，故为正交投影。迹为
$$
 \operatorname{tr}L-\frac{\|v\|^2}p
 =r-p-(1-p)=r-1.
$$
所以秩为 $r-1$，证毕。

若 $p=1$，式 (294.4) 说明 $v=0$，包含事件概率为一，更新就是删除原核中该行列，剩余秩下降一。若 $p=0$，包含事件概率为零，不应使用式 (294.3)。

## 294.3 条件排除：相反号的秩一更新

当 $p<1$ 时，事件 $e\notin B$ 的概率为 $1-p$。

**定理（排除更新）。** 条件于 $e\notin B$，剩余核为
$$
 K^{-}=L+\frac{vv^{\mathsf T}}{1-p},
 \tag{294.5}
$$
它仍是对称投影，秩为 $\operatorname{rank}K$。

**证明。** 对 $S\subseteq J$，设 $D_S=L_{S,S}$、$v_S=K_{S,e}$。将包含事件中的同时出现从无条件概率扣掉，
$$
 \mathbb P(S\subseteq B\mid e\notin B)
 =\frac{\det D_S-\det K_{S\cup\{e\},S\cup\{e\}}}{1-p}.
$$
对非空 $S$，块行列式恒等式给
$$
 \det\begin{pmatrix}p&v_S^{\mathsf T}\\v_S&D_S\end{pmatrix}
 =p\det D_S-v_S^{\mathsf T}\operatorname{adj}(D_S)v_S .
$$
若 $D_S$ 可逆，它来自 Schur 补公式；对奇异 $D_S$，由连续性（取趋于 $D_S$ 的可逆矩阵）仍成立。秩一行列式公式同样给
$$
 \det(D_S+\alpha v_Sv_S^{\mathsf T})
 =\det D_S+\alpha v_S^{\mathsf T}\operatorname{adj}(D_S)v_S .
$$
因此代入 $\alpha=(1-p)^{-1}$，条件包含概率恰为 $\det (K^-)_{S,S}$。$S=\varnothing$ 时两侧均为一。

由同样的式 (294.4)，
$$
 (K^-)^2
 =L-D+2D+\frac p{1-p}D
 =L+\frac1{1-p}D=K^-.
$$
并且 $\operatorname{tr}K^-=r-p+\|v\|^2/(1-p)=r$。故为秩 $r$ 的正交投影，证毕。

若 $p=0$，$v=0$，排除事件概率一，核更新为删除该行列；若 $p=1$，排除事件不可能，式 (294.5) 不适用。因而在合法的正概率条件下不会出现分母为零的问题。

## 294.4 条件负相关及逐点精确采样

由于两种更新均保持投影性质，任何一组已确定的包含与排除决策，只要该事件概率为正，就可依次使用这些公式获得剩余核。剩余元素的任意两点包含变量仍满足
$$
 \operatorname{Cov}(X_i,X_j\mid\text{已有决策})
 =-(K'_{ij})^2\le0,
$$
这里 $K'$ 是条件核。这是“在所有正概率坐标条件下仍两点负相关”的性质，不能仅由此自动推出任意单调函数之间的负关联。

这些更新还给出一个逐元素采样算法：从核 $K$ 开始，每次在剩余元素中任选 $e$，以当前 $K_{ee}$ 的概率决定包含它，否则排除它；使用式 (294.3) 或 (294.5) 更新核并从剩余集合中删除 $e$，直到无元素剩余。概率零或一的决策直接实行。因为每一步所用的正是原分布在此前决策下的条件概率，由链式概率公式，最终每个可能的子集被产生的概率与原分布一致。算法无需遍历全部基。包含时剩余秩下降一，排除时不变；最后矩阵大小为零、秩为零，所以每次采样正好包含初始秩数个元素。

例如 [第 293.4 节](293_determinantal_matroid_bases_and_real_stability.md) 的核
$$
 K=\frac13\begin{pmatrix}2&-1&1\\-1&2&1\\1&1&2\end{pmatrix}
$$
对应三种等概率二元基。先决定元素一，$p=2/3$。若包含，则核更新后为
$$
 \begin{pmatrix}1/2&1/2\\1/2&1/2\end{pmatrix};
$$
这意味着剩余元素二、三各以 $1/2$ 概率出现，而且不会同时出现。若排除，则核更新为 $I_2$，两剩余元素均必出现。这给出每个原基的概率 $1/3$，与直接计数一致。

## 习题

<div data-mb-exercise="ch294-ex01">

利用容斥公式 (294.2)，将 $E=\{a,b\}$ 时四个精确子集概率写成包含概率的表达式。

</div>

<div data-mb-exercise="ch294-ex02">

给定投影核 $K=\left[\begin{smallmatrix}1/2&1/2\\1/2&1/2\end{smallmatrix}\right]$，对元素一分别作包含与排除更新，计算剩余一维核。解释它们的概率含义。

</div>

<div data-mb-exercise="ch294-ex03">

由对称投影 $K$ 的块矩阵乘法直接推导式 (294.4)。若 $p=0$ 或 $p=1$，证明 $v=0$，解释确定性决定不会改变其他元素的包含分布。

</div>

<div data-mb-exercise="ch294-ex04">

在正文三元素例中，先排除元素二的概率是多少？计算排除后的两个剩余元素的核，并给出它们联合出现的条件概率。

</div>

<div data-mb-exercise="ch294-ex05">

设一个逐元素采样从秩为 $r$ 的投影核出发。证明任意正概率的决策路径，最终恰好包含 $r$ 个元素。再解释为什么逐次正确使用条件概率足以保证整个输出分布正确，而不只是其元素数正确。

</div>
