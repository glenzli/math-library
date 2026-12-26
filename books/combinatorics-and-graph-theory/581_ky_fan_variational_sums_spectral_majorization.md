# 第五百八十一章　Ky Fan 谱和变分原理与矩阵主序：怎样在不追踪每根特征向量时比较整个谱？

谱主序不仅用于判断对角线可以取哪些值，还能够给矩阵相加、平均或改变观察子空间后的谱提供统一控制。即使两个实对称矩阵不共享特征基，也可以把最大的若干特征值之和理解为对所有固定维度的正交子空间进行优化。这种 Ky Fan 变分原理的关键是：沿任意一组正交方向观察到的总二次能量，其各特征方向的贡献系数处于零与一之间，且总和为子空间维度。本章在此前主序及投影对角判据的基础上严格证明变分公式，得到谱和的次可加性以及凸谱迹函数的凸性，并说明为何按下标直接相加每个特征值并不正确。

## 581.1 子空间压缩的迹

设 $A$ 是 $n\times n$ 实对称矩阵，特征值按不增序为 $\lambda_1(A)\ge\cdots\ge\lambda_n(A)$，对应一组正交单位特征向量 $v_1,\dots,v_n$。对一个有 $k$ 个正交单位列向量的矩阵 $U\in\mathbb R^{n\times k}$，即 $U^{\mathsf T}U=I_k$，定义它所观察的限制迹
$$
 \operatorname{tr}(U^{\mathsf T}AU)=\sum_{i=1}^k \langle Au_i,u_i\rangle.
$$
令 $P=UU^{\mathsf T}$，则 $P$ 是秩 $k$ 正交投影，迹循环性给 $\operatorname{tr}(U^{\mathsf T}AU)=\operatorname{tr}(PA)$。因此这个量只与子空间有关，不依赖所选子空间的具体正交基。

记 $S_k(A)=\sum_{i=1}^k\lambda_i(A)$，并令 $S_0(A)=0$。

## 581.2 Ky Fan 最大谱和原理

**定理 581.1（Ky Fan 变分公式）**　对于 $1\le k\le n$，
$$
 S_k(A)=\max_{U^{\mathsf T}U=I_k}\operatorname{tr}(U^{\mathsf T}AU)
       =\max_{\substack{P=P^{\mathsf T}=P^2\\\operatorname{rank}P=k}}
         \operatorname{tr}(PA). \tag{581.1}
$$
若 $1\le k<n$ 且 $\lambda_k(A)>\lambda_{k+1}(A)$，达到最大的子空间唯一，为前 $k$ 个特征值对应的特征子空间。

**证明**　两种最大值的等价来自第 581.1 节的正交基与投影关系。将任何候选投影在特征基下观察，记 $p_j=v_j^{\mathsf T}Pv_j=\|Pv_j\|^2$。这些量属于 $[0,1]$，和等于 $\operatorname{tr}P=k$。故
$$
 \operatorname{tr}(PA)=\sum_{j=1}^n p_j\lambda_j(A).
$$
对 $k<n$，用 $\sum_{j\le k}(1-p_j)=\sum_{j>k}p_j$，得
$$
 \begin{aligned}
 S_k(A)-\operatorname{tr}(PA)
 &=\sum_{j\le k}(1-p_j)\lambda_j(A)
   -\sum_{j>k}p_j\lambda_j(A)\\
 &\ge(\lambda_k(A)-\lambda_{k+1}(A))\sum_{j>k}p_j\ge0.
 \end{aligned}
$$
若 $k=n$，秩满投影只有 $I_n$，等式直接成立。取 $P$ 投影到 $\operatorname{span}(v_1,\dots,v_k)$，有 $p_j=1$（$j\le k$）和 $p_j=0$（$j>k$），达到上界。

若谱间隙严格为正，取等要求 $\sum_{j>k}p_j=0$，因各 $p_j$ 非负，这等价于 $Pv_j=0$ 对所有 $j>k$ 成立。因此投影的像空间包含于 $\operatorname{span}(v_1,\dots,v_k)$，又维数恰为 $k$，二者相等。这个子空间因严格谱间隙而不依赖前 $k$ 内部重根的特征基选择，故达到最大的子空间唯一。证毕。

对 $-A$ 使用同一结论，还可得到最小子空间迹，
$$
 \min_{U^{\mathsf T}U=I_k}\operatorname{tr}(U^{\mathsf T}AU)
 =\sum_{j=n-k+1}^n\lambda_j(A).
$$
也可以将最大化候选从正交投影扩大到所有满足 $0\preceq P\preceq I$、$\operatorname{tr}P=k$ 的实对称矩阵，最大值不变：在特征基下仍有上述相同的 $p_j$ 约束，且对应的最优投影仍在扩大后的集合中。这里 $P\preceq I$ 指 $I-P$ 半正定。

## 581.3 矩阵和的上谱主序

**定理 581.2（谱和次可加及主序）**　对同阶实对称矩阵 $A,B$ 和 $0\le t\le1$，
$$
 \begin{aligned}
 S_k(A+B)&\le S_k(A)+S_k(B),\\
 \lambda(tA+(1-t)B)
 &\preceq t\lambda(A)+(1-t)\lambda(B),
 \end{aligned} \tag{581.2}
$$
第二行的向量主序方向按第 577 章约定，右端向量按不增序排列。

**证明**　对任意秩 $k$ 投影 $P$，由变分原理
$$
 \operatorname{tr}(P(A+B))
 =\operatorname{tr}(PA)+\operatorname{tr}(PB)
 \le S_k(A)+S_k(B).
$$
取全体 $P$ 的最大值即得第一行。由于 $S_k(tA)=tS_k(A)$ 对 $t\ge0$ 成立，应用第一行于 $tA,(1-t)B$ 得第二行的全部前缀不等式；两侧总量都为 $t\operatorname{tr}A+(1-t)\operatorname{tr}B$，所以主序成立。证毕。

若两个矩阵同时有同一按不增序排列特征值的特征基，则谱和逐项恰为特征值之和，全部前缀取等。但若特征值顺序不对齐，即使矩阵可交换，也可能存在严格前缀不等式。例如
$$
 A=\operatorname{diag}(3,0),\qquad B=\operatorname{diag}(0,3).
$$
则 $A+B=3I_2$，它的谱为 $(3,3)$ 而排序谱的逐项和为 $(6,0)$，故严格主序。两矩阵的最大特征值之和是 6，但总和矩阵的最大特征值仅为 3。

## 581.4 凸谱迹函数

设有限凸函数 $f$ 定义在实区间 $I$ 上，实对称矩阵的谱在 $I$ 内时，定义其谱迹函数为
$$
 \mathcal F(A)=\operatorname{tr}f(A)=\sum_{j=1}^n f(\lambda_j(A)).
$$
这里 $f(A)$ 由谱分解定义，对重复特征值也不依赖具体特征基。如果 $I$ 是区间且两矩阵的谱都在其中，则 $tA+(1-t)B$ 的谱也在其中：其任意单位向量二次型为两矩阵二次型的凸组合，二者都处于 $I$ 中；对特征向量使用此论证即可。

**定理 581.3（凸谱迹的矩阵凸性）**　在以上条件下，
$$
 \operatorname{tr}f(tA+(1-t)B)
 \le t\operatorname{tr}f(A)+(1-t)\operatorname{tr}f(B).
$$

**证明**　由定理 581.2 及 Karamata 不等式，
$$
 \sum_i f(\lambda_i(tA+(1-t)B))
 \le \sum_i f(t\lambda_i(A)+(1-t)\lambda_i(B)).
$$
再对每项使用标量凸性，得到右端不超过 $\sum_i[t f(\lambda_i(A))+(1-t)f(\lambda_i(B))]$，这就是所求。证毕。

这是一个关于标量迹的凸性结论，并不声称算子不等式 $f(tA+(1-t)B)\preceq tf(A)+(1-t)f(B)$ 对任意凸函数成立。后者要求更强的算子凸性，不能用本定理替代。

## 581.5 习题

<div data-mb-exercise="ch581-ex01">

矩阵特征值为 $(5,2,-1)$，求沿任意二维子空间的压缩迹的最大值与最小值，并说明达到它们的子空间。

</div>

<div data-mb-exercise="ch581-ex02">

设 $A=\operatorname{diag}(4,1,0)$，投影秩为 1。若 $p_2+p_3=1/3$，用定理 581.1 证明观察迹至多为 3；指出什么方向能够达到这个上界。

</div>

<div data-mb-exercise="ch581-ex03">

给定实对称矩阵 $A,B$ 满足 $A\preceq B$，证明 $S_k(A)\le S_k(B)$ 对每个 $k$ 都成立。此结论是否自动意味着两个矩阵的迹相等？

</div>

<div data-mb-exercise="ch581-ex04">

设 $A=\operatorname{diag}(4,0)$、$B=\operatorname{diag}(0,2)$。计算 $\lambda((A+B)/2)$ 与 $(\lambda(A)+\lambda(B))/2$ 并核对主序关系。取 $f(t)=t^2$，计算凸谱迹不等式的两侧。

</div>

<div data-mb-exercise="ch581-ex05">

证明映射 $A\mapsto S_k(A)$ 是实对称矩阵空间上的凸函数；说明 $k=n$ 时它为何恰为线性函数。

</div>
