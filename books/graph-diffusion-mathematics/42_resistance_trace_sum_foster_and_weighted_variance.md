# 第四十二章　从局部电阻距离到全图谱和：Foster 恒等式、Kirchhoff 指数及带权平方离散度

上一章建立了有限图电阻度量的平方欧氏嵌入和双中心化。本章转向其整体量：把每条边的电阻距离乘边权后加总，竟只得到顶点数减一；把所有顶点对的电阻距离加总，则直接读出 Laplace 广义逆的迹。我们还考察任意顶点概率分布的平均距离，并由算术调和平均给出固定总边权下的最小可能整体离散度。全章只讨论有限无向图的这些数学结构。

## 42.1　边权与电阻的加权投影

沿用第41章的连通无向图与 Laplace 矩阵 $L$。任意为每条正权无向边指定一个方向 $e=(i,j)$（方向只为记号，不改变图），设 $b_e=e_i-e_j$，令 $A$ 是以 $b_e$ 为列的关联矩阵，$W$ 是边权 $w_e>0$ 的对角矩阵。若边数为 $m$，则 $A\in\mathbb R^{n\times m}$、$W\in\mathbb R^{m\times m}$，并有

$$
 L=AWA^{\mathsf T}=\sum_e w_e b_e b_e^{\mathsf T}.
$$

定义边空间中的矩阵

$$
 P=W^{1/2}A^{\mathsf T} L^+ A W^{1/2}.
 \tag{42.1}
$$

**定理 42.1（Foster 恒等式及单边范围）。** 矩阵 $P$ 是秩为 $n-1$ 的正交投影，其第 $e$ 个对角元恰为 $w_e R_{ij}$。所以

$$
 \sum_{e=(i,j)}w_eR_{ij}=n-1,\qquad
 0<w_eR_{ij}\le1 .
 \tag{42.2}
$$

且对一条正权边 $e=(i,j)$，有 $w_eR_{ij}=1$ 当且仅当删除这条边（包括其总权重）会使图不连通，即该边为桥。

**证明。** $P=P^{\mathsf T}$，且

$$
 P^2=W^{1/2}A^{\mathsf T}L^+LL^+AW^{1/2}=P,
$$

这里使用 $L^+LL^+=L^+$。因此它为正交投影。令 $C=AW^{1/2}$，有 $CC^{\mathsf T}=L$，而 $\operatorname{im}C=\mathbf1^\perp$（因为 $\ker C^{\mathsf T}=\ker L=\operatorname{span}(\mathbf1)$）。对 $C^{\mathsf T}x$，

$$
 P C^{\mathsf T}x=C^{\mathsf T}L^+Lx=C^{\mathsf T}Jx
                   =C^{\mathsf T}x.
$$

同时 $\operatorname{im}P\subseteq\operatorname{im}C^{\mathsf T}$，故 $\operatorname{im}P=\operatorname{im}C^{\mathsf T}$，其维数为 $n-1$。由 (42.1)，第 $e$ 个对角元 $P_{ee}=w_e b_e^{\mathsf T}L^+ b_e=w_e R_{ij}$。正交投影的迹为秩，对角元介于零和一，且 $w_e R_{ij}>0$ 对正权边端点成立，得到 (42.2)。

对桥的刻画，记边空间标准向量 $q_e$（区别于顶点空间 $e_i$）。$P_{ee}=\langle q_e,Pq_e\rangle=\|Pq_e\|^2$，所以等于一当且仅当 $q_e\in\operatorname{im}P=\operatorname{im}(W^{1/2}A^{\mathsf T})$。若存在 $u$ 使 $W^{1/2}A^{\mathsf T}u=q_e$，则在每条不同于 $e$ 的边上，$u$ 的两端值相同，而在 $e$ 上两边顶点的差非零。如果删去 $e$ 后仍连通，以上相等沿其他边传播，迫使所有顶点的 $u$ 相同，矛盾。故 $e$ 必为桥。

反过来若 $e$ 为桥，则删去它后其两个端点落在不同连通分支。取 $u$ 在各分支上为常数，并使沿 $e$ 的有向差为 $1/\sqrt{w_e}$；其他边全在同一分支内，差为零。所以 $W^{1/2}A^{\mathsf T}u=q_e$，从而 $P_{ee}=1$。证毕。

这一定理说明单个乘积 $w_eR_{ij}$ 的大小是边空间中某个投影坐标的平方长度。它们虽然随图结构变化，却必须满足严格的总和恒等式；特别是树的每条边均为桥，每项恰为一，边数本身就是 $n-1$。

## 42.2　把全部顶点对的距离加总

令（无序不同顶点对的）总电阻

$$
 \mathcal K(G)=\sum_{1\le i<j\le n}R_{ij}.
$$

这一量称为图的 Kirchhoff 指数。由第41章无中心平移的欧氏嵌入 $v_i=(L^+)^{1/2}e_i$，有 $\sum_i v_i=0$。

**定理 42.2（总电阻与迹的谱公式）。** 设 $L$ 的非零本征值为 $\lambda_2,\ldots,\lambda_n$，则

$$
 \mathcal K(G)=n\,\operatorname{tr}L^+
                    = n\sum_{j=2}^n \frac1{\lambda_j}.
 \tag{42.3}
$$

**证明。** 展开平方距离并利用中心化条件，

$$
 \begin{aligned}
 2\mathcal K(G)
  &=\sum_{i,j}\|v_i-v_j\|^2\\
  &=2n\sum_i\|v_i\|^2-2\Bigl\|\sum_i v_i\Bigr\|^2\\
  &=2n\operatorname{tr}L^+.
 \end{aligned}
$$

最后一步用了 $v_i$ 是 $(L^+)^{1/2}$ 的列向量，其平方长度总和恰是该矩阵的 Frobenius 范数平方，也就是 $\operatorname{tr}L^+$。将谱表达代入即证。证毕。

可以用等价的矩阵方式核对：

$$
 \sum_{i<j}(e_i-e_j)(e_i-e_j)^{\mathsf T}
      =nI-\mathbf1\mathbf1^{\mathsf T}=nJ.
$$

对角元均为 $n-1$，不同的两坐标之间只在相应顶点对出现 $-1$，所以等式成立。与 $L^+$ 作迹配对，就又得到 (42.3)。

## 42.3　概率分布下的电阻均值与平方离散度

现在不要求均匀选取顶点。给定概率向量 $p=(p_1,\ldots,p_n)^{\mathsf T}$，$p_i\ge0$、$\sum_i p_i=1$。设随机顶点 $X,Y$ 独立具有分布 $p$。定义欧氏嵌入的加权中心 $\bar v_p=\sum_i p_i v_i$，以及对角矩阵 $D_p=\operatorname{diag}(p_1,\ldots,p_n)$。

**定理 42.3（任意顶点分布的平均电阻）。** 有

$$
 \begin{aligned}
 \mathbb E R_{XY}
    &=2\sum_i p_i\|v_i-\bar v_p\|^2\\
    &=2\operatorname{tr}\bigl(L^+(D_p-pp^{\mathsf T})\bigr).
 \end{aligned}
 \tag{42.4}
$$

**证明。** 因 $X,Y$ 独立同分布，

$$
 \mathbb E\|v_X-v_Y\|^2
   =2\sum_i p_i\|v_i\|^2-2\Bigl\|\sum_i p_i v_i\Bigr\|^2,
$$

而右端恰为两倍中心化平方离散度。又 $\|v_i\|^2=(L^+)_{ii}$、$\|\bar v_p\|^2=p^{\mathsf T}L^+p$，写成迹即得第二式。证毕。

特别当 $p=\mathbf1/n$ 时，$\bar v_p=0$，$D_p-pp^{\mathsf T}=J/n$，所以

$$
 \mathbb E R_{XY}=\frac2n\operatorname{tr}L^+
             =\frac{2}{n^2}\mathcal K(G).
 \tag{42.5}
$$

若改成从所有无序不同顶点对中均匀选取，则平均电阻为 $\mathcal K(G)/\binom n2$，与这里允许 $X=Y$ 时的公式差一个因子。区别源于概率抽样方式，而不是谱表示的矛盾。

对固定图，$p\mapsto\mathbb E R_{XY}$ 是概率单纯形上的凹二次函数：由 (42.4)，对角迹部分线性，而 $-2p^{\mathsf T}L^+p$ 凹。因为 $L^+$ 在零和空间严格正定，任意两个不同概率向量的差在该空间非零，故该函数在单纯形上的非退化线段实际严格凹。因此最大平均电阻的概率分布存在且唯一（单纯形紧、函数连续）；这一结论不自动说明此分布均匀，除非图的某种对称性进一步迫使最大点均匀。

## 42.4　总边权固定时的谱下界

设 $W_{\rm tot}=\sum_e w_e>0$ 为全部无向边权之和。由于 $L$ 对角元是加权度数，$\operatorname{tr}L=2W_{\rm tot}$。于是 $\sum_{j=2}^n\lambda_j=2W_{\rm tot}$。

**定理 42.4（整体电阻的总权重下界）。** 对任意上述连通图，

$$
 \mathcal K(G)\ge\frac{n(n-1)^2}{2W_{\rm tot}}.
 \tag{42.6}
$$

若在全部连通非负权无向图中比较，给定顶点数和总边权，等号成立当且仅当图为每条边同权的完整图，且边权为 $2W_{\rm tot}/[n(n-1)]$。

**证明。** 对正本征值用 Cauchy–Schwarz，

$$
 \left(\sum_{j=2}^n \lambda_j\right)
       \left(\sum_{j=2}^n\lambda_j^{-1}\right)\ge(n-1)^2.
$$

代入迹和 (42.3) 即得 (42.6)。等号成立当且仅当所有正本征值相等，设共同值为 $\lambda=2W_{\rm tot}/(n-1)$。由于常数空间为核，而在 $\mathbf1^\perp$ 上是同一个本征值，谱分解给 $L=\lambda J$。所以每个非对角元都是 $-\lambda/n$，即所有不同顶点间均有正边权 $\lambda/n=2W_{\rm tot}/[n(n-1)]$。反向该图的 Laplace 矩阵正好为 $\lambda J$，故取得等号。证毕。

如果比较的图类另有限制，例如仅允许某种指定边集合，完整等权图可能不在该图类中；则 (42.6) 仍是有效下界，但不保证该图类中有等号情形。这里的精确最小值适用于允许全部顶点对连接的非负权图类。

## 42.5　路径图与完整图核对

取 $n$ 点单位边权路径图，沿路径每条边都是桥，由定理42.1 单边电阻为一。由定理41.2，任意中间顶点给三角等号，所以 $R_{ij}=j-i$ 对 $i<j$ 成立。将一对顶点的距离展开为跨过的边数，再从边的角度计数：第 $k$ 条边（分隔前 $k$ 点和后 $n-k$ 点）包含于 $k(n-k)$ 对顶点的唯一路径。故

$$
 \mathcal K(G)=\sum_{k=1}^{n-1}k(n-k)
             =\frac{n(n^2-1)}6.
 \tag{42.7}
$$

例如 $n=4$ 的路径总电阻为十，由 (42.3) 其 $\operatorname{tr}L^+=5/2$。对 $n$ 点完整图，若每条边权为 $w>0$，则 $L=nwJ$，$L^+=(nw)^{-1}J$，于是每对不同顶点的电阻均为 $2/(nw)$，从而 $\mathcal K(G)=(n-1)/w$。该结果也与 (42.6) 等号代入总权重 $W_{\rm tot}=\binom n2w$ 一致。

两个例子同时满足 Foster 恒等式：路径的边数为 $n-1$、每项为一；完整图有 $n(n-1)/2$ 条边、每项 $wR=2/n$，两边相乘仍为 $n-1$。然而整体总电阻 (42.7) 和完整图的值可以明显不同，因为 Foster 恒等式只对正权边及其权重求和，而 Kirchhoff 指数涵盖全部顶点对。

**小结。** 有效电阻的边空间投影给固定加权总和与桥的判定；中心化欧氏嵌入给全体顶点对的谱迹恒等式和任意概率的加权离散度；对正本征值作算术调和平均比较则给固定总边权下的最小整体电阻。

## 习题

<div data-mb-exercise="ch42-ex01">

在 $Q$ 为三点完整图（所有边权为二）时，计算每条边的 $w_eR_e$，验证 Foster 恒等式；求该图的 Kirchhoff 指数。

</div>

<div data-mb-exercise="ch42-ex02">

设连通图只有三个顶点，且图为两边路径，边权分别为 $a,b>0$。利用桥的条件与三角等号，求三个顶点对的电阻以及总电阻。

</div>

<div data-mb-exercise="ch42-ex03">

对四顶点单位边权路径，令 $X,Y$ 独立且各以概率 $1/2$ 取两个端点，不选取其他点。直接由定义求 $\mathbb ER_{XY}$，并与同一图上的均匀四点采样均值比较。

</div>

<div data-mb-exercise="ch42-ex04">

固定顶点数 $n=5$、总边权 $W_{\rm tot}=10$。计算 (42.6) 的下界，在全部正权无向图中给一个取得等号的图，并求其各对不同顶点的电阻。

</div>

<div data-mb-exercise="ch42-ex05">

对 $n$ 点完整等权图（每边权重 $w$），利用电阻距值相同这一性质，推导任意概率分布 $p$ 下 $\mathbb ER_{XY}$，并证明其最大值在均匀分布取得。

</div>
