# 第四百二十三章　谱稀疏化、Laplacian 能量与有效电阻杠杆：哪些边真正决定一个图的全部二次型？

有些大图的边数非常多，而许多分析任务并不要求逐条保留所有邻接关系，只需要图上的 Dirichlet 能量、割容量或者点间有效电阻足够接近。谱稀疏化要求同时近似所有顶点向量的二次型，不仅仅是近似特定少量割。这一要求可以通过 Laplacian 的 Loewner 序来表达；进一步对其进行归一化，会出现每条边的有效电阻乘权重这一杠杆量，恰好决定哪些边在统一近似中更重要。

## 423.1 Laplacian 与谱近似

设 $G=(V,E,w)$ 为有限非空连通无向图，$n=|V|\ge2$，各边权 $w_e>0$。允许平行边（分别计权）；无须考虑自环，因为它们对下面的二次型无贡献。记 $e_v$ 为顶点 $v$ 对应的标准坐标向量。对每条边 $e=uv$ 任意选择一个方向，定义 $b_e=e_u-e_v$。加权 Laplacian 为

$$
 L=\sum_{e\in E}w_e b_eb_e^{\mathsf T}.
 \tag{423.1}
$$

每一项都与所取边方向无关。对任意实顶点向量 $x$，

$$
 x^{\mathsf T}Lx=\sum_{uv\in E}w_{uv}(x_u-x_v)^2.
$$

所以 $L$ 为对称半正定矩阵。若 $x^{\mathsf T}Lx=0$，每条边的端点坐标必相同，连通性推出 $x$ 是常数向量。反过来常数向量都在核内，故 $\ker L=\operatorname{span}\{\mathbf1\}$。记

$$
 U=\{x\in\mathbb R^n:\mathbf1^{\mathsf T}x=0\},
$$

此空间维数为 $r=n-1$，且 $L$ 限制在 $U$ 上正定。下面所有矩阵逆及平方根的逆均指在 $U$ 上进行；它们在常数方向上延拓为零，便给出相应的广义逆表示。

对另一同顶点集的加权图 $\widetilde G$，若其 Laplacian $\widetilde L$ 满足

$$
 (1-\varepsilon)L\preceq\widetilde L\preceq(1+\varepsilon)L,
 \quad 0<\varepsilon<1,
 \tag{423.2}
$$

则称其为 $G$ 的 $\varepsilon$ 谱近似；符号 $\preceq$ 表示矩阵差为半正定。若 $\widetilde G$ 只保留原图的部分边并重新赋予正权重，称为谱稀疏化图。式 (423.2) 等价于对所有实向量 $x$ 同时保持能量：

$$
 (1-\varepsilon)x^{\mathsf T}Lx
 \le x^{\mathsf T}\widetilde Lx
 \le(1+\varepsilon)x^{\mathsf T}Lx.
 \tag{423.3}
$$

这是一个关于全体向量的统一约束，不能仅通过在几个随机向量上测试成立就证明整个谱近似成立。

## 423.2 割容量和有效电阻的保持

首先对任意顶点集 $S$，取 $x=\mathbf1_S$，则 $x^{\mathsf T}Lx$ 恰是跨越割 $S\mid V\setminus S$ 的总边权。由式 (423.3)，所有割容量同时在相对误差 $\varepsilon$ 内保持。这说明谱近似必然蕴含割近似。但反向并不是从指示向量不等式直接得出：一般向量的二次型需要覆盖比指示向量更大的测试范围。

其次，若式 (423.2) 成立，$\widetilde L$ 在 $U$ 上也正定，因为对非零 $x\in U$，原能量为正，而 $1-\varepsilon>0$。所以 $\widetilde G$ 连通（若不连通，则每个分支常数、整体和零的某个非零向量会给零能量）。

记 $L^+$ 为 $L$ 在 $U$ 上的逆在常数方向延拓为零后的矩阵，对顶点 $a,b$ 的有效电阻定义为

$$
 R_G(a,b)=(e_a-e_b)^{\mathsf T}L^+(e_a-e_b).
 \tag{423.4}
$$

这与电网络解释相符，边权是电导，单位电流从 $a$ 入网并从 $b$ 出网时的电势差等于该量。下一节还会从最小流能量直接证明这一解释。

为比较两图的有效电阻，在 $U$ 上用 $L^{-1/2}$ 对式 (423.2) 作合同变换，得到

$$
 (1-\varepsilon)I\preceq
     M=L^{-1/2}\widetilde L L^{-1/2}
    \preceq(1+\varepsilon)I.
$$

因 $M$ 为正定实对称矩阵，它的特征值均位于区间 $[1-\varepsilon,1+\varepsilon]$。逆矩阵的特征值是对应倒数，因此

$$
 \frac1{1+\varepsilon}I\preceq M^{-1}
       \preceq\frac1{1-\varepsilon}I.
$$

再合同乘以 $L^{-1/2}$，得到

$$
 \boxed{\frac1{1+\varepsilon}L^+
       \preceq\widetilde L^+
       \preceq\frac1{1-\varepsilon}L^+.}
 \tag{423.5}
$$

这里矩阵不等式在 $U$ 上成立，对常数方向的零延拓后仍成立。取二端点差向量的二次型即得对应的电阻近似

$$
 \frac{R_G(a,b)}{1+\varepsilon}
 \le R_{\widetilde G}(a,b)
 \le \frac{R_G(a,b)}{1-\varepsilon}.
$$

这说明全部能量的统一近似还能控制割以外的全局网络性质，而且电阻近似的相对系数是上述倒数，而不能直接把 $1\pm\varepsilon$ 原封不动搬到逆矩阵上。

## 423.3 有效电阻的最小流能量解释

令 $B$ 的列向量为各条边方向对应的 $b_e$，$W$ 为以正边权 $w_e$ 为对角的对角矩阵，则 $L=BWB^{\mathsf T}$。给 $a\ne b$，记 $b_{ab}=e_a-e_b$。对沿边方向记录的实流 $j\in\mathbb R^{|E|}$，约束 $Bj=b_{ab}$ 意味着在顶点 $a,b$ 有单位净流入、流出（按照所固定的符号约定），其他点保持平衡。其耗散能量为

$$
 \mathcal E(j)=j^{\mathsf T}W^{-1}j=\sum_e\frac{j_e^2}{w_e}.
$$

**命题。** 所有满足 $Bj=b_{ab}$ 的流中，最小耗散能量等于有效电阻 $R_G(a,b)$。

**证明。** 取 $p=L^+b_{ab}\in U$，则 $Lp=b_{ab}$。令 $j_*=WB^{\mathsf T}p$，有 $Bj_*=Lp=b_{ab}$，故它是可行流，且

$$
 \mathcal E(j_*)=p^{\mathsf T}BWB^{\mathsf T}p
              =p^{\mathsf T}b_{ab}=R_G(a,b).
$$

对任意其他可行流 $j$，写 $j=j_*+k$，则 $Bk=0$。展开，

$$
 \begin{aligned}
 \mathcal E(j)&=\mathcal E(j_*)+2j_*^{\mathsf T}W^{-1}k+
                               k^{\mathsf T}W^{-1}k\\
 &=\mathcal E(j_*)+2p^{\mathsf T}Bk+k^{\mathsf T}W^{-1}k\\
 &=\mathcal E(j_*)+k^{\mathsf T}W^{-1}k\ge \mathcal E(j_*).
 \end{aligned}
$$

因为 $W^{-1}$ 正定，等号只在 $k=0$ 时发生。所以最小流确为 $j_*$，其能量为有效电阻。证毕。

特别地，对于一条实际边 $e=uv$，可以只在它上面送一个单位的流得到可行方案，能量 $1/w_e$。因此 $R_G(u,v)\le1/w_e$。若 $e$ 是桥，则任何从 $u$ 到 $v$ 的单位流必须沿该桥送出一个单位：对删除桥后含 $u$ 的分支所有节点的流平衡求和，内部边贡献抵消，跨分支只有这条桥，故其流量绝对值为一。任何可行流能量至少 $1/w_e$，与直接送流的上界相同，所以桥的端点有效电阻恰为 $1/w_e$。

## 423.4 归一化边向量和紧框架恒等式

在维数 $r=n-1$ 的空间 $U$ 上，定义每条边的归一化向量

$$
 v_e=\sqrt{w_e}\,L^{-1/2}b_e.
$$

利用式 (423.1)，得

$$
 \sum_e v_ev_e^{\mathsf T}
 =L^{-1/2}\left(\sum_e w_eb_eb_e^{\mathsf T}\right)L^{-1/2}
 =I_U.
 \tag{423.6}
$$

所以这些向量形成一个分解恒等算子的紧框架：对每个 $z\in U$，有 $\sum_e(z^{\mathsf T}v_e)^2=\|z\|_2^2$。记每条边的**杠杆分数**

$$
 \ell_e=\|v_e\|_2^2
       =w_e b_e^{\mathsf T}L^+b_e
       =w_eR_G(u,v).
 \tag{423.7}
$$

它表示该边在已将原图整体能量归一为欧氏单位能量的坐标中所具有的平方长度，而不是原始边权的大小。

从式 (423.6)，$v_ev_e^{\mathsf T}\preceq I_U$，且这一秩一矩阵的唯一可能非零特征值为 $\ell_e$，所以 $0<\ell_e\le1$（$e$ 非自环且权重正）。这也与上一节的 $w_eR_G(u,v)\le1$ 一致。对式 (423.6) 取迹，

$$
 \boxed{\sum_{e\in E}\ell_e=n-1.}
 \tag{423.8}
$$

这就是加权 Foster 恒等式的 Laplacian 证明。虽然原图边数可能有 $\Theta(n^2)$，所有边的杠杆分数之和只等于线性维数 $n-1$；大量互相替代的边平均起来具有较小的归一重要性。这为后面的随机重要性采样提供自然分布。

## 423.5 有效电阻分布的无偏采样

令

$$
 p_e=\frac{\ell_e}{r}\qquad(r=n-1),
$$

由式 (423.8)，所有 $p_e$ 正且总和为一。独立抽取 $s$ 条边（允许重复），每次抽到边 $e$，就在稀疏图中增加该边权重 $w_e/(s p_e)$。合并同一边的重复贡献，所得图最多含 $s$ 条不同边。其 Laplacian 可写为

$$
 \widetilde L=\frac1s\sum_{j=1}^s\frac{w_{e_j}}{p_{e_j}}
                                 b_{e_j}b_{e_j}^{\mathsf T}.
 \tag{423.9}
$$

直接取期望，

$$
 \mathbb E\widetilde L=\sum_e w_eb_eb_e^{\mathsf T}=L.
$$

再在 $U$ 上归一化，

$$
 Y=L^{-1/2}\widetilde L L^{-1/2}
    =\frac1s\sum_{j=1}^s X_j,\qquad
 X_j=\frac{v_{e_j}v_{e_j}^{\mathsf T}}{p_{e_j}}.
 \tag{423.10}
$$

每个 $X_j$ 为半正定秩一矩阵，其非零特征值恰为 $\ell_{e_j}/p_{e_j}=r$，且

$$
 0\preceq X_j\preceq rI_U,\qquad
 \mathbb E X_j=\sum_e v_ev_e^{\mathsf T}=I_U.
 \tag{423.11}
$$

这是有效电阻采样的关键：所有可能的单次样本在归一化后一律具有相同的最大特征值 $r$，而不受原始边权跨度或原图边数直接控制。同时二次型估计无偏。

但 $\mathbb E Y=I_U$ 只说明期望准确，并不保证一次抽样所得 $Y$ 的全部特征值靠近一。下一章将用有限维矩阵浓缩不等式，证明取足够多的样本即可高概率达到目标谱近似。

## 423.6 树与完全图的杠杆分数核对

对加权树，每条边都是桥，故 $\ell_e=w_e(1/w_e)=1$。树共有 $n-1$ 条边，符合同一总迹恒等式。此处原图已经很稀疏，且每条边独特支撑一类切割，因此无法普遍大幅删边仍保持全部谱性质。

对所有边权均为一的完全图 $K_n$，其 Laplacian $L=nI-J$，其中 $J=\mathbf1\mathbf1^{\mathsf T}$。在 $U$ 上作用为 $nI_U$，故 $L^+$ 在 $U$ 上为 $(1/n)I_U$。对任意两不同点，端点差向量平方范数为二，所以

$$
 R_{K_n}(u,v)=2/n,\qquad
 \ell_e=2/n.
$$

共有 $n(n-1)/2$ 条边，杠杆和恰为 $n-1$，而采样概率 $p_e=\ell_e/(n-1)=2/[n(n-1)]$，即完全图上的均匀边采样。由此看出，相同的公式在树和完全图上给出迥异的单位边重要性：在树中每条边杠杆为一，在完全图中每条边杠杆只有 $2/n$。

## 习题

<div data-mb-exercise="ch423-ex01">

给三点路径，第一条边电导为二，第二条边电导为三。用单位流最小能量公式求两条实际边的端点有效电阻、两个边杠杆分数和采样概率。

</div>

<div data-mb-exercise="ch423-ex02">

给所有边权为一的 $K_4$，求有效电阻、每条边的杠杆分数与整个杠杆总和。若有效电阻分布下只抽取一次边，归一化样本矩阵的唯一非零特征值是多少？该样本自身是否足以在 $\varepsilon<1$ 时成为谱近似？

</div>

<div data-mb-exercise="ch423-ex03">

证明给定图的谱近似当 $\varepsilon=1/4$ 时，任意割容量在原容量的 $3/4$ 和 $5/4$ 之间，而任意端点有效电阻在原电阻的 $4/5$ 和 $4/3$ 之间。

</div>

<div data-mb-exercise="ch423-ex04">

给一棵每条边权为正的树。证明若稀疏图只使用树的原边，而且满足 $\varepsilon<1$ 的谱近似，则每条原树边都必须保留。进一步证明每条新边权与原权重的比例位于 $[1-\varepsilon,1+\varepsilon]$。

</div>

<div data-mb-exercise="ch423-ex05">

在有效电阻采样中，证明任意固定 $z\in U$ 的归一化样本二次型 $z^{\mathsf T}X_j z$ 的期望等于 $\|z\|_2^2$，且它不超过 $r\|z\|_2^2$。说明为何这两项性质不能单独推出一次抽样就已经是谱近似。

</div>
