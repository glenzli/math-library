# 第九十九章　规则图的扩张混合引理：谱误差怎样控制任意两块顶点之间的边数

一个度数为 $d$ 的规则图，每个顶点恰有 $d$ 个邻点。仅凭规则性并不能保证邻点在全图中均匀散开：两个互不相连的完全图甚至也可是规则图。要定量表达任意两块顶点集合之间的边数有多接近均匀模型所预测的值，需要考察邻接矩阵在常数方向之外的作用。本章从指标向量的中心化分解出发证明扩张混合引理，再得到边割、无边区块与规则二部图的对应公式。我们会特别区分最大绝对非平凡特征值与第二大代数特征值：前者适用于双向误差，后者则足以控制边割的下界，即便图有二部结构也并非必然失去作用。

## 99.1 常数方向与中心化空间

设 $G$ 是具有 $n\ge2$ 个顶点的有限简单无向 $d$-规则图，$d\ge1$；$A$ 是它的邻接矩阵。按非增顺序记实特征值
$$
 d=\lambda_1\ge\lambda_2\ge\cdots\ge\lambda_n .
$$
因为 $A\mathbf 1=d\mathbf 1$，且由矩阵行的绝对和或二次型估计，所有特征值绝对值不超过 $d$，所以第一个等号成立，允许特征值 $d$ 有重数。定义
$$
 \lambda_*=\max_{2\le i\le n}|\lambda_i|.
$$
作谱分解时选 $\mathbf 1/\sqrt n$ 作为首个单位特征向量；其正交补上的算子范数恰为 $\lambda_*$，即使首个特征值不简单也成立。

对任意顶点子集 $S$，令
$$
 \mathbf 1_S=\frac{|S|}{n}\mathbf 1+f_S,\qquad
 \langle f_S,\mathbf 1\rangle=0 .
$$
直接计算得
$$
 \|f_S\|_2^2=|S|\left(1-\frac{|S|}{n}\right).
 \tag{99.1}
$$
对于两个可能相交的顶点集 $S,T$，定义有序边计数
$$
 e(S,T)=\sum_{u\in S}\sum_{v\in T}A_{uv}.
$$
当二者不交时，此值等于两集间的普通无向边数；若 $S=T$，它是 $S$ 内部无向边数的两倍。允许重叠而带有计数方向是为了让恒等式 $e(S,T)=\mathbf1_S^\mathsf{T}A\mathbf1_T$ 无需另作修正。

## 99.2 扩张混合引理

**定理。** 以上记号下，任意 $S,T$ 满足
$$
 \boxed{\left|e(S,T)-\frac{d|S||T|}{n}\right|
 \le \lambda_*\sqrt{|S|\left(1-\frac{|S|}{n}\right)
                  |T|\left(1-\frac{|T|}{n}\right)}.}
 \tag{99.2}
$$
特别地，右端也不超过 $\lambda_*\sqrt{|S||T|}$。

**证明。** 将两个指标向量分解为常数方向与其正交补。因为 $A$ 对称，且使常数向量保持在该方向，两个交叉项都为零。因此
$$
 e(S,T)=\frac{|S||T|}{n^2}\mathbf1^\mathsf{T}A\mathbf1
                  +f_S^\mathsf{T}Af_T
        =\frac{d|S||T|}{n}+f_S^\mathsf{T}Af_T .
$$
在中心化空间上 $\|Af_T\|\le\lambda_*\|f_T\|$，所以 Cauchy–Schwarz 不等式给
$$
 |f_S^\mathsf{T}Af_T|\le\|f_S\|\|Af_T\|
 \le\lambda_*\|f_S\|\|f_T\|.
$$
代入式 (99.1) 即得结论。证毕。

式 (99.2) 有一个精确恒等式部分和一个由谱范数给出的不等式部分。主项 $d|S||T|/n$ 并不是对某个随机图取期望之后的陈述，而是对于给定的确定图，首个特征方向直接贡献的项。误差项由其余特征方向共同控制。

例如完全图 $K_n$ 的邻接矩阵是 $J-I$，其中 $J=\mathbf1\mathbf1^\mathsf T$。其中心化空间上的作用为负恒等，故 $\lambda_*=1$。若 $S=T$，记大小 $s$，则 $e(S,S)=s(s-1)$，而主项为 $(n-1)s^2/n$。两者差的绝对值为
$$
 \left|s(s-1)-\frac{(n-1)s^2}{n}\right|=s\left(1-\frac sn\right).
$$
这恰等于式 (99.2) 的右端，因此中心化后的更精细因子不能统一减小。

## 99.3 边割和无边区块的尺度限制

设 $0<|S|=s<n$。因为从 $S$ 发出的有序边总数为 $ds$，得到
$$
 e(S,S^c)=ds-e(S,S)
          =ds\left(1-\frac sn\right)-f_S^\mathsf T Af_S.
$$
对同一个中心化向量的二次型，可以使用有符号的谱边界，而不是绝对值：
$$
 \lambda_n\|f_S\|^2\le f_S^\mathsf T Af_S
                 \le\lambda_2\|f_S\|^2 .
$$
所以
$$
 \boxed{(d-\lambda_2)s\left(1-\frac sn\right)
 \le e(S,S^c)\le
 (d-\lambda_n)s\left(1-\frac sn\right).}
 \tag{99.3}
$$
若 $s\le n/2$，左边进一步不小于 $(d-\lambda_2)s/2$。尤其定义按顶点数归一的边扩张常数
$$
 h(G)=\min_{0<|S|\le n/2}\frac{e(S,S^c)}{|S|},
$$
便得 $h(G)\ge(d-\lambda_2)/2$。这是从谱隙到边割的一侧直接估计；更完整的谱隙与导通率双向关系见随机过程中的 Cheeger 型不等式。这里没有把单侧结论称作完整的双向等价。

若两个非空集合 $S,T$ 之间无边，式 (99.2) 给
$$
 \frac{d^2|S|^2|T|^2}{n^2}
 \le \lambda_*^2 |S||T|\left(1-\frac{|S|}{n}\right)
                         \left(1-\frac{|T|}{n}\right).
$$
写 $\alpha=|S|/n,\beta=|T|/n$，约去正量得
$$
 d^2\alpha\beta\le\lambda_*^2(1-\alpha)(1-\beta).
 \tag{99.4}
$$
例如若两块各占全图至少 $\varepsilon>0$ 的比例，而 $\lambda_*/d<\varepsilon/(1-\varepsilon)$（$0<\varepsilon<1$），则它们之间不可能没有边。因为 $\alpha/(1-\alpha)$、$\beta/(1-\beta)$ 都不小于 $\varepsilon/(1-\varepsilon)$，与式 (99.4) 相矛盾。当其中某一比例为一时，非空另一集合也不可能与它无边，直接由正度数可知，无需除以零。

## 99.4 规则二部图中为什么还要去掉另一条平凡方向

如果 $G$ 是 $d$-规则二部图且二部为 $L,R$，则 $d>0$ 蕴含 $|L|=|R|=m$，因为总边数分别是 $d|L|$ 与 $d|R|$。邻接矩阵写成
$$
 A=\begin{pmatrix}0&B\\B^\mathsf T&0\end{pmatrix},
 \qquad B\mathbf1=d\mathbf1,\quad B^\mathsf T\mathbf1=d\mathbf1 .
$$
这时 $(\mathbf1,-\mathbf1)$ 是特征值 $-d$ 的特征向量，即使图连接性很好，上一节的 $\lambda_*$ 也必等于 $d$。但若问题只关心左部 $S\subseteq L$ 与右部 $T\subseteq R$ 的边数，就可以直接用二部关联块的中心化谱范数来估计。

令 $\sigma$ 为 $B$ 从右部中心化向量空间映到左部中心化向量空间的算子范数（$m=1$ 时定义为零）。该映射确实保持中心化，因为 $\mathbf1^\mathsf T B=d\mathbf1^\mathsf T$。对两个部分分别中心化，有
$$
 \mathbf1_S=\frac{|S|}{m}\mathbf1+f_S,\qquad
 \mathbf1_T=\frac{|T|}{m}\mathbf1+f_T .
$$
类似上面的计算得到
$$
 \boxed{\left|e(S,T)-\frac{d|S||T|}{m}\right|
 \le \sigma
 \sqrt{|S|\left(1-\frac{|S|}{m}\right)
       |T|\left(1-\frac{|T|}{m}\right)}.}
 \tag{99.5}
$$
实则 $\sigma$ 就是去掉常数方向后 $B^\mathsf TB$ 的最大特征值的平方根，也是去掉两条平凡方向后 $A$ 的最大绝对特征值：将 $A^2$ 写成两个对角块 $BB^\mathsf T$ 与 $B^\mathsf TB$ 即可看出。这里去掉的是两条特定向量方向；若图不连通、另有绝对值等于 $d$ 的特征值，剩余范数仍可为 $d$，并不擅自删除所有这样的特征值。

对完全二部图 $K_{m,m}$，$B=J$，中心化空间上的作用为零，故 $\sigma=0$，式 (99.5) 成为准确等式 $e(S,T)=|S||T|$。这说明适当移去由二部结构造成的平凡 $\pm d$ 两个方向，才能恢复符合所问边数的精细误差。

## 习题

<div data-mb-exercise="ch99-ex01">

对 $K_6$ 取一个大小为三的集合 $S$，计算 $e(S,S)$、混合主项、式 (99.2) 的精确中心化误差界，核对等号。

</div>

<div data-mb-exercise="ch99-ex02">

一个有一百个顶点的十规则图满足 $\lambda_*\le2$。取两个各有三十个顶点的集合 $S,T$，不要求不交。用式 (99.2) 给出有序边数的整数区间，并说明二者是否可能无边。

</div>

<div data-mb-exercise="ch99-ex03">

对于任意八规则图，若 $\lambda_2\le5$，证明每个大小至多全图一半的非空顶点集 $S$ 至少有 $3|S|/2$ 条离开 $S$ 的边（实际整数边数取不小于它的整数）。

</div>

<div data-mb-exercise="ch99-ex04">

对完全二部图 $K_{4,4}$，计算全邻接矩阵的 $\lambda_*$，以及二部矩阵的中心化谱范数 $\sigma$。若 $S$ 左部大小二、$T$ 右部大小三，核对边数与二部混合主项。

</div>

<div data-mb-exercise="ch99-ex05">

设 $d>0$ 且 $\lambda_*/d\le1/4$。证明任意两块大小都严格大于 $n/5$ 的非空顶点集合之间至少存在一条有序边。

</div>
