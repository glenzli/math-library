# 第三十八章　固定 Hermitian 矩阵的谱，基底改变能产生哪些对角元

谱定理给出一组本征基，在该基底下 Hermitian 矩阵的对角元就是本征值。但换一组正交基后，看到的对角元一般不再是本征值。谱给对角元分配施加哪些限制？所有满足这些限制的实向量是否都能实现？本章从有限维内积几何证明完整的 Schur–Horn 定理，不把其充分性隐藏在一个未经说明的凸性命题里。

## 38.1　主序是部分和约束而非逐项约束

对 $x\in\mathbb R^n$，记 $x^\downarrow$ 为降序重排，$S_k(x)=\sum_{i=1}^k x_i^\downarrow$，约定 $S_0(x)=0$。称 $x$ 被 $y$ 主序控制，记作 $x\prec y$，如果

$$
 S_k(x)\le S_k(y)\quad(1\le k<n),\qquad
 S_n(x)=S_n(y).
 \tag{38.1}
$$

总和相等是定义的一部分。两个向量可以有负坐标，且不必归一化为概率向量。任意排列不改变主序比较；若保留降序排列，主序是一种偏序：自反性和传递性来自部分和不等式，双向主序意味着每个部分和相等，逐差便得两个降序向量相同。

**例 38.1。** $(4,1,1)\prec(5,2,-1)$，因为 $4\le5$、$5\le7$，总和同为六；尽管最小坐标从 $-1$ 增至 $1$，主序仍成立。反之 $(5,3,-2)$ 与 $(5,2,-1)$ 总和相等，但第二个部分和为八，超过七，故不满足所需主序。

给定总和 $s$，均匀向量 $(s/n,\ldots,s/n)$ 被一切该总和向量主序控制。事实上降序向量前 $k$ 项的平均不小于后 $n-k$ 项的平均，因此也不小于全体平均。这个事实说明主序表达的是谱质量的集中程度，而不是向量每一项的大小。

## 38.2　正交投影如何给出最强的部分和界

设 $A=A^*$ 是 $\mathbb C^n$ 上的 Hermitian 矩阵，谱为 $\lambda_1\ge\cdots\ge\lambda_n$，相应本征正交基为 $u_i$。对秩 $k$ 的正交投影 $P$，定义

$$
 w_i=\|Pu_i\|^2,\quad 0\le w_i\le1,\quad
 \sum_iw_i=\operatorname{tr}P=k.
$$

由谱展开 $\operatorname{tr}(PA)=\sum_i\lambda_iw_i$。

**定理 38.2（Ky Fan 部分和变分式）。** 对 $1\le k\le n$，

$$
 \max_{P=P^*=P^2,\ \operatorname{tr}P=k}\operatorname{tr}(PA)
     =\sum_{i=1}^k\lambda_i.
 \tag{38.2}
$$

若 $k<n$ 且 $\lambda_k>\lambda_{k+1}$，达到最大值的投影唯一，即投向前 $k$ 个本征向量张成空间的正交投影。

**证明。** $k=n$ 时 $P=I$。设 $k<n$，利用 $\sum_{i\le k}(1-w_i)=\sum_{i>k}w_i$，有

$$
 \begin{aligned}
 \sum_{i\le k}\lambda_i-\operatorname{tr}(PA)
 &=\sum_{i\le k}(\lambda_i-\lambda_k)(1-w_i)\\
 &\quad+\sum_{i>k}(\lambda_k-\lambda_i)w_i
 \ge0.
 \end{aligned}
 \tag{38.3}
$$

取前 $k$ 个本征向量的张成空间即达到该界。若有严格谱隙，等号使每个 $i>k$ 的 $w_i=0$。再用总和 $k$ 及 $w_i\le1$，得所有 $i\le k$ 的 $w_i=1$，即 $Pu_i=u_i$，其余 $Pu_i=0$，所以 $P$ 唯一。无严格谱隙时，在边界本征空间内部可能有选择自由。证毕。

设 $v_1,\ldots,v_n$ 是另一组正交基，记 $d_i=\langle v_i,Av_i\rangle\in\mathbb R$。任取 $k$ 个对角元，其和就是 $A$ 与对应 $k$ 维坐标空间正交投影的迹配对；由 (38.2) 不超过前 $k$ 个本征值之和。选其中最大的 $k$ 项，并用迹不随基底变化，得到 $d\prec\lambda$。

同一个结论还可通过矩阵 $W_{ij}=|\langle v_i,u_j\rangle|^2$ 读出：

$$
 d_i=\sum_j W_{ij}\lambda_j,\qquad
 W_{ij}\ge0,\quad \sum_jW_{ij}=1,\quad\sum_iW_{ij}=1.
 \tag{38.4}
$$

这里的 $W$ 是由某个酉矩阵的模平方构造的双随机矩阵。并没有断言任何双随机矩阵都能由这种方式构造。要判断给定 $d$ 是否能实现，仍需要充分性的证明。

## 38.3　Schur–Horn 定理的构造性充分性

**定理 38.3（Schur–Horn）。** 对降序实谱 $\lambda=(\lambda_1,\ldots,\lambda_n)$ 与任意实向量 $d\in\mathbb R^n$，存在实正交矩阵 $Q$ 使

$$
 \operatorname{diag}\bigl(Q^{\mathsf T}\operatorname{diag}(\lambda)Q\bigr)
 =d
 \tag{38.5}
$$

当且仅当 $d\prec\lambda$。因此复酉矩阵允许的对角向量也恰好是这个集合。

**证明。** 必要性已由定理38.2给出。充分性先降序排列 $d$，构造完后再按原顺序排列正交基。对 $n$ 归纳；$n=1$ 仅有总和相等这一条件。设 $n\ge2$。由主序及总和，$\lambda_n\le d_1\le\lambda_1$，其中左不等式因为 $d_1$ 不小于共同平均。

若 $d_1=\lambda_n$，则 $\sum_i d_i\le n\lambda_n\le\sum_i\lambda_i$，两端又相等，故两向量所有分量都为 $\lambda_n$，取恒等变换即可。否则取 $1\le k<n$ 满足 $\lambda_k\ge d_1\ge\lambda_{k+1}$ 且 $\lambda_k>\lambda_{k+1}$：可以取最后一个满足 $\lambda_k\ge d_1$ 的指标，因为 $d_1>\lambda_n$。

令 $D=\operatorname{diag}(\lambda)$，且

$$
 \alpha=\frac{d_1-\lambda_{k+1}}{\lambda_k-\lambda_{k+1}}\in[0,1],
 \qquad
 \begin{aligned}
 v&=\sqrt\alpha\,e_k+\sqrt{1-\alpha}\,e_{k+1},\\
 w&=-\sqrt{1-\alpha}\,e_k+\sqrt\alpha\,e_{k+1}.
 \end{aligned}
 \tag{38.6}
$$

这两个单位向量正交，$v^{\mathsf T}Dv=d_1$。令 $P$ 为 $v^\perp$ 的正交投影，在 $v^\perp$ 上考虑压缩 $PDP|_{v^\perp}$。其本征基由 $w$ 和不在该二维坐标平面内的 $e_i$ 组成：$Dw$ 在该平面内，投影后只剩 $w$ 分量。因此压缩的降序谱是

$$
 \mu=(\lambda_1,\ldots,\lambda_{k-1},\
           \lambda_k+\lambda_{k+1}-d_1,\
           \lambda_{k+2},\ldots,\lambda_n),
 \tag{38.7}
$$

中间新值介于 $\lambda_{k+1}$ 与 $\lambda_k$ 之间，故此序列已经降序。

现在验证 $(d_2,\ldots,d_n)\prec\mu$。对 $r<k$，因为 $d$ 降序且 $\lambda_i\ge d_1$（$i\le r$），

$$
 \sum_{j=2}^{r+1}d_j\le r d_1\le\sum_{i=1}^r\lambda_i
      = S_r(\mu).
$$

对 $k\le r\le n-1$，由 (38.7)，

$$
 \sum_{j=2}^{r+1}d_j
     = S_{r+1}(d)-d_1
     \le S_{r+1}(\lambda)-d_1=S_r(\mu),
$$

且 $r=n-1$ 时等号成立。归纳假设便给压缩空间一组实正交基 $v_2,\ldots,v_n$，使压缩的这些对角元为 $d_2,\ldots,d_n$。因为 $v_j\in v^\perp$，其对原矩阵 $D$ 的二次型也等于对压缩的二次型。把 $v$ 放在首列，其余列放 $v_j$，便得到所需实正交矩阵。证毕。

此证明的关键是先选择一个具有指定二次型值的方向，再对其正交补做压缩；压缩的谱并非简单删除 $d_1$（它可能不是原来的本征值）。对于重复本征值，选择严格跨越 $d_1$ 的相邻谱值或者直接处理常谱边界，避免了零分母。

## 38.4　算一个三维例子并观察等号条件

对 $D=\operatorname{diag}(5,2,-1)$，目标 $(4,1,1)$ 已满足主序。取

$$
 v=\sqrt{2/3}e_1+\sqrt{1/3}e_2,\qquad
 w=-\sqrt{1/3}e_1+\sqrt{2/3}e_2.
$$

压缩到 $v^\perp$ 在基 $w,e_3$ 下的对角谱为 $(3,-1)$。令 $v_2=(w+e_3)/\sqrt2,\ v_3=(-w+e_3)/\sqrt2$。两方向在压缩下的二次型都为 $(3-1)/2=1$，于是列基 $v,v_2,v_3$ 直接实现 $(4,1,1)$。原矩阵在此基底下无需对角化；它只需拥有指定的对角部分。

反过来，若某一组 $k$ 个对角元之和已达到 $S_k(\lambda)$ 且 $\lambda_k>\lambda_{k+1}$，定理38.2表明这些坐标方向共同张成的空间必须就是前 $k$ 维本征空间。不过其中各个方向仍然可以是该空间内的其他正交基，不必分别为本征向量。区别在于子空间唯一与基底唯一不是同一件事。

**小结。** 对角向量的全部可行域只由有限个部分和及总迹确定。充分性的核心是一轮二维正交混合与剩余压缩问题之间的归纳闭合。下一章将由此读出整个酉共轭轨道的凸包，而不仅是其对角投影。

## 习题

<div data-mb-exercise="ch38-ex01">

判断向量 $(3,2,0,-1)$、$(4,1,0,-1)$、$(2,2,2,-2)$ 分别是否被 $(4,2,-1,-1)$ 主序控制。注意总和和每个真部分和。

</div>

<div data-mb-exercise="ch38-ex02">

对 $\operatorname{diag}(7,1)$，求一个实正交矩阵使新对角元为 $(5,3)$，并计算新矩阵非对角元的绝对值。

</div>

<div data-mb-exercise="ch38-ex03">

令 $D=\operatorname{diag}(5,3,3,0)$，目标降序向量为 $(3,3,3,2)$。证明其满足主序，并按照证明中的 (38.6)–(38.7) 选首向量，求正交补压缩的本征值。

</div>

<div data-mb-exercise="ch38-ex04">

设 $A$ 的谱为 $(6,2,2,-1)$。找出至少两个不同的秩二正交投影，它们都使 $\operatorname{tr}(PA)=8$；说明这不违反定理38.2的唯一性条件。

</div>

<div data-mb-exercise="ch38-ex05">

若 $A=uu^*$，其中 $u$ 为单位向量，证明所有可实现的对角向量恰是概率单纯形 $\{d_i\ge0,\sum_i d_i=1\}$。另给出一个不使用定理38.3的直接实现方式。

</div>
