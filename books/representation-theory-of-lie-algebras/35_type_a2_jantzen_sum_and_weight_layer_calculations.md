# 第三十五章　三条奇异线相交时，怎样把总次数拆回各层

如果正式最高权沿一条线移动，Shapovalov 行列式的每个线性因子都可以单独看它消失几阶。上一章已经把所有消失阶相加解释成过滤维数之和。本章先把这个和写成第三十三章的 Verma 模权重数之和，再问一个更具体的问题：三条奇异线相交，并在某个权空间总共消失五阶，特殊纤维究竟是哪三条方向各停留了多久？仅靠总和辨认不出各层，因此最后要回到原配对矩阵，直接算它的首项。

## 35.1　秩二的逐权过滤和

采用[第三十三章](33_rank_two_shapovalov_determinant_and_reducibility.md)的 $\mathfrak{sl}_3$ 记号。三个正根为 $\alpha_1,\alpha_2,\theta=\alpha_1+\alpha_2$，对应余根为 $h_1,h_2,h_1+h_2$。对基点 $\lambda_0$，写 $A_0=\lambda_0(h_1)$、$B_0=\lambda_0(h_2)$，并令
$$
 m_\delta=\langle\lambda_0+\rho,\delta^\vee\rangle,\qquad
 (m_{\alpha_1},m_{\alpha_2},m_\theta)=(A_0+1,B_0+1,A_0+B_0+2).
$$
这里只对 $m_\delta\in\mathbb Z_{>0}$ 的根计数。取一参数直线
$$
 A=A_0+ut,\qquad B=B_0+vt
$$
其中 $u,v,u+v$ 都非零。这一横截条件使三种线性因子各自要么为单位，要么恰好消失一阶。记 $P(p,q)=\min(p,q)+1$ 当 $p,q\ge0$，任一负时为零。对下降量 $\beta=p\alpha_1+q\alpha_2$ 记 $J^j_\beta$ 为层 $J^j M(\lambda_0)$ 在权 $\lambda_0-\beta$ 上的部分。

**定理 35.1（横截线的过滤维数和）。** 在此条件下
$$
\begin{aligned}
 \sum_{j\ge1}\dim J^j_\beta={}&
 \mathbf 1_{m_{\alpha_1}\in\mathbb Z_{>0}}P(p-m_{\alpha_1},q)
 +\mathbf 1_{m_{\alpha_2}\in\mathbb Z_{>0}}P(p,q-m_{\alpha_2})\\
 &+\mathbf 1_{m_\theta\in\mathbb Z_{>0}}P(p-m_\theta,q-m_\theta).
\end{aligned}
\tag{35.1}
$$
指示数为零时省略对应项，不在非整数上计算 $P$。也可写成形式特征标的等式
$$
 \sum_{j\ge1}\operatorname{ch} J^j M(\lambda_0)
   =\sum_{\substack{\delta>0\\m_\delta\in\mathbb Z_{>0}}}
         \operatorname{ch}M(s_\delta(\lambda_0+\rho)-\rho),
\tag{35.2}
$$
其中 $s_\delta$ 是相应根反射。

**证明。** 在上章的对角格计算中，第一个总和是 $D_{p,q}(A,B)$ 的 $t$-赋值。由行列式 (33.2)，只取每种根的常数项恰为零的因子，它在线性曲线上必为 $t$ 乘非零常数。因此，每种根贡献其唯一的正整数 $m_\delta$ 的指数；这正是右侧三项。若 $m_\delta$ 超过了该权块的根次数范围，因子根本没有出现，相应的 $P$ 也为零。右侧第 $\delta$ 个 Verma 模的最高权由反射公式等于 $\lambda_0-m_\delta\delta$，其在 $\lambda_0-\beta$ 的重数恰由移过这段下降量的 PBW 计数给出。所以 (35.2) 只是 (35.1) 对每个权同时成立的写法，每一权的和有限，不宣称模之间有直和同构。$\square$

## 35.2　五阶如何分成一阶、一阶、三阶

令 $(A_0,B_0)=(0,0)$，三个 $m_\delta$ 分别为 $1,1,2$。Verma 模 $M(0)$ 到一维平凡模的映射将最高向量送到其基向量；后者是简单模，因而映射的核是最大真子模 $J^1$。所以只要下降量非零，当前权的整个空间都在 $J^1$。在 $\beta=2\alpha_1+2\alpha_2$ 处，有三条 PBW 基方向，(35.1) 给总消失阶数 $2+2+1=5$。这仍不足以分辨指数 $1,1,3$ 与 $1,2,2$。

为区分它们，将最高向量写作 $v_\lambda$，以免和斜率 $v$ 混用。取基
$$
 q_0=x^2y^2v_\lambda,\qquad q_1=xzyv_\lambda,\qquad q_2=z^2v_\lambda,
$$
其中 $x,y,z$ 是第三十二章的降根矩阵。记 $G_{ij}=S_\lambda(q_i,q_j)$。将正根用 $E_{13}=[e_1,e_2]$ 和 (32.2) 推到底，可得下列上三角部分：
$$
\begin{array}{c|l}
ij&G_{ij}\\ \hline
00&4(A+2)(A+1)B(B-1)\\
01&-4(A+1)B(B-1)\\
02&4B(B-1)\\
11&B\big(A(A+B-1)+2(B-1)\big)\\
12&-2(A+B-1)B\\
22&2(A+B)(A+B-1).
\end{array}
\tag{35.3}
$$
具体地，在 $(q_0,q_1,q_2)$ 上先施加 $e_1^2$，结果分别为 $2(A+2)(A+1)y^2v_\lambda,\ -2(A+1)y^2v_\lambda,\ 2y^2v_\lambda$；再施加 $e_2^2$，就是第零行。算第一行时，$e_1 q_1=Azyv_\lambda-xy^2v_\lambda$、$e_1q_2=-2zyv_\lambda$；接着 $E_{13}$ 在 $zyv_\lambda,xy^2v_\lambda$ 上分别给 $(A+B-1)yv_\lambda,-2(B-1)yv_\lambda$，最后乘 $e_2$。最后一个对角元直接用根 $\theta$ 的秩一式 (34.3)。其余由对称性得到。

因此 $G(t)=tL+O(t^2)$，其中
$$
 L=\begin{pmatrix}
 -8v&4v&-4v\\
  4v&-2v&2v\\
 -4v&2v&-2(u+v)
 \end{pmatrix}.
\tag{35.4}
$$
第一行是第二行的 $-2$ 倍，最后两个行列指标组成的二阶子式为 $4uv$，故 $\operatorname{rank}L=2$。一个提升的常数系数向量要进入 $J^2$，恰需被 $L$ 杀死，因为 $G$ 的常数项是零，调整提升的正次项不能改变配对的一次系数。由 (35.4) 得 $\ker L=k\,(1,2,0)$（本章 $k=\mathbb C$）。这样 $\dim J^1_\beta=3$、$\dim J^2_\beta=1$，又因总和为五，嵌套性迫使 $J^3_\beta=J^2_\beta$ 且 $J^4_\beta=0$。三个消失指数于是为 $1,1,3$。最后留下的方向由 $q_0+2q_1$ 的特殊化张成，也与 (32.3) 在这个基点的二级混合根奇异向量吻合。

在这一权处，$J^1/J^2$ 的重数为二，$J^2/J^3$ 的重数为零，$J^3/J^4$ 的重数为一。注意权重数给的是**同一个权**在各层的情况，不是把整个模分成这三个维数。升到一般秩的 Jantzen 和公式或过滤组成因子的分类，需要进一步输入；这里的等式和各层只用了秩二已证的行列式及原矩阵。

## 习题

<div data-mb-exercise="ch35-ex01">

在 $(A_0,B_0)=(-1,-1)$ 取横截曲线。对每个权说明 $J^1$ 及更深的层是什么，解释为何三个零读数并不等于三条奇异因子的交点。

</div>

<div data-mb-exercise="ch35-ex02">

在 $(A_0,B_0)=(0,0)$、下降量 $2\alpha_1+\alpha_2$ 处找出所有消失指数和非零的 $J^j_\beta$ 的维数，不必计算 Gram 矩阵。

</div>

<div data-mb-exercise="ch35-ex03">

在 (35.4) 取 $u=v=1$。用 (35.3) 直接算 $G(t)(1,2,-t)^\mathsf T$，说明为什么 $q_0+2q_1$ 的约化值可以进入 $J^3_\beta$，即使它的常系数提升达不到三阶。

</div>

<div data-mb-exercise="ch35-ex04">

取 $(A_0,B_0)=(1/2,-1/2)$、下降量 $4\theta$。先算横截直线的过滤。再计算弯曲路径 $A=1/2+t,\ B=-1/2-t+t^2$，提示：模 $t^2$ 的 $w_2$ 正被所有升根向量杀死。这两条路径的 $J^1_\beta$ 与 $J^2_\beta$ 有何异同？

</div>

<div data-mb-exercise="ch35-ex05">

取 $(A_0,B_0)=(1,0)$，在 $\beta=3\alpha_1+3\alpha_2$ 处求 (35.2) 右边三个特征标各自的重数及总和，并给出它们的最高权相对于 $\lambda_0$ 各下降多少。为什么这个计算不是三个子模在 $J^1$ 内的直和分解？

</div>

[本章习题解答](SOLUTIONS.md#第三十五章)
