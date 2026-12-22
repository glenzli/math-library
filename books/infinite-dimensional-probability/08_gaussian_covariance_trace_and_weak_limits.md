# 第八章　高斯律的弱极限为什么还要查总方差

中心高斯律由协方差决定，看起来只要逐个检查协方差矩阵元就够了。但在无限维，方差能够从一个看得见的方向搬到越来越靠后的坐标：所有固定矩阵元最终都不再记录它，总方差却没有消失。本章证明，加入总方差的收敛正好补齐这个缺口，而且等价于协方差在迹范数里收敛。

## 8.1 把总方差拆成看得见的头与看不见的尾

设 $H$ 是实可分 Hilbert 空间，固定上一章的正交归一基及 $P_m,Q_m$。对中心高斯向量 $X\sim\mathcal N_H(0,C)$，由第二、三章的迹公式，
$$
\mathbb E\|X\|^2=\operatorname{tr} C,\qquad
\mathbb E\|Q_mX\|^2
=\operatorname{tr} C-\sum_{j=1}^{m}\langle Ce_j,e_j\rangle.
\tag{8.1}
$$
有限维时求和只到实际维数。第二式是 Parseval 等式之后交换非负项，不需要选协方差本身的特征基。正是这个恒等式，使总迹能帮助控制上一章所需的概率尾部。

另一个关键是高斯范数的四阶矩。写协方差的正特征值为 $(\lambda_j)$，按第三章的级数表示，$\|X\|^2$ 与 $\sum_j\lambda_j G_j^2$ 同分布，$(G_j)$ 为独立标准高斯。因此
$$
\mathbb E\|X\|^4=(\operatorname{tr} C)^2+2\sum_j\lambda_j^2
\le3(\operatorname{tr} C)^2.
\tag{8.2}
$$
先对有限和展开，利用 $\mathbb EG_j^2=1,\mathbb EG_j^4=3$，再对平方的非负和用单调收敛，得到等式。它不只是说四阶矩有限，还给出一个在协方差总迹有界时统一有效的矩界。

## 8.2 弱收敛等价于矩阵元和总迹的两个条件

**定理 8.1（中心高斯弱收敛的两个检查）。** 对 $X_n\sim\mathcal N_H(0,C_n)$ 和给定的 $X\sim\mathcal N_H(0,C)$，有 $X_n\Rightarrow X$，当且仅当
$$
\langle C_ne_j,e_k\rangle\longrightarrow\langle Ce_j,e_k\rangle
\quad\text{对所有固定 }j,k,\qquad
\operatorname{tr} C_n\longrightarrow\operatorname{tr} C .
\tag{8.3}
$$

**证明。** 先设式（8.3）成立。对固定 $m$，在 $\operatorname{im}P_m$ 上的协方差矩阵逐项收敛，因而有限维中心高斯律收敛。可以直接用同一个有限维标准高斯向量乘各矩阵的非负平方根来核对：矩阵收敛使平方根有界；平方根任一子列的收敛子列具有同一个非负极限，其平方是极限矩阵，唯一性迫使平方根整体收敛。这样得到有限投影的分布极限。

按式（8.1），对每个固定 $m$，$\mathbb E\|Q_mX_n\|^2\to\mathbb E\|Q_mX\|^2$。先令 $m$ 大到使右端小，再控制足够大的 $n$；随后进一步增大 $m$，照顾剩下有限多个 $n$。这一步可以继续使用已得上界，因为对每个 $n$ 投影尾随 $m$ 不增。于是
$$
\lim_{m\to\infty}\sup_n \mathbb E\|Q_mX_n\|^2=0 .
$$
由 Markov 不等式得到式（7.2），第七章定理 7.4 给 $X_n\Rightarrow X$。

反过来，弱收敛保证这些范数一致有概率上界：对闭集 $\{\|x\|\ge R\}$ 用概率的上极限界，然后把有限初项也囊括进去。令 $t_n=\operatorname{tr} C_n$。若 $t_n>0$，第三章命题 3.3 所用的二阶矩方法与式（8.2）一起给
$$
\mathbb P(\|X_n\|^2>t_n/2)\ge1/12:
$$
在这个事件外，$\|X_n\|^2$ 至多是期望的一半；在事件上对 $\mathbb E[\|X_n\|^2\mathbf1_{\{\|X_n\|^2>t_n/2\}}]$ 用 Cauchy–Schwarz 即可。若 $(t_n)$ 无界，这个下界与刚才的统一概率控制相矛盾。故 $t_n\le M$，再由式（8.2），
$$
\sup_n\mathbb E[\|X_n\|^2\mathbf1_{\{\|X_n\|>R\}}]
\le 3M^2/R^2 \longrightarrow 0.
$$
于是对 $\|x\|^2$ 或 $\langle x,e_j\rangle\langle x,e_k\rangle$，先乘一个在大球上为一、再连续降到零的有界连续截断函数。截断后可用弱收敛，截去的期望误差由上式控制，$X$ 的误差同样趋零。令截断半径趋于无穷，便得到式（8.3）。证毕。

例如 $X_n=G e_n$（$G$ 标准正态）时，矩阵元逐项趋于零，但迹恒为 $1$。有限投影看见的零协方差不是真正的弱极限协方差。反过来，仅保持迹也不够：两个不同方向上的秩一方差可以交替出现。

## 8.3 算子版本：用迹范数衡量搬来搬去的方差

对紧线性算子 $T$，其迹范数 $\|T\|_1$ 为奇异值之和（可为无穷）。这里用到以下等价表达：
$$
\|T\|_1=\sup\left\{\left|\sum_{j=1}^k\langle T a_j,b_j\rangle\right|:
          (a_j)_{j\le k},(b_j)_{j\le k}\text{ 各自正交归一},\ k<\infty\right\}.
\tag{8.4}
$$
用紧算子的奇异值分解证明：在每个左右奇异方向上，两个有限正交组的系数乘积之和的绝对值至多 $1$（Cauchy–Schwarz 和 Bessel），所以任何这样的和都不超过奇异值总和。反过来，选前 $k$ 对奇异向量就取到前 $k$ 个奇异值之和。式（8.4）还直接给出三角不等式、秩一算子 $\|a\otimes b\|_1=\|a\|\|b\|$，以及正迹类算子的迹范数等于其迹，符号 $a\otimes b$ 表示 $x\mapsto\langle x,b\rangle a$。

**命题 8.2（协方差的迹范数判据）。** 定理 8.1 的式（8.3）还等价于 $\|C_n-C\|_1\to0$。

**证明。** 若迹范数收敛，式（8.4）取一对基向量即得各矩阵元收敛；取同一组前 $k$ 个基向量在两边，再令 $k\to\infty$，得 $|\operatorname{tr} C_n-\operatorname{tr} C|\le\|C_n-C\|_1$。

反过来，对任一正迹类协方差 $D$，记 $P=P_m,Q=Q_m$，分解 $D-PDP=QDQ+PDQ+QDP$。第一块的迹范数为 $\operatorname{tr}(QDQ)$。取 $D$ 自身的特征分解 $D=\sum_i\lambda_i v_i\otimes v_i$，则
$$
\|PDQ\|_1
\le\sum_i\lambda_i\|Pv_i\|\|Qv_i\|
\le\sqrt{\operatorname{tr}(PDP)\operatorname{tr}(QDQ)}.
$$
同界也适用于 $QDP$。第一个不等式可先对部分和应用秩一范数；再按式（8.4）的每个有限测试和取极限，所以不必先假定未知的迹范数极限。第二个不等式是加权 Cauchy–Schwarz。由此
$$
\|D-PDP\|_1\le \operatorname{tr}(QDQ)
 +2\sqrt{\operatorname{tr}(PDP)\operatorname{tr}(QDQ)} .
\tag{8.5}
$$
若式（8.3）成立，定理 8.1 的证明已给 $C_n$ 的迹尾一致趋零；$C$ 自身也有迹尾消失，而所有总迹有界。由式（8.5），取足够大的固定 $m$，可把 $C_n-P_m C_nP_m$ 和 $C-P_m C P_m$ 的迹范数同时任意压小。在有限维投影上，矩阵元收敛蕴含迹范数收敛，例如直接把矩阵差展开成有限个秩一算子。最后用三角不等式收尾。证毕。

式（8.5）也说明不能只删除尾部的对角方差：投影两侧还可能有跨块协方差。只在基底已经对角化时，迹尾才是截断误差的全部。一般迹类算子与高斯测度的背景可参看 [Da Prato 的无限维分析教材](https://link.springer.com/book/10.1007/3-540-29021-4)。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在 $\ell^2$ 上令 $X_n=G(\sqrt3\,e_1/2+e_{n+1}/2)$，其中 $G$ 标准正态。求各有限投影的极限律，并用迹判断它们能否拼成 $X_n$ 的弱极限。求 $C_n-C$ 的迹范数，其中 $C$ 是这些有限投影对应的自然候选协方差。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 设 $C e_j=2^{-j}e_j$，$C_n=P_nCP_n$。求 $\|C_n-C\|_1$，再用同一列标准正态构造 $X$ 与 $X_n$，核对其均方距离。哪一步用了对角基的选择？

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 令 $X_{2n}=G e_1,\ X_{2n+1}=Ge_2$，$G$ 为标准正态。证明律族一致紧且总迹恒定，但没有整个序列的弱极限。这里失败的是式（8.3）的哪个条件？

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 设 $u,v$ 是正交单位向量，$w=(u+v)/\sqrt2$，$D=w\otimes w$，$P$ 为投影到 $u$ 轴，$Q=I-P$。算 $\|PDQ\|_1$ 与 $\|D-PDP\|_1$，并与式（8.5）比较。只报告尾迹会遗漏什么？

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 非高斯随机向量 $Y_n$ 在 $ne_n$ 与 $-ne_n$ 各取概率 $1/(2n)$，其余概率取零。求其弱极限和总方差的变化。它为何没有反驳定理 8.1？

</div>
