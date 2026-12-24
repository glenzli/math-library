# 第四十章　给线丛加一个点，为什么正好乘上一个局部系统

上一章把曲面的秩一局部系统搬到了 Jacobian，并证明了环面加法具有相应的乘法。几何 Langlands 的秩一例子把这件事放到 Picard 的每个次数上：给线丛添一个点，线丛的次数加一，而新旧局部系统之间的差恰是这个点处的原局部系统。我们会逐项核对改动、归一与多点相撞时的相容性。

## 40.1　把不同次数上的线丛放回同一环面

设 $X,p_0,J,E,L$ 如上一章。使用 Abel–Jacobi 定理的通常标识 $J\simeq\operatorname{Pic}^0(X)$，其中 $A_0(p)$ 对应 $\mathcal O_X(p-p_0)$；它由《黎曼曲面》第二十、二十一章的 Abel 定理与 Jacobi 反演给出。定义
$$
 j_d:\operatorname{Pic}^d(X)\longrightarrow J,\qquad
 j_d(M)=M(-dp_0),\qquad \mathcal F_d=j_d^*L,\quad d\in\mathbb Z .
$$
在 $M_d=\mathcal O_X(dp_0)$ 的纤维上采用 $J$ 零点的标架。固定本章的正向修改约定：
$$
 h_d:X\times\operatorname{Pic}^d(X)\longrightarrow
 \operatorname{Pic}^{d+1}(X),\qquad h_d(p,M)=M(p).
$$
次数加一，$M(p)$ 表示 $M\otimes\mathcal O_X(p)$。于是从完整的线丛式得到
$$
 j_{d+1}\bigl(h_d(p,M)\bigr)= A_0(p)+j_d(M)
 \quad\text{于 }J .
\tag{40.1}
$$

**定理 40.1（复秩一的正向 Hecke 本征同构）。** 在上述约定下，
$$
 h_d^*\mathcal F_{d+1}\simeq E\boxtimes\mathcal F_d\qquad(d\in\mathbb Z).
\tag{40.2}
$$
这些同构可与所有次数的基点标架相容地取定，并与连续的修改相干。若一族秩一局部系统满足同样的本征条件，则每个次数上的同构类都等于 $\mathcal F_d$。

**证明。** (40.1) 将 $h_d^*j_{d+1}^*L$ 化为加法的拉回。把上一章的乘法同构沿 $(A_0,j_d)$ 拉回，就得到 $A_0^*L\boxtimes j_d^*L$，这便是右边。两次加点的先后顺序相容，因为拉回到 $J^3$ 上两种复合都来自同一份关联乘法；单位标架来自零点。反过来，假设 $\mathcal G_d$ 满足 (40.2)。先把 $p$ 固定为 $p_0$：$h_d(p_0,-)$ 在 $j_d,j_{d+1}$ 下都是恒等，所以各次数的 $\mathcal G_d$ 转到 $J$ 时具有相同字符，$E_{p_0}$ 只贡献一条常值线。再固定 $M=M_d$，$h_d(-,M_d)$ 在下一次数的 $j_{d+1}$ 下就是 $A_0$。因此该字符拉回等于 $E$ 的字符；上一章 (39.1) 迫使它是 $\overline\chi$。所以各次数局部系统的同构类唯一。若标架已选定，在连通的积空间上两份秩一平行同构只差一个常数，基点取相同值就决定同一个同构。$\square$

若改用负向修改 $M\mapsto M(-p)$，相同计算给 $j_{d-1}(M(-p))=j_d(M)-A_0(p)$，于是右边改为 $E^\vee\boxtimes\mathcal F_d$。这不是改变了特征数据，而是加点方向反过来。

## 40.2　同一点加两次，不会丢掉第二次修改

在有序积 $X^r\times\operatorname{Pic}^d$ 上，连续加 $r$ 个点得到
$$
 (p_1,\ldots,p_r,M)\longmapsto M(p_1+\cdots+p_r).
$$
对应拉回系统是 $E^{\boxtimes r}\boxtimes\mathcal F_d$，由 (39.2) 的结合律逐次得到。事实上可直接降到有效除子的对称幂 $\operatorname{Sym}^r X$，无需先删去碰撞对角线。令
$$
 a_r:\operatorname{Sym}^r X\longrightarrow J,\qquad
 \sum_i p_i\longmapsto\left[\mathcal O_X\!\left(\sum_i p_i-rp_0\right)\right],
 \qquad E^{(r)}=a_r^*L .
$$
无序加法的拉回在 $X^r$ 上就是 $E^{\boxtimes r}$；同构与交换两个因子相容，因为 (39.2) 的乘法对称。各点允许相等，$E^{(r)}$ 仍在整个对称幂上是局部系统，不只是开配置空间上的系统。例如在 $p\mapsto rp$ 的重碰撞对角线上，它拉回为 $E^{\otimes r}$，不是 $E$。

写 $u_r:\operatorname{Sym}^r X\to\operatorname{Pic}^r(X)$，$D\mapsto\mathcal O_X(D)$，便有 $E^{(r)}=u_r^*\mathcal F_r$。若 $r\ge\max(0,2g-1)$，$u_r$ 的每个纤维是 $\mathbb P^{r-g}$：给定线丛 $M$，有效除子是其非零全纯截面的零除子模常数倍；Riemann–Roch 与 $\deg(K_X\otimes M^{-1})<0$ 给 $h^0(M)=r+1-g$。这也解释了为什么可以从有效除子走到真正的线丛；这里的局部系统下降已由 $a_r=j_r u_r$ 明写出来，并未凭纤维维数猜测下降。

## 40.3　一处基点选取不应当冒充新特征

若把 $p_0$ 换成 $p_1$，新的 $j_d$ 是旧的 $j_d$ 后接平移
$$
 c_d=\mathcal O_X(d(p_0-p_1))\quad\text{于 }J.
$$
由 (39.2)，沿此平移拉回的 $L$ 只给 $L$ 张量常值纤维线 $L_{c_d}$。所以换基点不会改变某个次数的局部系统同构类，但会改变逐次数标架；把常值线选定平凡化才得到指定的比较。因为 $c_{d+e}=c_d+c_e$，这些常值线的比较也沿乘法相容。

这正是复数域曲线上的秩一 Hecke 本征局部系统的具体构造，参照 [Frenkel 的 Langlands 讲义](https://math.berkeley.edu/~frenkel/houches.pdf) 第四节。我们在 Picard 复流形上作局部系统计算，没有把它说成高秩本征层的构造，也没有处理模栈自同构、奇点处的分歧数据或一般 $D$-模的陈述。

## 习题

[查看本章题解](SOLUTIONS.md#第四十章)

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 给整数 $m_1,\ldots,m_r$，写出修改 $M\mapsto M(\sum_i m_ip_i)$ 所拉回的本征系统。负系数如何进入答案？

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 在亏格一，记两条周期基路的字符值为 $2,-1$。若点 $p$ 沿第一条基路走两次、第二条一次，而 $M$ 的 Jacobian 坐标沿第一条反向一次、第二条正向两次，求加点后闭路的 monodromy。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 若 $E$ 是非平凡且 $E^{\otimes3}$ 平凡的秩一局部系统，比较 $E^{(3)}$ 沿 $p\mapsto3p$ 和沿 $p\mapsto p+2p_0$ 的两个拉回。$E^{(3)}$ 会因此平凡吗？

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 若 $g=3$ 且 $r=5$，求任一 $M\in\operatorname{Pic}^5(X)$ 的有效除子纤维及 $E^{(5)}$ 在其中的限制。说明只知道纤维维数为何不够证明某个未知局部系统能下降。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 写出更换基点时 $\mathcal F_{d+1}$ 与 $\mathcal F_d$ 的两份常值因子之间的关系，并从该关系解释 (40.2) 的换基点相容性。

</div>
