# 第三十七章　位置与动量用不同的 Runge–Kutta 表，怎样仍精确保辛

普通 Runge–Kutta 法要求把一张表同时用于全部坐标。然而辛 Euler、Verlet 等方法本来就不这样更新位置与动量。我们建立分区 Runge–Kutta 的系数恒等式：两份不同的表只要相互补偿对应阶段上的几何误差，也能成为一个辛步。它还提供一条从一般时间推进表构造其配对表的代数路线。

## 37.1 只配平位置和动量之间的交叉项

在 $\mathbb R^{2n}$ 取正则坐标 $(q,p)$、Hamilton 函数 $H(q,p)$、辛形式 $\omega=\sum_k dq_k\wedge dp_k$。一个有 $s$ 个阶段的分区 Runge–Kutta 步使用两张表 $(A,b)$、$(\widehat A,\hat b)$：

$$
\begin{aligned}
Q_i&=q+h\sum_j a_{ij}K_j,& K_i&=H_p(Q_i,P_i),\\
P_i&=p+h\sum_j\hat a_{ij}L_j,&L_i&=-H_q(Q_i,P_i),\\
q_+&=q+h\sum_i b_i K_i,&p_+&=p+h\sum_i\hat b_i L_i .
\end{aligned}
\tag{37.1}
$$

对足够光滑的 $H$ 及充分小的带符号步长 $h$，选取从 $h=0$ 的阶段 $(Q_i,P_i)=(q,p)$ 延伸出的局部光滑分支；阶段方程的线性化在 $h=0$ 为单位算子，因此隐函数定理保证存在与局部唯一性。

为了写得简明，向量值一形式的楔积记为 $\eta\wedge\zeta=\sum_k\eta_k\wedge\zeta_k$。对单步关于初值的变化取微分并展开端点辛形式，有

$$
\begin{aligned}
dq_+\wedge dp_+-dq\wedge dp
={}&h\sum_i b_i\,dK_i\wedge dp
+h\sum_j\hat b_j\,dq\wedge dL_j\\
&+h^2\sum_{i,j} b_i\hat b_j\,dK_i\wedge dL_j .
\end{aligned}
$$

在第一组求和中利用 $dp=dP_i-h\sum_j\hat a_{ij}dL_j$，第二组利用 $dq=dQ_j-h\sum_i a_{ji}dK_i$，得到精确恒等式

$$
\begin{aligned}
dq_+\wedge dp_+-dq\wedge dp
={}&h\sum_i\left(b_i\,dK_i\wedge dP_i+
\hat b_i\,dQ_i\wedge dL_i\right)\\
&-h^2\sum_{i,j}
(b_i\hat a_{ij}+\hat b_j a_{ji}-b_i\hat b_j)
\,dK_i\wedge dL_j .
\end{aligned}
\tag{37.2}
$$

Hamilton 向量场的一阶变化保持辛形式（见[第 9 章](09_symplectic_runge_kutta_and_quadratic_invariants.md)）。具体到阶段，$dK_i\wedge dP_i+dQ_i\wedge dL_i=0$：将 $dK_i=H_{pq}dQ_i+H_{pp}dP_i$、$dL_i=-H_{qq}dQ_i-H_{qp}dP_i$ 代入，对称 Hessian 块各自的楔积和为零，而混合项因 $H_{pq}=H_{qp}^{\mathsf T}$ 相消。所以可以从 (37.2) 直接得到：

**定理 37.1。** 若两张表满足

$$
\boxed{
\hat b_i=b_i,\qquad
b_i\hat a_{ij}+b_j a_{ji}=b_i b_j
\quad(1\le i,j\le s),
}
\tag{37.3}
$$

则 (37.1) 对任意光滑 Hamilton 系统的局部单步映射是辛映射。

**证明。** 第一条条件使 (37.2) 的第一行逐阶段相消，第二条使余下交叉项逐对消失。微分保持非退化二形式意味着其必可逆，从而所得局部映射确为辛映射。$\square$

这里只证明了充分性，不对有冗余阶段的任意两张表声称这些式子必为必要条件。若 $H=T(p)+V(q)$ 可分，$dK_i\wedge dP_i$ 与 $dQ_i\wedge dL_i$ 各自为零，即使两份 $b$ 不完全相同也可由 (37.2) 中交叉系数全零获得辛性；对不可分 $H$ 不能径自略掉第一组条件。

## 37.2 给任意非零权重表造出辛共轭表

设所有 $b_i\ne0$。由 (37.3)，给一张表 $(A,b)$，其配对表在相同权重下唯一：

$$
\boxed{
\hat a_{ij}=b_j-\frac{b_j}{b_i}a_{ji}.
}
\tag{37.4}
$$

若 $D_b=\operatorname{diag}(b_1,\ldots,b_s)$、$\mathbf 1$ 是全一列，则

$$
\widehat A=\mathbf 1 b^{\mathsf T}-D_b^{-1}A^{\mathsf T}D_b .
$$

再用 (37.4) 配对一次值得原来的 $A$。称这一操作为辛共轭，和将一张表作时间反向的伴随表不是一个定义。若 $A=\widehat A$，(37.3) 就还原为普通辛 Runge–Kutta 判据 (9.3)。

例如单阶段 $b=1$、$a=0$，则 $\hat a=1$，对应

$$
P=p-hH_q(q,P),\quad
q_+=q+hH_p(q,P),\quad p_+=P.
$$

即使 Hamilton 函数不可分，只需隐式求动量 $P$ 的一份方程。可分情形下这就是先踢后漂的辛 Euler；选择共轭表先更新位置则给另一种辛 Euler。

若全部 $b_i$ 非零，(37.4) 不意味着 $\widehat A$ 是显式表：$A$ 处在下三角的非零系数，转置后出现在上三角，通常还需相减。分区更新的几何兼容性与阶段求解成本是不同的要求。

## 37.3 两阶段表如何恢复 Verlet

取

$$
A=\begin{pmatrix}0&0\\1/2&1/2\end{pmatrix},
\quad b=(1/2,1/2)^{\mathsf T},
\quad
\widehat A=\begin{pmatrix}1/2&0\\1/2&0\end{pmatrix}.
\tag{37.5}
$$

直接代入 (37.4) 得所给 $\widehat A$。这一对表通常称二阶段 Lobatto IIIA–IIIB 对。由于 $Q_1=q,Q_2=q_+,P_1=P_2=P$，(37.1) 化为

$$
\begin{aligned}
P&=p-\tfrac h2H_q(q,P),\\
q_+&=q+\tfrac h2[H_p(q,P)+H_p(q_+,P)],\\
p_+&=P-\tfrac h2H_q(q_+,P).
\end{aligned}
\tag{37.6}
$$

对于 $H=T(p)+V(q)$，这三步依次是半踢 $P=p-\tfrac h2\nabla V(q)$、整漂 $q_+=q+h\nabla T(P)$、半踢 $p_+=P-\tfrac h2\nabla V(q_+)$，因此恢复[第 2 章的速度 Verlet](02_verlet_harmonic_oscillator.md)。对一般不可分 $H$，(37.6) 则是隐式的。

倒向取步长 $-h$ 时，把 $(q_+,p_+)$ 当作起点，第一个方程给出同一个 $P$；第二个方程给出旧的 $q$，第三个给出旧的 $p$。在局部唯一分支中可逆性精确成立。这个验证只关于端点和阶段方程，不假设精确流具有可分结构。

## 37.4 从表中分别检查几何性和精度

辛性条件不能自动给出预期的精度。令 $c=A\mathbf1,\hat c=\widehat A\mathbf1$。为获得一致性，至少通常要求 $\sum b_i=\sum\hat b_i=1$；本文继续取 $\hat b=b$ 且 $\sum_i b_i=1$。

展开阶段：

$$
Q_i=q+h c_i H_p(q,p)+O(h^2),\qquad
P_i=p-h\hat c_i H_q(q,p)+O(h^2).
$$

回代端点并将两组 Hamilton 向量场的二阶 Taylor 项分别比较，可知若

$$
b^{\mathsf T}c=b^{\mathsf T}\hat c=\tfrac12,
\tag{37.7}
$$

则所有 $h^2$ 系数与精确流相同，局部误差 $O(h^3)$，即至少二阶方法（足够光滑且阶段有界于共同小邻域）。

通过对 (37.3) 的两阶段指标全部求和可得 $b^{\mathsf T}\hat c+b^{\mathsf T}c=(\sum_i b_i)^2=1$，所以配对表的二阶条件只需额外检查其中一个。对 (37.5)，$c=(0,1)^{\mathsf T}$、$\hat c=(1/2,1/2)^{\mathsf T}$，两式均成立，从而重新证明该分区步对不可分 Hamilton 也具有二阶精度。

下一章会应用这种配对关系：若 $q$ 原本满足非 Hamilton 的普通常微分方程，则将它与对偶的协向量一起推进，可以获得与离散原步的 Jacobian 完全一致的逆向导数。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 取单阶段 $b=\hat b=1$，令 $a=\theta$。求辛共轭 $\hat a$；若还要求两张表完全相同，应取何值？解释另外两个选择 $\theta=0,1$ 与辛 Euler 的关系。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 假设 $H=T(p)+V(q)$，证明 $dK_i\wedge dP_i=dQ_i\wedge dL_i=0$ 分别成立。此时给出不用 $\hat b=b$ 的辛性充分条件，并说明为什么对一般不可分 Hamilton 不再有同样的逐项相消。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 对显式两阶段 Heun 表 $A=\begin{pmatrix}0&0\\1&0\end{pmatrix}$、$b=(1/2,1/2)^{\mathsf T}$，计算它的辛共轭表、两份行和值；证明配对表确为二阶辛步。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 对 $H(q,p)=q^2p$，计算 $s=1,a=0,\hat a=1,b=\hat b=1$ 的局部步，在 $1+2hq\ne0$ 时直接核对 Jacobian 行列式为一。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 对 (37.5) 的分区表，证明一般不可分 $H$ 下的反步关系；再从 (37.7) 直接核对二阶条件。不依赖可分假设。

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)
