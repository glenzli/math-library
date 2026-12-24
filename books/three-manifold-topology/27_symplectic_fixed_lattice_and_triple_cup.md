# 第二十七章　不动的曲线也可能失去配对

两个曲面丛的一次同调都是 $\mathbb Z^3$，它们的上同调环会不会已经相同？要区分它们，不必先找一对奇特的三维流形。先在两张亏格二的纤维上各固定两个方向：一张让这两个方向相交一次，另一张让它们彼此不交。底圆类的杯积把这个差保存到了三维空间。计算的核心，是看清不动子格中的哪些向量，同时又是某个向量绕一圈产生的差。

## 27.1 辛不动子空间的根基

继续使用[第二十六章](26_surface_bundle_integral_cup_pairing.md)的 $L,\omega,A,N,K$。曲面交配对在 $L$ 上是幺模交替形式，即矩阵可逆且逆仍是整数矩阵；保定向单值变换保持这个形式。令 $V=L\otimes\mathbb Q$、$K_{\mathbb Q}=\ker(N:V\to V)$。给定子空间 $E$，其正交补和限制配对的**根基**分别是
$$
E^\perp=\{v\in V:\omega(v,e)=0\ \text{对所有 }e\in E\},
\qquad
\operatorname{rad}(E)=E\cap E^\perp.
$$
不动空间的根基是它自己内部“与谁都配不出交数”的部分。$V$ 上的形式非退化，不表示限制到该子空间后仍然非退化。

**定理 27.1（不动与回位差）。** 设 $A$ 是有理辛空间 $(V,\omega)$ 上的保形式可逆线性变换，$N=A-I$。则
$$
K_{\mathbb Q}^{\perp}=\operatorname{im}N,\qquad
\operatorname{rad}(K_{\mathbb Q})=\ker N\cap\operatorname{im}N.
\tag{27.1}
$$
记 $d=\dim\ker N$、$d_2=\dim\ker N^2$。限制配对的秩为 $2d-d_2$，根基的维数为 $d_2-d$。

**证明。** 若 $k$ 不动，则
$$
\omega((A-I)v,k)=\omega(v,A^{-1}k)-\omega(v,k)=0.
$$
故 $\operatorname{im}N\subseteq K_{\mathbb Q}^\perp$。秩零化度定理给左边维数 $\dim V-d$；右边维数也为 $\dim V-d$，因为非退化形式给同构 $V\to V^*$，限制到 $K_{\mathbb Q}$ 的对偶是满射。两空间从而相等。取与 $K_{\mathbb Q}$ 的交便得到第二式。最后
$$
N:\ker N^2\longrightarrow\ker N\cap\operatorname{im}N
$$
是满射：若 $Ny$ 在右边，则 $N^2y=0$；它的核为 $\ker N$。根基的维数为 $d_2-d$，从 $d$ 中扣除，得限制配对的秩。

只在 $A$ 的广义 $1$ 特征空间上，$N$ 才有非零的核。一个长度为 $\ell$ 的 $1$-Jordan 块对 $d$ 贡献 $1$，对 $d_2$ 贡献 $\min(2,\ell)$。因此每个长度至少为二的块恰贡献一个根基方向；没有这样的块时，不动空间上的配对非退化。这个判据包括没有 $1$ 特征值的情形，此时不动空间本身为零。

## 27.2 有理根基回到整数后，不等于整数像

对任意子群 $P\subseteq L$，记它的**饱和**为
$$
\operatorname{Sat}_L(P)
=\{a\in L:\text{某个正整数 }m\text{ 使 }ma\in P\}
=L\cap(P\otimes\mathbb Q).
$$
第二个等号是清除有理系数的分母。由 (27.1) 和 $K_{\mathbb Q}=K\otimes\mathbb Q$（取核的有理向量也可清除分母），整数根基为
$$
R=\{a\in K:\omega(a,K)=0\}
=K\cap\operatorname{Sat}_L(NL).
\tag{27.2}
$$
这个饱和不能去掉。例如一次上同调作用 $A=\begin{pmatrix}1&k\\0&1\end{pmatrix}$ 在任意 $|k|>1$ 时都有 $R=K=\mathbb Zu$，而 $NL=k\mathbb Zu$，其中 $u$ 是第一个坐标向量。

**推论 27.2（根基上的挠乘积）。** 对 $a\in K$，$\theta\smile\tilde a$ 是挠类，当且仅当 $a\in R$。乘积将
$$
R/(K\cap NL)
$$
同构到 $\{\theta\smile\tilde a:a\in K\}$ 的挠子群。

**证明。** 第二十六章已证明乘积的阶是 $[a]\in L/NL$ 的阶。这个陪集是挠类等价于 $a$ 属于 $NL$ 的饱和，结合 $a\in K$ 正是 $a\in R$。与此同时，$K$ 上的乘积映射是群同态（提升差乘 $\theta$ 为零）；由 (26.5)，它的核等于 $K\cap NL$。限制到 $R$ 后得到所述同构。

## 27.3 两个同调群相同、上同调环不同的曲面丛

令 $F=\Sigma_2$，给每个把手选一对辛基，按辛平面分块。取两种保定向单值变换，其一次上同调矩阵分别为
$$
A_P=I_2\oplus C,\qquad A_Q=U\oplus U,\qquad
C=\begin{pmatrix}2&1\\1&1\end{pmatrix},\quad
U=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
\tag{27.3}
$$
这些作用可以在真实曲面上实现。把两个把手各取为一个带边界环面，沿公共边界粘合；每个把手的两条相交一次的芯曲线可在其内部执行 Dehn 扭转。在合适的辛基与扭转正负选择下，两条曲线的作用分别给 $U$ 和 $V_0=\begin{pmatrix}1&0\\1&1\end{pmatrix}$：被扭转曲线平行的方向保持不变，另一个方向加上一份这个方向，正如[第十五章](15_annular_open_books_and_twist_variation.md)的回位差计算。扭转相反则符号相反；在同调与上同调之间转置只会交换两个基本剪切矩阵的角色。两个把手支持不交，所以每个对角块可独立选择，而 $C=UV_0$ 可由两种剪切复合。

**例题 27.3（普通同调只看到有两个不动方向）。** $C-I=\begin{pmatrix}1&1\\1&0\end{pmatrix}$ 的行列式为 $-1$，故 $A_P-I$ 的余核是第一把手的 $\mathbb Z^2$。$U-I$ 的像是一个本原坐标直线，故 $A_Q-I$ 的余核由两块各给一份 $\mathbb Z$。按第五章同调序列，或按第二十六章的对偶，两种曲面丛的 $H_1$ 都为 $\mathbb Z^3$；闭定向连通三维情形下，其余同调群也一致：$H_0,H_3$ 为 $\mathbb Z$，$H_2$ 与 $H^1$ 同构而为 $\mathbb Z^3$。

两种情况下 $H^1$ 都是由 $\theta$ 加上两个不动向量的提升生成的。对 $A_P$，两个不动向量构成第一把手的整个辛平面，选正的辛基 $u_1,v_1$，便有
$$
\langle\theta\smile\tilde u_1\smile\tilde v_1,[T_{f_P}]\rangle=1.
$$
对 $A_Q$，两个不动向量分别是两个把手的第一个坐标向量，跨把手的配对为零，所以相应三重杯积的值是零。

为什么最后一个零指的是所有一次类的三重杯积？对任何闭连通定向三维流形，三重杯积取值于无挠的 $H^3\cong\mathbb Z$，因此交换两个一次类使其变号且重复参数时必为零。一次群秩三时，这个交替三线性形式由一个基三元组的值决定。一个环有非零的一次类三重乘积，另一个没有，便不能通过换底圆方向、改一次基或倒换流形定向得到同一个上同调环，两个流形也不可能同胚。

这里的比较利用了秩三。若不动空间维数超过二，上式仍然给出含底圆因子的全部三重杯积，却没有决定在三个纤维类的提升之间相乘会怎样。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 写 $U_k=\begin{pmatrix}1&k\\0&1\end{pmatrix}$。在两个辛平面上，取 $A=U_4\oplus U_6$，用 $u_1,u_2$ 表示各自固定的第一个基向量。求 $R/(K\cap NL)$，求 $a=2u_1+3u_2$ 与 $b=u_1+u_2$ 的底圆乘积的阶，并说明为什么只知道两个乘积都是挠类还不够。

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 对 $A=I_2\oplus U_5$，求 $K$ 和其有理根基，算 $\omega|_K$ 的秩及 $H_1(T_f)$。分别计算 $\theta\smile\tilde u_1\smile\tilde v_1$ 在基本类上的值，和 $\theta\smile\tilde u_2$ 的阶；这里 $u_1,v_1$ 是第一块正辛基，$u_2$ 是第二块固定向量。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 若 $A^m=I$，用平均投影 $P=m^{-1}\sum_{j=0}^{m-1}A^j$ 证明 $K_{\mathbb Q}\cap\operatorname{im}N=0$。这时底圆乘法在 $K$ 上是否可能得到非零挠类？另举一个同一情形下 $H^2(T_f)$ 仍含挠的例子。

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 取标准辛基顺序 $(e_1,e_2,e_3,e_4)$，其中 $\omega(e_1,e_3)=\omega(e_2,e_4)=1$，其余不同对由交替性和零确定。令
$$
A=\begin{pmatrix}
1&1&0&1\\0&1&0&1\\0&0&1&0\\0&0&-1&1
\end{pmatrix}.
$$
直接验证 $A$ 保辛，写出 $d,d_2$、根基，证明 $N$ 的一条 Jordan 链长度为四。再求 $\mathbb Z^4/N\mathbb Z^4$，说明根基的秩一并不自动导致非平凡挠元。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 将 (27.3) 的两个矩阵改为 $I_2\oplus\begin{pmatrix}-1&1\\0&-1\end{pmatrix}$ 和 $U_4\oplus U_1$。说明新块也能在把手上实现，证明两种曲面丛有相同的一次整同调（这次含挠），但三重杯积仍能区别它们。解释为何 $H^2$ 中的二阶挠元不能破坏三重杯积的交替性。

</div>
