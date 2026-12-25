# 第一百二十二章　全纯子丛、商丛与曲率比较

给一个带度量的全纯向量丛取子丛或商丛时，即便原丛具有零曲率，新的丛也可以具有非零曲率。最简单的例子是射影空间中每一点所代表的直线：它嵌在同一个固定向量空间里，却随底点转动。描述这个转动的量是第二基本形式。下面从 Chern 联络的分块公式推导子丛与商丛的曲率，并把公式应用到射影空间及 Grassmann 流形。

## 122.1　度量分裂与第二基本形式

设 $E\to X$ 是 Hermitian 全纯向量丛，$S\subset E$ 是秩局部常数的全纯子丛，$Q=E/S$ 取商度量（一个商向量的范数是所有原像范数的最小值）。正交补 $S^\perp$ 到 $Q$ 的投影为光滑酉同构，故有光滑正交分裂 $E=S\oplus Q$。这里不假定分裂全纯。

令 $D_E$ 为 Chern 联络，$P_S,P_Q$ 为两正交投影。沿分裂定义 $D_S=P_SD_E|_S$、$D_Q=P_QD_E|_Q$。两者都是度量联络，而且其 $(0,1)$ 部分分别是子丛与商丛的全纯结构，故由 Chern 联络的唯一性，它们正是诱导度量的 Chern 联络。定义
$$
                 A=P_QD_E|_S.
$$
因为 $S$ 全纯，$A^{0,1}=0$，所以 $A\in\mathcal A^{1,0}(\operatorname{Hom}(S,Q))$。局部写 $A=\sum_i A_i\,dz_i$，记 $A^*=\sum_i A_i^*\,d\bar z_i$。对任意光滑截面 $s\in S,q\in S^\perp$，由 $d\langle s,q\rangle=0$ 及度量相容性，反向分块为 $-A^*$；此处 $A^*$ 是系数取 Hermitian 伴随并共轭微分形式。于是
$$
                     D_E=\begin{pmatrix}
                         D_S&-A^*\\ A&D_Q
                       \end{pmatrix}.
\tag{122.1}
$$

## 122.2　子丛和商丛的曲率公式

沿用前面各章的 Chern 曲率系数记号，即在线丛局部度量 $h=e^{-\phi}$ 时 $F=\partial\bar\partial\phi$，$R_{i\bar j}=\phi_{i\bar j}$。在 (122.1) 中取平方 $D_E^2$，对角块为 $F_S-A^*\wedge A$ 与 $F_Q-A\wedge A^*$。这里乘积按矩阵复合及形式楔积计算。比较 $dz_i\wedge d\bar z_j$ 的系数，得到
$$
\begin{aligned}
 R^S_{i\bar j}&=P_SR^E_{i\bar j}|_S-A_j^*A_i,\\
 R^Q_{i\bar j}&=P_QR^E_{i\bar j}|_Q+A_iA_j^* .
\end{aligned}
\tag{122.2}
$$
第一个负号来自 $d\bar z_j\wedge dz_i=-dz_i\wedge d\bar z_j$，并非两条曲率公式任意指定不同符号。

以底空间的复切向量 $v=\sum_i v_i\partial_{z_i}$ 代入，记 $A(v)=\sum_i v_i A_i$、$R(v,\bar v)=\sum_{i,j}v_i\bar v_jR_{i\bar j}$。则
$$
\begin{aligned}
 \langle R^S(v,\bar v)s,s\rangle
    &=\langle R^E(v,\bar v)s,s\rangle-\|A(v)s\|^2,\\
 \langle R^Q(v,\bar v)q,q\rangle
    &=\langle R^E(v,\bar v)q,q\rangle+\|A(v)^*q\|^2,
\end{aligned}
\tag{122.3}
$$
其中第二行右侧的 $q$ 通过光滑酉同构视为 $S^\perp$ 中的向量。因此 Griffiths 半负性传给子丛，Griffiths 半正性传给商丛；若原丛严格负或严格正，相应严格性亦被继承。反方向不能仅由 (122.3) 推出。特别地，平坦丛的子丛可以半负，商丛可以半正。

## 122.3　射影直线的直接计算

考虑 $\mathbb P^1$ 仿射坐标 $z$，其上一条直线由向量 $e(z)=(1,z)$ 张成。赋予平凡丛 $\mathbb C^2$ 标准度量。记 $h=1+|z|^2$，则 $e$ 是 tautological 线丛 $S=\mathcal O(-1)$ 的全纯局部框架，$\|e\|^2=h$。因此
$$
 F_S=-\partial\bar\partial\log h
       =-\frac{dz\wedge d\bar z}{(1+|z|^2)^2}.
\tag{122.4}
$$
从第二基本形式可独立重算。用单位向量 $s=e/\sqrt h$、$q=(-\bar z,1)/\sqrt h$ 作正交框架。$P_Qds$ 中对标量因子求导的项投影为零；剩余 $P_Q(0,dz)/\sqrt h=q\,dz/h$，故 $A_zs=q/h$。由于平凡丛曲率为零，(122.2) 给 $R^S_{z\bar z}=-h^{-2}$，并给 $R^Q_{z\bar z}=h^{-2}$。二者的迹曲率相加为零，符合行列式 $\det E\simeq S\otimes Q$ 平坦这一事实。实际上 $Q\simeq S^*=\mathcal O(1)$（固定 $\mathbb C^2$ 的体积元），所以其正曲率正是 Fubini–Study 曲率。

## 122.4　Grassmann 流形的正性与零方向

设 $1\le k<N$，Grassmann 流形 $\operatorname{Gr}(k,\mathbb C^N)$ 的每一点是一个 $k$ 维子空间 $V$。tautological 丛 $S$ 的纤维是 $V$，商丛 $Q$ 的纤维是 $\mathbb C^N/V$。在固定分解 $\mathbb C^N=V_0\oplus V_0^\perp$ 上，邻近 $V_0$ 的子空间写为线性映射 $Z:V_0\to V_0^\perp$ 的图像；$Z$ 的矩阵元构成全纯坐标。局部截面 $s(Z)=(u,Zu)$ 在中心点的导数投影到商丛为 $dZ\,u$。故在 $Z=0$ 点、沿切向量 $W$，
$$
                         A(W)=W:V_0\to V_0^\perp.
$$
由于环境是平凡平坦向量丛，在这一点 $R^S(W,\bar W)=-W^*W$，$R^Q(W,\bar W)=WW^*$。酉群在 Grassmann 流形上传递作用且保持诱导度量，因此该结论在任一点的相应酉坐标下成立。

特别地，当 $k>1$ 时选一个秩一的非零 $W$，其核中有非零 $s$，所以 $S$ 并非严格 Griffiths 负；当 $N-k>1$ 时，秩一 $W$ 的伴随核中亦有非零 $q$，所以 $Q$ 并非严格 Griffiths 正。这些零方向不妨碍行列式线丛的严格正性。事实上
$$
                 R^{\det S^*}(W,\bar W)
                       =\operatorname{tr}(W^*W)
                       =\sum_{\alpha,a}|W_{\alpha a}|^2>0
                       \quad(W\ne0).
\tag{122.5}
$$
由 $\det Q\simeq\det S^*$，商丛的行列式同样具有正曲率。这解释了为什么高秩几何中取行列式可以消除单个纤维测试的零方向：非零切向量至少使一个纤维方向发生非零变化，迹恰好累加这些变化的平方。

## 习题

<div data-mb-exercise="ch122-ex01">

**练习 122.1。** 用度量相容性证明 (122.1) 中反向分块为 $-A^*$，并解释为何 $A$ 无 $(0,1)$ 分量。

</div>

<div data-mb-exercise="ch122-ex02">

**练习 122.2。** 从 (122.2) 证明对任意 $i,j$，$\operatorname{tr}R^E_{i\bar j}=\operatorname{tr}R^S_{i\bar j}+\operatorname{tr}R^Q_{i\bar j}$，包括 $A_i$ 为矩形矩阵的情形。

</div>

<div data-mb-exercise="ch122-ex03">

**练习 122.3。** 在平凡 $\mathbb C^2$ 丛中取由 $e_m(z)=(1,z^m)$ 张成的全纯线子丛，$m\ge1$。计算曲率并指出何时在 $z=0$ 具有零方向。

</div>

<div data-mb-exercise="ch122-ex04">

**练习 122.4。** 在 $\operatorname{Gr}(2,\mathbb C^4)$ 中取 $W=\operatorname{diag}(1,2)$ 与 $W'=\operatorname{diag}(1,0)$。计算子丛、商丛及 $\det S^*$ 沿这两个方向的曲率，指出测试的零方向。

</div>

<div data-mb-exercise="ch122-ex05">

**练习 122.5。** 给定全纯子丛 $S\subset E$，证明 $A$ 恒等于零当且仅当正交分裂 $E=S\oplus S^\perp$ 是全纯分裂。说明此时 (122.2) 如何简化。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十二章)
