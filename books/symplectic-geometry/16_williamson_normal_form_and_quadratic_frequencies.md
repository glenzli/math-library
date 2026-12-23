# 第十六章　正定二次型如何分成一组互不干扰的振子

一个正定二次能量可以用正交变换对角化，但把所有位置与动量随意混在一起的正交变换，不一定还保留 Hamilton 方程的配对。对一组耦合振子，我们想同时完成两件事：交叉能量项消失，新的每对坐标仍是一对正则变量。Williamson 标准形说明这是办得到的，而且每对坐标所得的系数恰是该振子的角频率。本章从一个实反对称矩阵的二维块直接构造这套坐标。

## 16.1　选定辛配对与能量矩阵

以 $(q_1,p_1,\ldots,q_n,p_n)$ 交错排序，置
$$
J_2=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad J=\bigoplus_{j=1}^n J_2.
$$
辛形式为 $\omega(u,v)=u^{\mathsf T}Jv$；矩阵 $S$ 保辛当且仅当 $S^{\mathsf T}JS=J$。沿用第 2 章的 $\iota_{X_H}\omega=dH$，对 $H(z)=\tfrac12z^{\mathsf T}Gz$（$G$ 实对称正定），有
$$
\dot z=JGz.
$$
普通特征值读出的是 $G$ 在正交坐标中的能量倍率，线性运动本身却由 $JG$ 决定。

## 16.2　把一个反对称矩阵拆成旋转平面

**引理 16.1。** 对任意可逆实反对称矩阵 $L$，存在正交矩阵 $U$ 与正数 $a_1,\ldots,a_n$，使
$$
U^{\mathsf T}LU=\bigoplus_{j=1}^n a_j J_2.
$$

**证明。** $-L^2=L^{\mathsf T}L$ 对称正定。取其一个单位特征向量 $e$，特征值为 $a^2>0$，再令 $f=-Le/a$。由反对称性 $e\perp f$，且 $|Le|=a$，故 $f$ 也是单位向量。又有 $Le=-af,Lf=ae$，所以此二维空间不变，且在基 $(e,f)$ 上得到所示块。对任意处于该平面正交补的向量 $v$，$\langle Lv,w\rangle=-\langle v,Lw\rangle=0$ 对平面内所有 $w$ 成立，故正交补也不变；限制后的 $L$ 仍可逆。递归完成。$\square$

**定理 16.2（Williamson 标准形）。** 对任意实对称正定矩阵 $G$，存在实线性保辛 $S$ 和正数 $\nu_1,\ldots,\nu_n$，使
$$
S^{\mathsf T}GS=D,\qquad D=\bigoplus_{j=1}^n \nu_j I_2.
$$
这些正数按重数唯一，由 $JG$ 的特征值对 $\pm\mathrm i\nu_j$ 决定。

**证明。** 取正定平方根并置 $L=G^{-1/2}J G^{-1/2}$。它可逆且反对称；由引理取 $U$，令 $\nu_j=a_j^{-1}$，构造
$$
S=G^{-1/2}U D^{1/2}.
$$
直接相乘，$S^{\mathsf T}GS=D$，而
$$
S^{\mathsf T}JS=D^{1/2}(U^{\mathsf T}LU)D^{1/2}
=\bigoplus_j \nu_j a_j J_2=J.
$$
从保辛等式用 $J^2=-I$ 得 $S^{-1}J=JS^{\mathsf T}$，所以
$$
S^{-1}(JG)S=J(S^{\mathsf T}GS)=JD.
$$
各二维块 $\nu_j J_2$ 的特征值是 $\pm\mathrm i\nu_j$，故无序频率表只由原系统决定。$\square$

## 16.3　标准块就是正则振子

在 $z=S y$ 中，$H=\sum_j\nu_j(Q_j^2+P_j^2)/2$，方程是 $\dot Q_j=\nu_jP_j,\ \dot P_j=-\nu_jQ_j$。各对独立旋转，周期为 $2\pi/\nu_j$（零振幅块始终不动）。这说明标准形保留的是时间尺度，不仅是等能面的几何形状。

**例 16.3。** 单对位置与动量的 $H=(a q^2+b p^2)/2$，$a,b>0$。取 $q=(b/a)^{1/4}Q,\ p=(a/b)^{1/4}P$，面积配对不变，而能量变为 $\sqrt{ab}(Q^2+P^2)/2$。只看 普通矩阵的对角元素 $a,b$ 会看见两个倍率；振子实际只有一个频率 $\sqrt{ab}$。

## 16.4　习题

<div data-mb-exercise="ch16-ex01">

**1.** 在单对变量中取 $G=\operatorname{diag}(9,4)$。显式给出保辛缩放、标准频率及非零轨道周期，并用原坐标下的二阶方程作核对。

</div>

<div data-mb-exercise="ch16-ex02">

**2.** 若 $G=\begin{pmatrix}5&1\\1&2\end{pmatrix}$，不展开 $G^{-1/2}$ 的具体元素，构造一个保辛矩阵使 $G$ 标准化。再解释一对变量时为何只要 $\det S=1$ 即保辛。

</div>

<div data-mb-exercise="ch16-ex03">

**3.** 取 $D=\operatorname{diag}(2,2,3,3)$。令 $T$ 保持 $q_1,q_2$，将 $p_1$ 改成 $p_1+q_2$、$p_2$ 改成 $p_2+q_1$，置 $G=T^{\mathsf T}DT$。证明 $G$ 有交叉项而辛频率仍为 $2,3$。

</div>

<div data-mb-exercise="ch16-ex04">

**4.** 证明 $\det G=\prod_j\nu_j^2$。比较行列式相同的两个四维能量矩阵 $G_1=\operatorname{diag}(1,1,4,4)$、$G_2=\operatorname{diag}(2,2,2,2)$：能否经保辛变换互换？

</div>

<div data-mb-exercise="ch16-ex05">

**5.** 在两对标准坐标中，两个振幅均非零。频率是 $2,3$ 时求整条轨道的最小正周期；把后一个频率改成 $\sqrt2$，轨道还能闭合吗？

</div>

[查看本章题解](SOLUTIONS.md#第十六章)
