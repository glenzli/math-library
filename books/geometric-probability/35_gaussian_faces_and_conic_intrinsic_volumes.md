# 第三十五章　把高斯点投到一只锥上，最后会落在哪一维的面

第一象限外的一点投影回去，可能落入内部、落到坐标轴，或者直接落到原点。一般凸多面锥也是如此，但决定落面的并不只是锥本身所占的角度：投影点要沿着面的方向，残余又要沿着允许把点推出去的法向方向。这两个角度落在正交的空间里。

**先修。** [高斯向量的长度与方向](31_gaussian_simplex_volumes_and_chi_products.md)、欧氏正交投影、凸锥与相对内部。

## 35.1　投影把一点拆成两根相互垂直的箭头

令 $C\subset\mathbb R^d$ 为闭凸多面锥，极锥用负号约定

$$
C^\circ=\{y:\langle y,z\rangle\le0\ \text{对所有 }z\in C\}.
$$

取 $x=\Pi_C g$ 为最近点，$y=g-x$。最小化平方距离的一阶条件是 $\langle y,z-x\rangle\le0$ 对所有 $z\in C$。分别取 $z=0,2x$ 得 $\langle x,y\rangle=0$，于是该条件又给 $y\in C^\circ$。反过来，若 $g=x+y$，$x\in C,y\in C^\circ$，且相互垂直，就满足同一个一阶条件，所以 $x$ 确为投影。交换原锥、极锥，用双极等式 $(C^\circ)^\circ=C$，也得到 $y=\Pi_{C^\circ}g$。

每个 $x\in C$ 都处于唯一面的相对内部。设它的面是 $F$，$W_F=\operatorname{span}F$，$k=\dim W_F$，并记

$$
N_F=C^\circ\cap W_F^\perp.
$$

若 $x\in\operatorname{relint}F$，则任何 $v\in W_F$ 都可小幅沿 $x\pm tv$ 留在 $F$。故对 $y\in C^\circ$，$\langle y,x\rangle=0$ 当且仅当 $y$ 在 $W_F^\perp$。于是有事件等价

$$
\Pi_Cg\in\operatorname{relint}F
\quad\Longleftrightarrow\quad
g_{W_F}\in\operatorname{relint}F,\qquad g_{W_F^\perp}\in N_F. \tag{35.1}
$$

这里 $g_W$ 指正交分量。正向来自投影分解及 $x\in W_F,y\in W_F^\perp$；反向把两个分量相加满足同一投影判据。

$N_F$ 是极锥的一张面，且在 $W_F^\perp$ 中满维。为看出后一句，把 $C$ 写成有限个半空间 $\langle a_i,z\rangle\le0$ 的交，线性等式可写成两条。对 $x\in\operatorname{relint}F$，令 $I=\{i:\langle a_i,x\rangle=0\}$。固定这些等式后，其他不等式在 $x$ 附近严格成立，因此这些等式的共同核正是 $W_F$：其与 $C$ 相交是含 $x$ 于相对内部的面。每根活跃法向 $a_i$ 属于 $N_F$，它们张成 $W_F^\perp$，所以 $N_F$ 的维数为 $d-k$。

## 35.2　两块角度相乘，得到整张概率表

令 $G\sim N(0,I_d)$，记 $V_C$ 为包含 $\Pi_C G$ 的相对内部之面的维数。定义锥内在体积

$$
v_k(C)=\mathbb P(V_C=k),\qquad 0\le k\le d.
$$

对某子空间 $W$ 中的锥 $D$，写 $\omega_W(D)$ 为标准 $W$ 高斯进入 $D$ 的概率；零维约定 $\omega_{\{0\}}(\{0\})=1$。若 $W$ 非零，这也就是 $D$ 所占的球面方向比例。因为两个正交高斯分量独立，(35.1) 得出

$$
v_k(C)=\sum_{\dim F=k}\omega_{W_F}(F)\,\omega_{W_F^\perp}(N_F). \tag{35.2}
$$

相对边界不影响这些几率：每块锥在所用子空间中满维，较低维的边界是零测集。尤其投影到 $F$ 的同时，极锥投影几乎必定进入 $N_F$ 的相对内部，从而 $V_{C^\circ}=d-V_C$ 几乎处处（用同一个 $G$ 定义二者）。

例如 $\mathbb R_{\ge0}^d$ 中逐坐标投影成 $\max(G_i,0)$。每个严格为正的坐标多占一个面方向，所以 $V_C$ 正是 $d$ 次独立公平投掷的成功数。对平面凸楔形，若开角 $\theta\in(0,\pi)$，则内部机会为 $\theta/(2\pi)$；极锥开角是 $\pi-\theta$，故原点机会为 $(\pi-\theta)/(2\pi)$；余下两条边合计 $1/2$。

## 35.3　给定落面的维数后，仍各自保留原来的半径分布

式 (35.1) 只限制两个高斯分量的**方向**。在各自子空间里，长度与方向独立；零维分量长度恒为零。记

$$
X=\|\Pi_CG\|^2,\qquad Y=\|\Pi_{C^\circ}G\|^2.
$$

在事件「落入 $F$ 的相对内部」上，$(X,Y)$ 的条件分布是一对独立的 $\chi_k^2,\chi_{d-k}^2$，其中零自由度表示常量零。该条件分布只依赖 $k$，所以给定 $V_C=k$ 时仍成立。因此投影长度平方的联合分布，是以 $(v_k(C))_k$ 为权的一组卡方对混合。下一章用这一点比较锥的平均投影长度与随机落面维数的波动。

## 习题

[查看本章题解](SOLUTIONS.md#第三十五章)

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 若 $C$ 就是一个 $k$ 维线性子空间，求全部 $v_j(C)$ 与 $(X,Y)$ 的联合分布。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 对正交正象限，写出 $v_k$ 并以组合方式重新解释 (35.2) 中每个 $k$ 维面的贡献。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 令 $C=\{t e_1:t\ge0\}$ 为 $\mathbb R^d$ 中的一条射线。求两种投影落面事件的概率，以及给定 $V_C=0$ 时 $Y$ 的分布。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 对开角为 $\theta$ 的平面凸楔形，证明每条边的落面概率是 $1/4$；与仅凭总概率得到的 $v_1=1/2$ 对照。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 对位于正交因子空间中的两只多面锥 $C_1,C_2$，证明 $v_k(C_1\times C_2)=\sum_{i+j=k}v_i(C_1)v_j(C_2)$。

</div>
