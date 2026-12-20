# 第七章　实对称矩阵的谱定理

在单位圆 $s^2+t^2=1$ 上，$s^2+8st-5t^2$ 最大能取到多少？沿两条坐标轴试一试，只得到 $1$ 和 $-5$；取 $s=t=1/\sqrt2$，却能得到 $2$。看来，至少有一条更合适的方向藏在两条坐标轴之间。配方可以把原式写成 $(s+4t)^2-21t^2$，但新坐标 $(s+4t,t)$ 不保长度：原来的单位向量 $(0,1)$ 在新坐标中成了 $(4,1)$。因此，配方得到的两个系数不能直接告诉我们原来单位圆上的最值。

更合适的办法是转动坐标轴，让混合项消失，同时让单位圆仍然是单位圆。问题在于，第一根轴该朝哪里？到了三维或更高维，即使找到了第一根轴，还得说明余下的轴能否在与它垂直的空间中继续寻找。先不猜角度，我们从最值本身找方向。

## 7.1 从单位球面上找第一根轴

沿用“内积与正交分解”中的欧氏内积。对 $x,y\in\mathbb R^n$，记 $\langle x,y\rangle=x^\top y$，$\|x\|=\sqrt{\langle x,x\rangle}$。这个内积是实双线性的、对称的，且非零向量与自身的内积严格为正。

**定义 7.1（实对称矩阵与 Rayleigh 商）。** 设 $n\ge 1$，$A\in\mathbb R^{n\times n}$。若 $A^\top=A$，称 $A$ 为实对称矩阵。对任意这样的实方阵，不论它是否对称，二次型 $q_A:\mathbb R^n\to\mathbb R$ 及其在非零向量上的 Rayleigh 商分别为
$$
q_A(x)=x^\top Ax,\qquad R_A(x)=\frac{x^\top Ax}{x^\top x}\quad(x\ne 0).
$$

对称性允许把 $A$ 从内积的一边移到另一边。若 $A^\top=A$，则对任意实向量 $x,y\in\mathbb R^n$，
$$
\langle Ax,y\rangle=x^\top A^\top y=x^\top Ay=\langle x,Ay\rangle.
\tag{7.1}
$$

将非零向量 $x$ 乘以非零实数，Rayleigh 商的分子和分母会乘上同一个平方因子。因此 $R_A(x)=R_A(x/\|x\|)$。对单位向量 $x$，这个商就是 $Ax$ 在 $x$ 方向上的有向分量 $\langle x,Ax\rangle$，而不是 $Ax$ 的长度。下面让这个分量尽可能大，再看最大点给出了什么。

**命题 7.2（极大点给出单位特征向量）。** 设 $n\ge 1$，$A\in\mathbb R^{n\times n}$ 为实对称矩阵。$R_A$ 在单位球面 $S^{n-1}=\{x\in\mathbb R^n:\|x\|=1\}$ 上达到最大值。每一个达到最大值的 $u\in S^{n-1}$ 都满足 $Au=R_A(u)u$。因此 $A$ 至少有一个实特征值及相应的实单位特征向量。

**证明。** 先说明最大值确实存在。这里引用 Heine–Borel 定理的有限维版本：欧氏空间 $\mathbb R^n$ 中的闭有界集是紧集。闭单位球 $\{x:\|x\|\le 1\}$ 因此是紧的。由于 $\|x\|^2=\sum_{i=1}^n x_i^2$ 连续，单位球面是闭单位球的闭子集，因而也紧。又因 $n\ge 1$，球面非空。实分析中的最值定理说，非空紧集上的连续实值函数能达到最大值和最小值。在球面上，$R_A$ 等于多项式函数 $q_A$，所以它在某个 $u\in S^{n-1}$ 处达到最大值。记 $\lambda=R_A(u)$。

现在沿任意 $h\in\mathbb R^n$ 扰动 $u$。当实数 $t$ 充分接近 $0$ 时，$u+th$ 非零，因为它的长度平方连续且在 $t=0$ 时等于 $1$。扰动后的向量未必还在球面上，但把它除以自己的长度并不改变 Rayleigh 商。所以
$$
\phi_h(t)=R_A(u+th)
$$
在 $t=0$ 处取局部最大值。这里不必事先要求 $h$ 与 $u$ 垂直。

展开分子、分母，并用式 $(7.1)$ 合并分子中的两个一次项，得到
$$
\phi_h(t)=
\frac{\lambda+2t\langle h,Au\rangle+t^2\langle h,Ah\rangle}
     {1+2t\langle h,u\rangle+t^2\|h\|^2}.
$$
减去 $\phi_h(0)=\lambda$，再除以 $t$ 并令 $t\to 0$，便有
$$
\phi_h'(0)=2\langle h,Au-\lambda u\rangle.
\tag{7.2}
$$
由于 $\phi_h(0)$ 是局部最大值，足够靠近 $0$ 的正 $t$ 给出非正的差商，负 $t$ 给出非负的差商。导数存在，所以它只能为零。这对每个 $h$ 都成立；特别取 $h=Au-\lambda u$，得 $\|Au-\lambda u\|^2=0$，于是 $Au=\lambda u$。

## 7.2 沿着正交补继续

找到一根特征向量作为轴，并不意味着随手选取的垂直方向也是特征方向。归纳所需要的条件更弱：垂直于这根轴的向量经过 $A$ 后，仍然垂直于它。这样就可以留在较小的空间里，重新找下一根轴。

**引理 7.3（不变的正交补）。** 设 $n\ge 1$，$A\in\mathbb R^{n\times n}$ 为实对称矩阵，$u$ 为满足 $Au=\lambda u$ 的实单位向量，其中 $\lambda\in\mathbb R$。则
$$
W=u^\perp=\{x\in\mathbb R^n:\langle u,x\rangle=0\}
$$
是 $n-1$ 维子空间，且 $A(W)\subseteq W$。若 $n>1$，则限制映射 $A|_W:W\to W$ 在 $W$ 的任一标准正交基下的矩阵都是实对称的。

**证明。** $W$ 是线性函数 $x\mapsto\langle u,x\rangle$ 的核。对任意 $x\in\mathbb R^n$，分解
$$
x=\langle u,x\rangle u+\bigl(x-\langle u,x\rangle u\bigr)
$$
的第二项属于 $W$。而 $cu\in W$ 意味着 $0=\langle u,cu\rangle=c$。因此把 $u$ 添到 $W$ 的任一组基中，所得向量既张成 $\mathbb R^n$，又线性无关。由“基与维数”中基的向量个数等于维数的结论，$\dim W=n-1$。当 $n=1$ 时，$W=\{0\}$。

对每个 $x\in W$，由式 $(7.1)$ 和 $Au=\lambda u$，
$$
\langle u,Ax\rangle=\langle Au,x\rangle=\lambda\langle u,x\rangle=0.
$$
所以 $Ax\in W$。当 $n>1$ 时，取 $W$ 的任一标准正交基 $e_1,\ldots,e_{n-1}$。这样的基存在：$W$ 继承欧氏内积，可以用“内积与正交分解”中的施密特正交化，把它的任一组基化为张成同一空间的标准正交基。设 $B=(b_{ij})$ 是限制映射在这组基下的矩阵。因为与 $e_i$ 取内积能取出第 $i$ 个坐标，由式 $(7.1)$，
$$
b_{ij}=\langle e_i,Ae_j\rangle=\langle Ae_i,e_j\rangle
      =\langle e_j,Ae_i\rangle=b_{ji}.
$$
因而 $B$ 实对称。

在基 $(u,e_1,\ldots,e_{n-1})$ 下看这个结果：第一列只有顶端的特征值可能非零，其他列在第一行的坐标全是零。余下的矩阵恰好是限制映射的矩阵 $B$。这不是从原矩阵任意删掉一行一列，而是先选准一根轴，再把问题缩小一维。

**定义 7.4（正交矩阵与正交对角化）。** 设 $n\ge 1$。若 $Q\in\mathbb R^{n\times n}$ 满足 $Q^\top Q=I_n$，称 $Q$ 为正交矩阵。若 $A\in\mathbb R^{n\times n}$ 存在正交矩阵 $Q$ 和实对角矩阵 $D$，使得 $Q^\top A Q=D$，就称 $A$ 可以正交对角化。

条件 $Q^\top Q=I_n$ 表示 $Q$ 的列是两两正交的单位向量。若它们的线性组合等于零，与各列分别取内积可知所有系数都为零。这 $n$ 列因而构成 $\mathbb R^n$ 的一组基，$Q$ 可逆且 $Q^{-1}=Q^\top$。

**定理 7.5（实对称矩阵的谱定理）。** 对任意 $n\ge 1$ 及 $A\in\mathbb R^{n\times n}$，$A$ 实对称当且仅当 $A$ 可以正交对角化。对称时，$\mathbb R^n$ 有一组由 $A$ 的实单位特征向量组成的标准正交基。把这些向量依次排成 $Q$ 的列，便得到 $Q^\top A Q=D$，其中 $D$ 的第 $i$ 个对角元是第 $i$ 列对应的特征值。

**证明。** 先对维数 $n$ 归纳，证明实对称矩阵有标准正交特征基。当 $n=1$ 时，矩阵只有一个实数条目，向量 $(1)$ 是单位特征向量。设 $n\ge 2$，且结论在 $n-1$ 维成立。由命题 7.2 取单位特征向量 $u$。由引理 7.3，$W=u^\perp$ 是 $n-1$ 维不变子空间，在它的一组标准正交基下，限制映射的矩阵 $B$ 实对称。

令 $E\in\mathbb R^{n\times(n-1)}$ 的列为这组基向量。由限制映射的矩阵定义，$AE=EB$，且 $E^\top E=I_{n-1}$。归纳假设给出 $B$ 的一组标准正交特征向量 $v_1,\ldots,v_{n-1}$，记 $Bv_i=\mu_i v_i$。向量 $Ev_i$ 张成 $W$，因为 $v_i$ 张成 $\mathbb R^{n-1}$ 而 $E$ 的像是 $W$。它们的内积满足 $\langle Ev_i,Ev_j\rangle=\langle v_i,v_j\rangle$，并且
$$
A(Ev_i)=EBv_i=\mu_i Ev_i.
$$
因此把 $u$ 添进去，就得到 $\mathbb R^n$ 的一组标准正交特征基。

把这组基排成 $Q=[q_1,\ldots,q_n]$，令 $D=\operatorname{diag}(\lambda_1,\ldots,\lambda_n)$，其中 $Aq_i=\lambda_i q_i$。逐列比较得 $AQ=QD$，左乘 $Q^\top$ 就得到 $Q^\top A Q=D$。反过来，若 $Q^\top A Q=D$ 且 $Q$ 正交、$D$ 实对角，则 $A=QDQ^\top$。因为 $D^\top=D$，转置后仍是 $QDQ^\top$，所以 $A^\top=A$。

归纳中去掉的是一根轴，不是整个特征空间。所以在正交补中再次得到同一个特征值，并不妨碍证明。定理既不要求特征值互不相同，也不要求它们非零。来自不同特征值的向量则有更强的性质：不必特意挑选，它们已经正交。

**命题 7.6（不同特征值的正交性）。** 设 $n\ge 1$，$A\in\mathbb R^{n\times n}$ 实对称。若非零实向量 $v,w$ 满足 $Av=\lambda v$、$Aw=\mu w$，且 $\lambda,\mu\in\mathbb R$、$\lambda\ne\mu$，则 $\langle v,w\rangle=0$。

**证明。** 由式 $(7.1)$，$\lambda\langle v,w\rangle=\langle Av,w\rangle=\langle v,Aw\rangle=\mu\langle v,w\rangle$。因为 $\lambda-\mu\ne0$，内积只能为零。

## 7.3 在正交坐标中读取二次型

按“矩阵与换基”的公式，若可逆矩阵 $Q$ 的列是新基在原坐标中的列向量，新坐标为 $z$，则原坐标为 $x=Qz$，线性映射的新矩阵为 $Q^{-1}AQ$。二次型的换坐标看起来不同：把 $x=Qz$ 代入 $x^\top Ax$ 的两处，得到的是 $z^\top Q^\top A Qz$。恰好因为正交矩阵满足 $Q^{-1}=Q^\top$，同一次换基既对角化了线性映射，也消去了二次型的混合项。

**命题 7.7（二次型与端点特征值）。** 设 $n\ge 1$，$A\in\mathbb R^{n\times n}$ 实对称，$Q=[q_1,\ldots,q_n]$ 的列是它的一组标准正交特征基，且 $Aq_i=\lambda_i q_i$。记 $\lambda_-=\min_i\lambda_i$，$\lambda_+=\max_i\lambda_i$。对任意 $x\in\mathbb R^n$，令 $z=Q^\top x$，则
$$
\|x\|^2=\sum_{i=1}^n z_i^2,\qquad q_A(x)=\sum_{i=1}^n\lambda_i z_i^2.
$$
对于非零 $x$，有 $\lambda_-\le R_A(x)\le\lambda_+$。左端等号恰在 $Ax=\lambda_-x$ 时成立，右端等号恰在 $Ax=\lambda_+x$ 时成立。

**证明。** 由定义 7.4，$x=Qz$，故 $\|x\|^2=z^\top Q^\top Qz=z^\top z$。由定理 7.5 证明中的列向量等式，$Q^\top A Q=\operatorname{diag}(\lambda_1,\ldots,\lambda_n)=D$，故 $q_A(x)=z^\top Dz$，得到所列公式。

对非零 $x$，$R_A(x)$ 是以 $z_i^2/\|z\|^2$ 为权重的特征值平均。这些权重非负，和为 $1$，所以平均值在两端之间。要等于上端点，所有严格小于 $\lambda_+$ 的项都必须有零权重；要等于下端点，所有严格大于 $\lambda_-$ 的项都必须有零权重。这分别等价于 $Dz=\lambda_+z$ 和 $Dz=\lambda_-z$，换回原坐标就是所给的等号条件。每个端点至少有一列 $q_i$ 对应，所以两端都能取到。若两端相同，则每个非零向量都同时取到两端。

**例 7.8（在单位圆上求最值）。** 求实对称矩阵
$$
A=\begin{pmatrix}1&4\\4&-5\end{pmatrix}
$$
的一组标准正交特征向量。在这组坐标中写出 $q_A(s,t)=s^2+8st-5t^2$，并求它在单位圆上的最值及所有取等点。

**解。** 对实数 $\lambda$，特征向量方程等价于 $(A-\lambda I_2)x=0$ 有非零解。按“行列式与可逆性”中的判据，这恰在方阵 $A-\lambda I_2$ 的行列式为零时成立。计算得
$$
\det(A-\lambda I_2)=(1-\lambda)(-5-\lambda)-16=(\lambda-3)(\lambda+7).
$$
当 $\lambda=3$ 时，方程组化为 $s=2t$；当 $\lambda=-7$ 时，化为 $t=-2s$。分别取 $(2,1)^\top$ 和 $(-1,2)^\top$。它们的内积为 $-2+2=0$，长度均为 $\sqrt5$。归一化后得到
$$
Q=\frac1{\sqrt5}\begin{pmatrix}2&-1\\1&2\end{pmatrix},
\qquad Q^\top A Q=\begin{pmatrix}3&0\\0&-7\end{pmatrix}.
$$
新坐标为 $z_1=(2s+t)/\sqrt5$、$z_2=(-s+2t)/\sqrt5$，于是 $q_A=3z_1^2-7z_2^2$。单位圆的方程仍然是 $z_1^2+z_2^2=1$。由命题 7.7，最大值为 $3$，恰在 $\pm(2,1)^\top/\sqrt5$ 处取得；最小值为 $-7$，恰在 $\pm(-1,2)^\top/\sqrt5$ 处取得。这次两个平方项的系数就是最值，因为消掉混合项的同时保住了长度约束。

## 7.4 去掉对称性以后

矩阵不对称时，球面仍然紧，Rayleigh 商仍然能取到最大值。失效的是求导后的推断：分子中的一次项来自 $h^\top Au$ 和 $u^\top Ah$，没有对称性就不能把它们合并成 $2h^\top Au$。两个反例显示了不同程度的失败。

**反例 7.9（有最大值，却没有实特征向量）。** 取 $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。对 $x=(s,t)^\top$，有 $x^\top Jx=-st+ts=0$，所以每个单位向量都是 Rayleigh 商的最大点。但 $J^2=-I_2$。如果 $Jx=\lambda x$ 对某个非零实向量 $x$ 和实数 $\lambda$ 成立，就会有 $-x=J^2x=\lambda^2 x$，即 $\lambda^2=-1$，不可能。

**反例 7.10（能对角化，却不能正交对角化）。** 取 $B=\begin{pmatrix}1&1\\0&2\end{pmatrix}$。按例 7.8 所用的行列式判据，$\det(B-\lambda I_2)=(1-\lambda)(2-\lambda)$，所以特征值为 $1,2$。解相应的特征向量方程，两个特征空间分别是 $x_2=0$ 与 $x_1=x_2$ 两条直线。向量 $(1,0)^\top$ 和 $(1,1)^\top$ 线性无关，故能作为一组基使 $B$ 对角化。但从两条直线上各取一个非零向量，内积总是非零，因为它等于两个非零倍数的乘积。没有任何归一化能把这组特征方向变成正交方向。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 设 $A=\begin{pmatrix}3&-3\\-3&11\end{pmatrix}$。求一个正交矩阵 $Q$ 和一个实对角矩阵 $D$，使 $Q^\top A Q=D$。在坐标 $z=Q^\top x$ 中写出 $q_A(x)$，并求曲线 $q_A(x)=24$ 上离原点最近和最远的全部点。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 设 $a=(1,1,1)^\top$，对实参数 $t$ 定义 $A_t=I_3+t aa^\top$。随 $t$ 确定 $A_t$ 的全部特征值和相应的特征空间，求 $R_{A_t}$ 在单位球面上的最大值及所有最大点，并指出 $A_t$ 在何时不可逆。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 设 $n\ge1$，$A\in\mathbb R^{n\times n}$ 实对称。证明：若单位向量 $u$ 是 $q_A$ 在单位球面上的局部极大点，即对球面上充分靠近 $u$ 的所有 $v$ 都有 $q_A(v)\le q_A(u)$，则 $u$ 也是全局最大点。另举一个实对称矩阵的单位特征向量，它在球面上既不是局部极大点，也不是局部极小点。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 设 $n\ge1$，$B\in\mathbb R^{n\times n}$，令 $S=(B+B^\top)/2$。证明对每个非零 $x$ 都有 $R_B(x)=R_S(x)$，从而确定 $R_B$ 在单位球面上的最大值。构造一个二维实矩阵 $B$，使 $R_B(x)>0$ 对所有非零 $x$ 成立，但 $B$ 没有实特征值。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 设 $n\ge1$，$P\in\mathbb R^{n\times n}$ 满足 $P^2=P$。证明 $P$ 实对称当且仅当 $\operatorname{im}P$ 与 $\ker P$ 正交，即两个子空间中的任意一对向量的内积为零。在这个条件成立时，证明对每个 $x\in\mathbb R^n$，$Px$ 是 $\operatorname{im}P$ 中离 $x$ 最近的唯一一点。

</div>
