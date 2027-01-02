# 第三十一章　双陪集为什么能拆开限制表示，又能数出不可约的重数

Mackey 分解定理描述诱导表示限制到另一个子群后的直和分解。基本方法是将左陪集集合按限制子群的作用分解为轨道，并在各轨道上构造稳定子群的诱导表示。借助 Frobenius 互反，可以导出诱导表示的不可约性判据及置换模自同态空间的维数公式。

## 31.1　双陪集上的诱导块

设 $G$ 为有限群，$H,K$ 为任意两个子群，不要求二者正规或具有包含关系，$U$ 是域 $k$ 上的有限维 $H$-表示。$K$ 通过左乘作用于 $G/H$，一个陪集 $xH$ 的轨道为 $KxH/H$ 中的左陪集集合。因此轨道与双陪集集合 $K\backslash G/H$ 一一对应。

选每个双陪集的代表 $x$，定义
$$
J_x=K\cap xHx^{-1}.
$$
这是 $xH$ 在 $K$ 中的稳定子群，因为 $a xH=xH$ 当且仅当 $x^{-1}ax\in H$。$U_x$ 表示底层空间为 $U$ 的 $J_x$-表示，定义其作用为
$$
a\cdot_x u=(x^{-1}ax)u\qquad(a\in J_x).
$$
右端使用 $H$ 对 $U$ 的原作用，因而良定义。这里 $U_x$ 由选取的双陪集代表元确定。

**定理 31.1（Mackey 分解）。** 以 $D$ 表示双陪集代表的集合，有 $K$-表示同构
$$
\operatorname{Res}_K^G\operatorname{Ind}_H^G U
\cong\bigoplus_{x\in D}\operatorname{Ind}_{J_x}^K U_x .
\tag{31.1}
$$

**证明。** 由上一章的陪集分解，每个 $K$ 轨道上的全部陪集分量的直和为 $K$-不变子空间；各轨道对应的子空间构成直和。对给定的轨道 $KxH/H$，构造
$$
F_x:k[K]\otimes_{k[J_x]}U_x\longrightarrow
k[G]\otimes_{k[H]}U,\qquad
a\otimes u\longmapsto ax\otimes u.
$$
对于 $b\in J_x$，由 $bx=x(x^{-1}bx)$ 得
$$
abx\otimes u=ax\otimes(x^{-1}bx)u,
$$
所以映射满足源张量积的平衡关系。它与 $K$ 左乘相容，其像包含于对应轨道子空间。取 $K/J_x$ 的左陪集代表 $a$；映射 $aJ_x\mapsto axH$ 给出到目标轨道的双射，因为两个像相等当且仅当两代表确定相同的 $J_x$ 左陪集。因此每个源空间的陪集分量 $a\otimes U_x$ 映至互异的目标陪集分量 $ax\otimes U$，给出底层向量空间的同构。因此 $F_x$ 对该轨道子空间为双射。对全部轨道作直和即得结论。$\square$

双陪集代表元的选取不影响分解的同构类型：每种选择均由 $F_x$ 同构于同一个轨道子空间。上述论证同时给出计数式
$$
\sum_{x\in D}[K:J_x]=[G:H].
$$
两边乘以 $\dim_k U$ 即为 Mackey 分解的维数等式。

例如 $G=S_3$，$H=\langle(123)\rangle$，$K=\langle(12)\rangle$ 时，$K$ 在两个 $H$ 陪集上传递，唯一双陪集取 $x=1$，且 $J_x=\{1\}$。对任意一维 $H$-表示 $U$，诱导后限制到 $K$ 都同构于 $K$ 的左正规表示。其特征标在 $1$ 处为二，在 $(12)$ 处为零；这正与上一章例 30.1 的矩阵吻合。

## 31.2　从双陪集判断诱导的不可约性

本节取 $k=\mathbb C$，设 $U$ 是 $H$ 的不可约表示。取 $K=H$，并令 $D$ 中的单位双陪集取代表 $x=1$。复有限群表示完全可约，若 $A,B$ 为两个这样的表示，则
$$
\dim\operatorname{Hom}_H(A,B)=\dim\operatorname{Hom}_H(B,A).
$$
将二者分别分解为不可约表示后，两侧维数均为相应不可约重数乘积之和。由 Frobenius 互反、Mackey 分解和这条维数对称性，
$$
\begin{aligned}
\dim\operatorname{End}_G(\operatorname{Ind}_H^G U)
&=\dim\operatorname{Hom}_H(U,\operatorname{Res}_H^G\operatorname{Ind}_H^G U)\\
&=\sum_{x\in D}\dim\operatorname{Hom}_H(\operatorname{Ind}_{J_x}^H U_x,U)\\
&=\sum_{x\in D}\dim\operatorname{Hom}_{J_x}(U_x,\operatorname{Res}_{J_x}^H U).
\end{aligned}
\tag{31.2}
$$
这里第二个等号只用了 Hom 维数对称性，不蕴含反向 Hom 空间的自然同构。

单位双陪集的项由 Schur 引理为1。因此 $\operatorname{Ind}_H^G U$ 不可约，当且仅当每个非单位双陪集代表 $x$ 的末式中的项为零。确实，若诱导表示的不可约分量的重数为 $m_i$，则自同态空间维数是 $\sum_i m_i^2$；非零表示的这个维数等于一当且仅当表示不可约。若 $H$ 正规，各 $J_x=H$，判据可简化为：对每个 $x\notin H$，共轭表示 $U_x$ 必须都不同构于 $U$。反之，若 $xH$ 是某个非单位陪集而 $U_x\cong U$，自同态空间的维数至少为2，诱导可约。

例如在 $S_3$ 中正规子群 $A_3$ 上的一维非平凡表示经任一子群外的对换共轭后，其特征标变为逆特征标，所得两个非平凡特征标不同，故诱导表示不可约。若诱导平凡表示，经共轭仍为平凡表示，非平凡双陪集的项为1，故诱导表示可约。更多一般系数域下的 Mackey 分解与应用见 [Conrad 的 Mackey 理论讲义](https://math.stanford.edu/~conrad/210BPage/handouts/mackey.pdf)；这里的不可约性判据明确在复数域上使用了半单性。

## 31.3　置换模的自同态代数与有序点对轨道

现在假设 $G$ 传递作用在有限非空集合 $X$ 上，选定一点，记其稳定子群为 $H$。由该点的轨道映射，$X\cong G/H$。其复置换模 $V=\mathbb C[X]$ 是平凡 $H$-表示的诱导。由式 (31.2)，每个双陪集对应一维 Hom 空间，故
$$
\dim\operatorname{End}_G(V)=|H\backslash G/H|.
\tag{31.3}
$$
也可直接通过等变矩阵求维数：对于基向量 $e_y$ 设 $Ae_y=\sum_{x\in X}A_{xy}e_x$，$A$ 与每个群元交换当且仅当
$$
A_{gx,gy}=A_{xy}\qquad(g\in G).
$$
这意味着矩阵系数恰须在 $X\times X$ 的对角 $G$-作用轨道上取常值，每个轨道独立确定一个自由坐标。由于传递性，可先将第二坐标映至选定点，再由该点的稳定子群作用于第一坐标；因此有序点对轨道数等于 $H$ 在 $G/H$ 上的轨道数，即式 (31.3) 的双陪集数。

固定向量空间恰为一维常向量空间。$|X|\ge2$ 时，常向量的补空间为坐标和为零的子空间 $V_0$。不变内积给出正交分解
$$
V=\mathbb C\mathbf 1_X\oplus V_0.
$$
$V_0$ 不含平凡表示。令 $m_\lambda$ 表示各非平凡不可约表示在 $V_0$ 中的重数，则
$$
|H\backslash G/H|=1+\sum_\lambda m_\lambda^2.
\tag{31.4}
$$
若作用在不同点的有序对上传递（即二重传递），有序点对恰有对角及非对角两条轨道，故 $V_0$ 不可约。反之若该子表示不可约，自同态空间维数为二，除去对角轨道后只有一条轨道，故作用二重传递。这一结论没有要求群在 $X$ 上的作用必须忠实。

作为轨道数较多的例子，考虑 $S_4$ 对六个二元子集的置换作用。作用集合为全部二元子集，两个子集有交集大小 $0,1,2$ 三种情形；交集大小相同的两个有序点对可由一个排列互相映射，所以自同态空间维数是三。式 (31.4) 说明坐标和零子表示恰含两个不同构的不可约分量，各重数一。练习31.4计算这两个分量的维数。

## 习题

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 对调正文例中的两个子群：在 $S_3$ 中取 $H=\langle(12)\rangle$、$K=A_3$。将 $H$ 的非平凡一维表示诱导后限制到 $K$，写出 Mackey 分解，并进一步分解成 $K$ 的复不可约表示。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 设 $H\triangleleft G$，$\chi:H\to\mathbb C^\times$ 为一维特征标。令 $I=\{g\in G:\forall h\in H,\ \chi(g^{-1}hg)=\chi(h)\}$。证明 $I$ 为含 $H$ 的子群，并证明诱导表示的自同态空间维数恰为 $[I:H]$。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 对 $0\le r\le n$，$S_n$ 自然作用于所有 $r$ 元子集组成的集合 $X$。证明 $\dim\operatorname{End}_{S_n}(\mathbb C[X])=\min(r,n-r)+1$。何时该作用在至少两个点上二重传递？

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 令 $V=\mathbb C[X]$，$X$ 为四个字母的全部二元子集。构造一个从四维自然置换模到 $V$ 的等变线性嵌入，并计算 $V$ 的三个不可约分量的维数。说明余下二维不变补空间不能分解为两个一维子表示。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 令 Klein 四元群 $G=C_2\times C_2$ 在自身上左正则作用。列出有序点对的轨道，用它们计算自同态维数，并显式构造四条不可约特征线。对照式 (31.4)。

</div>

[本章习题解答](SOLUTIONS.md#第三十一章)
