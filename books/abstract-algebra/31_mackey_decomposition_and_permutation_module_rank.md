# 第三十一章　Mackey 分解、诱导不可约性与置换模的秩

Mackey 分解定理描述诱导表示限制到另一个子群后的直和分解。基本方法是将左陪集集合按限制子群的作用分解为轨道，并在各轨道上构造稳定子群的诱导表示。借助 Frobenius 互反，可以导出诱导表示的不可约性判据及置换模自同态空间的维数公式。

## 31.1　双陪集分解与 Mackey 定理

设 $G$ 为有限群，$H,K\le G$ 为任意子群，$U$ 为标量域 $k$ 上的有限维 $H$-表示。记 $G/H$ 为全部左陪集 $xH$ 所成集合，不要求 $H$ 正规或此集合为群。$K$ 通过左乘作用于 $G/H$；左陪集 $xH$ 的轨道为 $\{axH:a\in K\}$。两个左陪集处于同一 $K$-轨道当且仅当它们的代表元处于同一双陪集 $KxH$。因此 $K$-轨道与双陪集集合 $K\backslash G/H$ 一一对应。

选每个双陪集的代表 $x$，定义
$$
J_x=K\cap xHx^{-1}.
$$
$J_x$ 恰是陪集 $xH$ 在 $K$ 中的点稳定子：对 $a\in K$，$axH=xH$ 当且仅当 $x^{-1}ax\in H$，即 $a\in K\cap xHx^{-1}$。共轭映射 $J_x\to H$，$a\mapsto x^{-1}ax$，为群同态。将 $U$ 沿该同态限制，得到底层向量空间仍为 $U$ 的 $J_x$-表示 $U_x$，其作用定义为
$$
a\cdot_x u=(x^{-1}ax)u\qquad(a\in J_x).
$$
由于 $x^{-1}J_xx\le H$，右端由原 $H$-表示的作用定义；共轭映射为群同态，故所得作用满足群乘法及单位元条件。因此 $U_x$ 为良定义的 $J_x$-表示。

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
对于一般 $a\in k[K]$，先将 $a\mapsto ax$ 按群代数乘法定义，再令双线性映射 $(a,u)\mapsto ax\otimes u$。上式及线性性给出对任意 $b\in k[J_x]$ 的平衡关系，故映射 $F_x$ 良定义，并由 $F_x(ba\otimes u)=b(ax\otimes u)$（$b\in K$）知其为等变映射。取 $T_x$ 为 $K/J_x$ 的左陪集代表元集合，则 $aJ_x\mapsto axH$ 从 $K/J_x$ 到 $K$ 在 $xH$ 上的轨道为双射：满射由轨道定义成立，而 $axH=a'xH$ 当且仅当 $(a')^{-1}a\in K\cap xHx^{-1}=J_x$。对于各轨道同时取这些代表元，全部 $ax$（$x\in D,a\in T_x$）恰构成 $G/H$ 的一组代表元。由第30章的直和坐标，$k[K]\otimes_{k[J_x]}U_x$ 具有 $\bigoplus_{a\in T_x}a\otimes U_x$ 的分解，而对应的目标轨道子空间为 $\bigoplus_{a\in T_x}ax\otimes U$。$F_x$ 在每对相应分量上都是底层空间 $U$ 的恒等线性同构，故在该轨道子空间上双射。不同轨道的目标子空间构成直和，且覆盖全部陪集分量，因此 $\bigoplus_x F_x$ 给出式（31.1）的 $K$-表示同构。$\square$

双陪集代表元的选取不影响分解的同构类型：每种选择均由 $F_x$ 同构于同一个轨道子空间。上述论证同时给出计数式
$$
\sum_{x\in D}[K:J_x]=[G:H].
$$
两边乘以 $\dim_k U$ 即为 Mackey 分解的维数等式。

![左陪集上的双陪集轨道](assets/ch31-double-coset-orbits.svg)

图31.1　以 $G=S_3$、$H=K=\langle(12)\rangle$ 为例。陪集集合通过 $xH\mapsto x(3)$ 识别为三点集合，两个 $K$-轨道分别为 $\{3\}$ 与 $\{1,2\}$。点稳定子分别为 $K$ 和平凡群，对应式（31.1）中的两个分量，维数分别为 $\dim_k U$ 与 $2\dim_k U$。

例如 $G=S_3$，$H=\langle(123)\rangle$，$K=\langle(12)\rangle$ 时，$K$ 在两个 $H$ 陪集上传递，唯一双陪集取 $x=1$，且 $J_x=\{1\}$。对任意一维 $H$-表示 $U$，诱导后限制到 $K$ 都同构于 $K$ 的左正规表示。若取 $k=\mathbb C$，其特征标在 $1$ 处为二，在 $(12)$ 处为零；这正与上一章例 30.1 的矩阵吻合。

## 31.2　诱导表示的 Mackey 不可约性判据

本节取 $k=\mathbb C$，设 $U$ 是 $H$ 的不可约表示。取 $K=H$，并令 $D$ 中的单位双陪集取代表 $x=1$。复有限群表示完全可约，若 $A,B$ 为两个这样的表示，则
$$
\dim\operatorname{Hom}_H(A,B)=\dim\operatorname{Hom}_H(B,A).
$$
将 $A,B$ 分别分解为同一组不可约表示的直和，记相应重数为 $a_i,b_i$。由复 Schur 引理，两个方向的 Hom 空间维数都等于 $\sum_i a_i b_i$，故维数相等。以下先将 Frobenius 互反用于 $\operatorname{End}_G(\operatorname{Ind}_H^G U)$，再应用 Mackey 分解，将到直和的 Hom 空间分解，使用 Hom 维数对称性逐项交换两个变量；随后将 Frobenius 互反用于 $\operatorname{Hom}_H(\operatorname{Ind}_{J_x}^H U_x,U)$，得到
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

对于单位双陪集 $H$，取 $x=1$，有 $J_1=H$、$U_1=U$，由复 Schur 引理，该项等于 $\dim\operatorname{End}_H(U)=1$。其余各项为非负整数。由于 $U$ 不可约而非零，所诱导的表示非零（维数为 $[G:H]\dim U>0$）。对任何非零完全可约复表示，若不可约分量重数为 $m_i$，其自同态空间的维数为 $\sum_i m_i^2$，等于1恰好在只有一种分量且重数为1时，即表示不可约。由式（31.2），诱导不可约当且仅当对每个非单位双陪集代表 $x$，均有 $\operatorname{Hom}_{J_x}(U_x,\operatorname{Res}_{J_x}^H U)=0$。特别地若 $H\triangleleft G$，则 $J_x=H$，双陪集就是左陪集 $xH$，且 $U_x$ 为不可约的共轭表示（沿自同构 $a\mapsto x^{-1}ax$ 得到）。由 Schur 引理，其 Hom 维数为0当且仅当 $U_x$ 与 $U$ 不同构。因此判据简化为对每个 $x\notin H$ 均有 $U_x\not\cong U$；这里对所有此类元素的表述与仅检查陪集代表等价，因为若 $x'=xh$（$h\in H$），则 $U_{x'}$ 与 $U_x$ 通过原表示的 $h^{-1}$ 作用同构。

例如在 $S_3$ 中正规子群 $A_3$ 上的一维非平凡表示经任一子群外的对换共轭后，其特征标变为逆特征标，所得两个非平凡特征标不同，故诱导表示不可约。若诱导平凡表示，经共轭仍为平凡表示，非平凡双陪集的项为1，故诱导表示可约。更多一般系数域下的 Mackey 分解与应用见 [Conrad 的 Mackey 理论讲义](https://math.stanford.edu/~conrad/210BPage/handouts/mackey.pdf)；这里的不可约性判据明确在复数域上使用了半单性。

## 31.3　置换模的自同态代数与有序点对轨道

现在假设 $G$ 传递作用在有限非空集合 $X$ 上，选定一点，记其稳定子群为 $H$。由该点的轨道映射，$X\cong G/H$。其复置换模 $V=\mathbb C[X]$ 是平凡 $H$-表示的诱导。由式 (31.2)，每个双陪集对应一维 Hom 空间，故
$$
\dim\operatorname{End}_G(V)=|H\backslash G/H|.
\tag{31.3}
$$
该维数公式也可由矩阵直接推出，且这一矩阵方法本身适用于任意系数域。以 $e_y$ 为由 $y\in X$ 编号的置换基，令线性算子 $A$ 满足 $Ae_y=\sum_{x\in X}A_{xy}e_x$。群作用为 $g e_y=e_{gy}$，故 $Ag e_y=A e_{gy}=\sum_x A_{gx,gy}e_{gx}$，而 $gAe_y=\sum_x A_{xy}e_{gx}$。因此 $A$ 与每个群元素交换当且仅当
$$
A_{gx,gy}=A_{xy}\qquad(g\in G).
$$
式中矩阵坐标在 $X\times X$ 的对角 $G$-作用轨道上恰为常值。对每个轨道 $\mathcal O$，在其对应位置取1、其余取0的矩阵为一个等变算子；这些轨道指示矩阵线性无关且生成全部等变矩阵，所以维数为有序点对轨道数。固定基点 $x_0\in X$ 且 $H=G_{x_0}$。由传递性，每个 $G$-轨道均有形如 $(x,x_0)$ 的代表；$(x,x_0)$ 与 $(y,x_0)$ 同轨当且仅当存在 $h\in H$ 使 $hx=y$。因此有序点对轨道与 $H$ 在 $X$ 上的轨道一一对应，借助等变双射 $G/H\to X$，得到式（31.3）的双陪集数。

由于 $G$ 在 $X$ 上传递，一个向量被全群固定当且仅当其全部坐标相等，故固定向量空间为一维 $\mathbb C\mathbf1_X$。以下讨论 $|X|\ge2$ 的情形；坐标和为零的子空间 $V_0$ 由 $G$ 保持，并且与常向量直线正交（置换保持通常 Hermite 内积）。因为 $|X|$ 在 $\mathbb C$ 中非零，任何向量沿常向量的分量可由坐标平均得到，余项坐标和为零，所以有 $G$-表示直和
$$
V=\mathbb C\mathbf 1_X\oplus V_0.
$$
$V_0$ 不含平凡表示。令 $m_\lambda$ 表示各非平凡不可约表示在 $V_0$ 中的重数，则
$$
|H\backslash G/H|=1+\sum_\lambda m_\lambda^2.
\tag{31.4}
$$
在 $|X|\ge2$ 的假设下，对角集合 $\{(x,x):x\in X\}$ 为一个非空轨道（由传递性），非对角集合也非空。二重传递恰指非对角有序点对单独构成一个轨道，即总轨道数为2。由式（31.4），这等价于 $\sum_\lambda m_\lambda^2=1$，而各 $m_\lambda$ 为非负整数，故等价于 $V_0$ 只有一个重数为1的不可约分量，即 $V_0$ 不可约。论证不要求群作用忠实。

作为轨道数较多的例子，考虑 $S_4$ 对六个二元子集的置换作用。作用集合为全部二元子集，两个子集有交集大小 $0,1,2$ 三种情形；交集大小相同的两个有序点对可由一个排列互相映射，所以自同态空间维数是三。式 (31.4) 说明坐标和零子表示恰含两个不同构的不可约分量，各重数一。练习31.4计算这两个分量的维数。

## 习题

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 对调正文例中的两个子群：在 $S_3$ 中取 $H=\langle(12)\rangle$、$K=A_3$。将 $H$ 的非平凡一维表示诱导后限制到 $K$，写出 Mackey 分解，并进一步分解成 $K$ 的复不可约表示。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 设 $G$ 为有限群，$H\triangleleft G$，$\chi:H\to\mathbb C^\times$ 为一维复特征标（即一维表示的群同态）。令 $I=\{g\in G:\forall h\in H,\ \chi(g^{-1}hg)=\chi(h)\}$。证明 $I$ 是包含 $H$ 的子群，并证明 $\dim_{\mathbb C}\operatorname{End}_G(\operatorname{Ind}_H^G\chi)=[I:H]$。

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
