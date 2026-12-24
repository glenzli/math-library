# 第四十章　Hall 的简单子对象：删哪一格、以及怎样得到整系数多项式环

缩去一条不变直线，看上去可能把一个短块变掉，也可能从一条长链上抽走最后一格。区别并不由这条线的坐标是否只占一个块决定，而由它落在算子像的哪一层决定。这个判据能逐项算出简单因子的乘法。若改为连续取零算子作商，一面整旗又可用各步的秩来排序，得到不除以任何计数系数的多项式生成元。

## 40.1 不变直线落在哪层，就删哪一格

设 $W$ 的型为 $\nu$，写 $\nu'_j=\#\{i:\nu_i\ge j\}$，并令

$$
 F_j=\ker T\cap \operatorname{im}T^{j-1}\qquad(j\ge1).
$$

每条 Jordan 链末端给核的一条基线；当链长至少为 $j$ 时，这条基线仍在 $T^{j-1}$ 的像中。因此 $\dim F_j=\nu'_j$。

**定理（乘以一维简单类）。** 若 $L$ 是 $F_j$ 中不属于 $F_{j+1}$ 的一条线，$W/L$ 的 Jordan 型是把一个长度 $j$ 的块减短一格所得的分拆。这样的线共有

$$
 \frac{q^{\nu'_j}-q^{\nu'_{j+1}}}{q-1}.
$$

若没有长度 $j$ 的块，则这一层没有可选的线。

**证明。** 对一条不变线，诱导算子必须为零，因为它既是一维标量又是幂零，所以线在核里。$L\subseteq\operatorname{im}T^k$ 当且仅当 $0\le k<j$。商上的 $k$ 次像正是 $(\operatorname{im}T^k+L)/L$，故该秩在 $k<j$ 时较原秩少一，其余不变。缩短一个长度 $j$ 的块，贡献到各次秩的改变恰好是这个序列。各次秩的相邻差给出块长至少为该次数的块数，因此确定 Jordan 型。两层空间大小相减得到非零向量数，再除去每条线上的 $q-1$ 个非零向量，给系数。若 $\nu'_j=\nu'_{j+1}$，公式为零，正对应无块可减。

按[第三十九章](39_nilpotent_hall_multiplication_and_flag_counting.md)的乘法顺序，这给 $g^\nu_{\lambda,(1)}$：若 $\lambda$ 正是 $\nu$ 缩去上述一格的结果，用相应 $j$ 代入；否则系数为零。不需要选择某条特别的 Jordan 基线，跨几块的线也按同样规则归类。

## 40.2 把整旗排在它允许的最大秩之前

对固定维数的分拆定义偏序：若 $\operatorname{rank}T_\mu^i\le\operatorname{rank}T_\lambda^i$ 对所有 $i\ge1$ 成立，就记 $\mu\preceq\lambda$。反对称性来自秩序列决定 Jordan 型。令

$$
 e_r=u_{(1^r)}\quad(r\ge1),\qquad
 P_\lambda=e_{r_1}e_{r_2}\cdots e_{r_\ell},
 \qquad r_i=\lambda'_i>0.
$$

对空分拆令 $P_\varnothing=1$。

**定理（半单旗的单位三角性）。** 展开 $P_\lambda$ 时，$u_\lambda$ 的系数为一，其他项 $u_\mu$ 全满足 $\mu\prec\lambda$。

**证明。** 系数数的是下降的旗 $W=G_0\supseteq G_1\supseteq\cdots\supseteq G_\ell=0$，其中各商空间 $G_{i-1}/G_i$ 的维数为 $r_i$，且都是零算子。这等价于 $TG_{i-1}\subseteq G_i$，所以 $T^iW\subseteq G_i$。而

$$
 \dim G_i=\sum_{a>i} r_a
         =\operatorname{rank}T_\lambda^i
$$

（每个 Jordan 块长 $d$ 对右边贡献 $\max(d-i,0)$）。因此出现的所有整体都至多有型 $\lambda$ 的各次秩。若整体型正是 $\lambda$，那么 $T^iW$ 与 $G_i$ 维数相同，包含迫使 $G_i=T^iW$，且这一面旗确实满足每步条件，所以恰有一面。

## 40.3 半单类就是一组自由生成元

**推论。** 固定 $q$，幂零 Hall 代数作为分次环同构于

$$
  \mathbb Z[e_1,e_2,e_3,\ldots],\qquad \deg e_r=r .
$$

**证明。** 每个总维数只含有限个分拆，选一个与秩偏序相容的线性顺序。刚才的矩阵以一为对角，其他项严格向较低型，因此整系数可逆：逐项减去已经表达出来的较低项即可。故 $P_\lambda$ 组成整系数基。另一方面，交换性保证每个普通单项式只由其因子大小的多重集决定，将这些大小递减排列就是唯一一列共轭分拆 $\lambda'$。所以多项式环的标准单项式恰送到这组基，既生成又没有多项式关系。

[第九章](09_symmetric_functions_as_a_hopf_algebra.md)也用一个每个正次数一元的多项式环组织对称函数。这里证明的是幂零 Hall **环**的整系数基，并未同时给出与那一章余乘相容的同构；两边的生成元名称相似，不能据此省略余乘检查。

## 习题

<div data-mb-exercise="ch40-ex01">

对型 $(3,2,2,1)$，按深度列出所有不变线的三类数量，并求各自的商型。

</div>

<div data-mb-exercise="ch40-ex02">

若 $W$ 型为 $(2,2)$，说明所有不变线为何都给同一商型，并求乘法中相应系数。

</div>

<div data-mb-exercise="ch40-ex03">

写出 $P_{(2,1)}$，解释其中 $u_{(2,1)}$ 系数为何是一个、$u_{(3)}$ 系数为何为零。再核对零算子的型出现几次。

</div>

<div data-mb-exercise="ch40-ex04">

求 $e_2^2$ 的全部系数。将旗条件写成 $\operatorname{im}T\subseteq G_1\subseteq\ker T$，分别处理三种不同的秩。

</div>

<div data-mb-exercise="ch40-ex05">

只用 $e_1,e_2,e_3$ 表示 $u_{(2)}$ 和 $u_{(3)}$，并说明所得表达为何唯一。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
