# 第七章　对单独系统是正的，和别的系统放在一起还会是正的吗

假设用一个线性规则更新密度矩阵。对接触到的单独系统，它能把每份密度矩阵送到另一份密度矩阵，看起来就够了。但是第五章已经看到：单独一边的密度矩阵只记录边缘情况，它可能来自一个与另一边纠缠的联合状态。若只更新这一边，对整个联合状态的矩阵仍必须为正。本章把这个要求化为一个有限阶矩阵的正性检验，并说明它为何等价于「先将系统放进更大的空间，再不读其中一部分」。

## 7.1 正性与完全正性差在哪里

记 $M_n$ 为 $n\times n$ 复矩阵空间。设 $\Phi:M_n\to M_m$ 为复线性映射，$n,m$ 分别是输入、输出的维数。

- 若 $A\succeq0$ 蕴含 $\Phi(A)\succeq0$，称 $\Phi$ **正**。
- 若对每个整数 $k\ge1$，$\operatorname{id}_k\otimes\Phi$ 都是正的，称 $\Phi$ **完全正**。这里 $\operatorname{id}_k$ 保持辅助系统不变；只对每个乘积态分别有正性，不足以涵盖所有联合态。
- 若 $\operatorname{tr}\Phi(A)=\operatorname{tr}A$ 对所有 $A$ 成立，称 $\Phi$ **保迹**。完全正且保迹的映射称为有限维量子通道。数学上只检验密度矩阵的迹也足够，因为正矩阵可按迹缩放，自伴矩阵可写成正矩阵的差，最后用复线性延拓到所有矩阵。

**例题 7.1（转置在单系统上没有问题）。** 取 $\mathsf T(A)=A^{\mathsf T}$，在标准基中转置但不取复共轭。若 $A\succeq0$，它可写成 $B B^\dagger$，于是 $A^{\mathsf T}=\overline B\,(\overline B)^\dagger\succeq0$，并且转置保迹。可是在 $\mathbb C^2\otimes\mathbb C^2$ 取
$$
|\Omega\rangle=|00\rangle+|11\rangle,\qquad
\rho=\tfrac12|\Omega\rangle\langle\Omega|.
$$
对第二边取转置后，
$$
(\operatorname{id}_2\otimes\mathsf T)(\rho)
=\tfrac12\sum_{i,j=0}^1 |i\rangle\langle j|\otimes |j\rangle\langle i|
=\tfrac12 F,
$$
其中 $F$ 交换两个因子。向量 $(|01\rangle-|10\rangle)/\sqrt2$ 的 $F$ 特征值为 $-1$，所以输出有负特征值 $-1/2$。这正是「单独为正」无法保证「与任意辅助系统合用仍为正」的区别。

## 7.2 检查一个矩阵就够了

固定输入标准基 $(e_a)_{a=1}^n$，记 $L_{ab}=|e_a\rangle\langle e_b|$，以及未归一化向量 $\Omega_n=\sum_{a=1}^n e_a\otimes e_a$。**Choi 矩阵**定义为
$$
C_\Phi=(\operatorname{id}_n\otimes\Phi)(|\Omega_n\rangle\langle\Omega_n|)
=\sum_{a,b=1}^nL_{ab}\otimes\Phi(L_{ab}),
\tag{7.1}
$$
位于 $\mathbb C^n\otimes\mathbb C^m$ 上。$\Omega_n$ 故意未归一化：用归一化向量也能检验正性，但正矩阵会缩小 $n$ 倍，偏迹的单位条件要随之改写。

**定理 7.2（有限维 Choi–Kraus 表示）。** 以下三项等价：

1. $\Phi$ 完全正；
2. $C_\Phi\succeq0$；
3. 存在有限列 $m\times n$ 矩阵 $K_\ell$，使 $\Phi(A)=\sum_\ell K_\ell A K_\ell^\dagger$ 对每个 $A\in M_n$ 成立。

这些矩阵称为 Kraus 算符。取给定 $\Phi$ 的所有这类表示，非零 Kraus 算符的最少个数恰为 $\operatorname{rank}C_\Phi$。

**证明。** 第一项推出第二项，因为式（7.1）正是在带一个 $n$ 维辅助因子时，对正算符 $|\Omega_n\rangle\langle\Omega_n|$ 的作用。若 $C_\Phi\succeq0$，用谱分解表示为 $\sum_\ell|w_\ell\rangle\langle w_\ell|$，其中将各正特征值的平方根吸收入相应向量 $w_\ell$。把 $w_\ell=\sum_a e_a\otimes k_{\ell,a}$，令 $K_\ell e_a=k_{\ell,a}$ 定出矩阵 $K_\ell$。那么
$$
|w_\ell\rangle\langle w_\ell|
=\sum_{a,b}L_{ab}\otimes K_\ell L_{ab}K_\ell^\dagger .
$$
比较式（7.1）的各个分块，得到 $\Phi(L_{ab})=\sum_\ell K_\ell L_{ab}K_\ell^\dagger$。矩阵单位张成 $M_n$，故同式适用于任意 $A$。

反过来，若有第三项，则对任意辅助维数 $k$ 和正矩阵 $X$，有
$$
(\operatorname{id}_k\otimes\Phi)(X)
=\sum_\ell (I_k\otimes K_\ell)X(I_k\otimes K_\ell)^\dagger\succeq0.
$$
因此完全正。谱分解使用 $\operatorname{rank}C_\Phi$ 个向量就能给出表示；任何 Kraus 表示套用到式（7.1）都会把 $C_\Phi$ 写成同样数量的至多秩一项之和，所以不可能再少。零映射的 $C_\Phi=0$，用空和即可。

更原始的矩阵代数表述见 [Choi 的原论文](https://doi.org/10.1016/0024-3795(75)90075-0)。这里的重要区别是，Choi 矩阵的正性检查一个特殊的**联合输入**，而不只是检查每个基向量有没有被送到合理的单边状态。

## 7.3 什么时候保持总概率，如何放进联合空间

**命题 7.3（保迹与等距扩张）。** 若 $\Phi$ 有 Kraus 表示，则下列条件等价：
$$
\Phi\text{ 保迹}\quad\Longleftrightarrow\quad
\sum_\ell K_\ell^\dagger K_\ell=I_n
\quad\Longleftrightarrow\quad
\operatorname{tr}_{\mathrm{out}} C_\Phi=I_n .
\tag{7.2}
$$
这里 $\operatorname{tr}_{\mathrm{out}}$ 是在式（7.1）的输出因子上取偏迹。任一量子通道均可写为
$$
\Phi(A)=\operatorname{tr}_{\mathcal E}(W A W^\dagger),
\qquad
W\psi=\sum_\ell K_\ell\psi\otimes f_\ell,
$$
其中 $(f_\ell)$ 是辅助空间 $\mathcal E$ 的正交基，且 $W:\mathbb C^n\to\mathbb C^m\otimes\mathcal E$ 为等距嵌入。

**证明。** 迹的循环关系给 $\operatorname{tr}\Phi(A)=\operatorname{tr}(A\sum_\ell K_\ell^\dagger K_\ell)$。若此值对所有 $A$ 都等于 $\operatorname{tr}A$，则逐个取矩阵单位作测试，得到 $\sum_\ell K_\ell^\dagger K_\ell=I_n$；反过来也直接成立。式（7.1）取输出因子的偏迹，得到 $\sum_{a,b} L_{ab}\operatorname{tr}\Phi(L_{ab})$，它等于 $I_n$ 恰当且仅当每个矩阵单位的迹被保留。对于 $W$，辅助基正交给 $W^\dagger W=\sum_\ell K_\ell^\dagger K_\ell=I_n$，在 $W A W^\dagger$ 展开式上取辅助偏迹，只有辅助基指标相同的项留下，剩下的正是 Kraus 和。

因此第六章的测量若实现为 $M_j$ 并且丢掉结果标签，就有输出 $\sum_j M_j\rho M_j^\dagger$。它是量子通道，因为 $\sum_j M_j^\dagger M_j=\sum_j E_j=I$。只保留某个结果时，尚未归一化的该项仍是完全正操作，但其迹是该结果概率，一般不是一。归一化的条件态必须另按发生的结果计算。

**例题 7.4（两个算符描述有限的能级弛豫）。** 在二维上取参数 $0\le p\le1$ 和
$$
K_0=\begin{pmatrix}1&0\\0&\sqrt{1-p}\end{pmatrix},\qquad
K_1=\begin{pmatrix}0&\sqrt p\\0&0\end{pmatrix}.
$$
两项 $K_j^\dagger K_j$ 的和为 $I$，故给出通道。它把状态矩阵变为
$$
\begin{pmatrix}a&b\\\overline b&d\end{pmatrix}
\ \longmapsto\
\begin{pmatrix}a+pd&\sqrt{1-p}\,b\\\sqrt{1-p}\,\overline b&(1-p)d\end{pmatrix}.
$$
占据概率从第二个基状态向第一个转移，但迹保持；非对角元也衰减。当 $p>0$，若状态固定不变，必有 $d=b=0,a=1$。这不同于对系统单独作一个幺正共轭：把辅助的变化丢掉之后，不同初态可在反复作用中趋于同一个稳定状态。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　设 $\phi\in\mathbb C^m$ 是单位向量。对映射 $\Phi(A)=\operatorname{tr}(A)|\phi\rangle\langle\phi|$，构造 Kraus 表示、求 Choi 矩阵与其秩，并解释为什么除非 $n=1$，不能只用一个 Kraus 算符表示它。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　在二维令 $Z=\operatorname{diag}(1,-1)$，$\Phi_t(A)=(1-t)A+t Z A Z$，其中 $0\le t\le1$。求该通道对四个矩阵元的作用和 Choi 矩阵的全部非零特征值；解释 $t=1/2$ 与两个端点的差别。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　连续使用例题 7.4 的两个弛豫通道，参数依次为 $p,q$。证明复合仍是同一型的通道，并求合成参数。再由一般 Kraus 公式证明两个完全正保迹映射的复合仍完全正保迹。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　若 $\Phi(A)=\sum_\ell K_\ell A K_\ell^\dagger$ 保迹，定义作用于输出效应的反推映射 $\Phi^\dagger(B)=\sum_\ell K_\ell^\dagger B K_\ell$。证明任何输出 POVM 经它反推仍是输入 POVM，并核对先通道后测量与直接按反推后的 POVM 测量有相同概率。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　在二维取 $\Psi_t(A)=t A^{\mathsf T}+(1-t)\operatorname{tr}(A)I/2$，其中 $0\le t\le1$。证明它始终正且保迹，再用交换算符的对称、反对称子空间算出它完全正恰在什么参数范围内。

</div>
