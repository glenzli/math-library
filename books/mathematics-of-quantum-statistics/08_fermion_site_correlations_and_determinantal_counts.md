# 第八章　能量模式各自占据，换到位置上为什么会反相关

第三章把自由费米气体写成独立的能量模式占据。可是把粒子是否出现的探测器放在不同位置，各处的读数一般不独立：位置基和能量基不同，反对称性会改变同时出现的概率。本章从有限维模型出发，先算两处，再算任意有限区域的总粒子数。这个变化不需要在 Hamiltonian 里加入粒子间作用力。

## 8.1 先选模式，再测位置

单粒子空间为 $\mathbb C^d$，位置基记为 $e_x$、能量模式记为 $u_j$；酉矩阵 $U$ 的第 $j$ 列是 $u_j$ 在位置基中的分量。独立地选取每个模式 $j$，选中概率为 $p_j\in[0,1]$，把选中集合记为 $J$。在通常有限温度的巨正则情形，$p_j=(e^{\beta(\varepsilon_j-\mu)}+1)^{-1}$。本章允许取 $0$ 或 $1$；确定的 $J$ 就描述了一份 Slater 行列式。

给定 $J$，按编号从小到大写归一化楔积 $\bigwedge_{j\in J}u_j$。位置测量得到占据集合 $X$，其大小一定等于 $|J|$。将楔积按位置基展开，对应 $X=A$ 的振幅是 $\det U_{A,J}$；因此概率为 $|\det U_{A,J}|^2$。换一份排列只改变振幅的符号，概率不变。以下用 $n_x=1_{\{x\in X\}}$，并令
$$
K=U\operatorname{diag}(p_1,\ldots,p_d)U^* .
$$
这个厄米矩阵满足 $0\le K\le I$；不等式表示相应二次型非负。

## 8.2 任意指定位置同时占据的概率

**定理 8.1（位置占据的行列式公式）。** 对任意位置子集 $A$，
$$
\mathbb P(A\subset X)=\det K_A,\qquad
\mathbb E\prod_{x=1}^d(1+s_x n_x)=\det(I+SK),
\tag{8.1}
$$
其中 $K_A$ 是以 $A$ 作行列指标的主子矩阵，$S=\operatorname{diag}(s_1,\ldots,s_d)$。空行列式取一。

**证明。** 固定 $J$，写 $U_J$ 为相应列组成的矩阵、$P_J=U_JU_J^*$。按位置测量的概率公式与 Cauchy–Binet 恒等式给
$$
\mathbb E\!\left[\prod_x(1+s_x n_x)\,\middle|\,J\right]
=\det\bigl(U_J^*(I+S)U_J\bigr)
=\det(I+SP_J).
$$
后一等式用 $U_J^*U_J=I$ 与 $\det(I+AB)=\det(I+BA)$，大小不同的单位矩阵分别放在相容的空间。比较 $\prod_{x\in A}s_x$ 的系数，得到条件包含概率 $\det((P_J)_A)$。再用一次 Cauchy–Binet，
$$
\det((P_J)_A)=\sum_{\substack{B\subset J\\|B|=|A|}}|\det U_{A,B}|^2 .
$$
取期望时每个 $B$ 出现的概率是 $\prod_{j\in B}p_j$。这个加权的行列式和恰等于 $\det K_A$。将这些主子式按 $\prod_{x\in A}s_x$ 拼回，即得第二式。

取 $|A|=1,2$，得到很直接的尺度：
$$
\mathbb E n_x=K_{xx},\qquad
\operatorname{Cov}(n_x,n_y)=-|K_{xy}|^2\quad (x\ne y).
\tag{8.2}
$$
当两处共用相干的占据模式时，非对角元可以非零，反相关就出现。若位置基本来就是能量基，$K$ 对角，式 (8.1) 的生成式退化为独立伯努利乘积。这两句话说的是不同基上的不同测量。

## 8.3 一个区域的总数又能写回伯努利和

**命题 8.2（区域计数谱）。** 取位置区域 $A$，令 $N_A=\sum_{x\in A}n_x$。若 $K_A$ 的特征值是 $\lambda_1,\ldots,\lambda_{|A|}$，则
$$
\mathbb E t^{N_A}=\det\bigl(I+(t-1)K_A\bigr)
=\prod_{j=1}^{|A|}(1-\lambda_j+\lambda_jt).
\tag{8.3}
$$
因此 $N_A$ 的分布等同独立伯努利和，且
$$
\mathbb E N_A=\operatorname{tr}K_A,\qquad
\operatorname{Var}(N_A)=\operatorname{tr}K_A-\operatorname{tr}(K_A^2).
\tag{8.4}
$$

**证明。** 对 (8.1) 令 $s_x=t-1$ 当 $x\in A$，否则置零，式中只剩 $K_A$ 的主子式；这就是第一重行列式。限制二次型给 $0\le K_A\le I$，所以谱分解后的各项是合法的伯努利生成函数。比较多项式系数得到同分布，于是均值与方差是各伯努利均值与方差的和。这里的独立变量取自矩阵谱，不对应区域内某个确切位置。

**例题 8.3（两点上只有一个粒子）。** 唯一占据模式为 $(e_1+e_2)/\sqrt2$，未占据模式与它正交。此时 $K$ 的四个元素都是 $1/2$，两个位置各以 $1/2$ 的概率被占据，却从不会同时占据；协方差为 $-1/4$。观察完整的两点，谱为 $(1,0)$，总数总等于一。只看其中一点，限制矩阵的谱则是 $(1/2)$，计数有非零方差。

上述行列式推导只依赖有限维外幂和独立模式，可与 [Klich 的费米计数迹公式](https://arxiv.org/abs/cond-mat/0209642) 对照；一般的行列式点场见 [Soshnikov](https://arxiv.org/abs/math/0002099)。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 两个位置，$u_\pm=(e_1\pm e_2)/\sqrt2$ 的选中概率分别为 $3/4,1/4$。求两个位置同时占据的概率、各自的均值以及协方差。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 若只有一个归一化模式 $u$ 被确定占据，求区域 $A$ 的计数分布及其方差，指出 $K_A$ 的非零特征值何时不存在。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 假设 $K$ 是正交投影。只用矩阵条目证明 $\sum_{y\ne x}\operatorname{Cov}(n_x,n_y)=-\operatorname{Var}(n_x)$，并给出概率含义。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 三点环 $x=0,1,2$，能量模式取三点离散 Fourier 基，选中概率依次为 $(1,1/2,0)$。求一对不同位置同时占据的概率，并求全环计数的分布。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 固定 $x$ 且 $p=K_{xx}>0$。令 $R$ 包含其他位置，证明在 $n_x=1$ 条件下，$R$ 中的包含概率仍是主子行列式，给出新核 $K_R-K_{R,x}K_{x,R}/p$ 并证明它仍介于零与单位矩阵之间。

</div>
