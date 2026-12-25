# 第二十六章　费米粒子总数完全固定，为什么一个小块仍有纠缠熵

一张由若干正交轨道填满的 Slater 态，整个系统里有多少粒子毫不含糊。但把空间切成两块，一条占据轨道可能一半在这边、一半在另一边，小块里到底有多少粒子就不再确定。这个数涨落与纠缠有关，但并不是纠缠熵本身。本章先找出能让各条跨界轨道彼此独立的基，再从同一组谱数分别计算量子熵和计数方差，并说明只知道两个计数矩会漏掉什么。

## 26.1　把占据空间按跨界程度分解

在有限维单粒子 Hilbert 空间 $\mathcal H=\mathcal H_A\oplus\mathcal H_B$ 中，将一个纯的固定数费米态取成 Slater 行列式：填满 $r$ 维子空间 $V$，占据投影为 $P$。记 $P_A,P_B$ 为两个区域的正交投影。选定区域 $A$ 的费米占据基在前、$B$ 的在后的顺序，外代数的占据基给出 $\mathcal F(\mathcal H)\simeq\mathcal F(\mathcal H_A)\otimes\mathcal F(\mathcal H_B)$ 的 Hilbert 空间识别。这里只沿此识别取区域约化，不把跨区域的费米反对易代数误当成两个逐项交换的代数。

**定理 26.1（Slater 态的区域约化谱）。** 令 $C_A=P_A P P_A|_{\mathcal H_A}$，其本征值 $\lambda_j$ 包含重数而且全在 $[0,1]$。区域的约化密度算子在一个合适的占据基上对角，对应每个有效模式的占据概率 $\lambda_j$。其本征值是
$$
              \prod_j \lambda_j^{n_j}(1-\lambda_j)^{1-n_j},
                \qquad n_j\in\{0,1\},
 \tag{26.1}
$$
其中 $\lambda_j=0,1$ 按确定的空或满模式解释。

**证明。** 先在 $V$ 上对角化 $P P_A P$，得规范正交基 $\phi_i$ 和特征值 $s_i\in[0,1]$。因
$$
 \langle P_A\phi_i,P_A\phi_j\rangle=s_j\delta_{ij},\qquad
 \langle P_B\phi_i,P_B\phi_j\rangle=(1-s_j)\delta_{ij},
$$
可以写 $\phi_i=\sqrt{s_i}\,a_i+\sqrt{1-s_i}\,b_i$，在系数非零时分别归一，其中 $a_i\in\mathcal H_A,b_i\in\mathcal H_B$，两族各自正交。不为零的 $s_i$ 正是 $C_A$ 的非零本征值：令 $R=P_A|_V$，则 $R^*R=P P_A P|_V$、$RR^*=C_A$，它们的正谱相同。

将所有 $\phi_i$ 作外积。每个 $0<s_i<1$ 的轨道可选择在 $A$ 或 $B$，系数绝对值分别为 $\sqrt{s_i}$ 与 $\sqrt{1-s_i}$。由于两侧轨道分别正交，不同选择给不同的 $B$ 占据向量，偏迹时交叉项全消失。重排费米算子产生的符号不改变各项权重，$s_i=0,1$ 只在相应区域留下确定占据。补上 $\mathcal H_A$ 中未出现的空模式，就得到 (26.1)。$\square$

这种分解比粒子数有更细的信息：测 $N_A=\sum_j n_j$ 时，要把许多不同占据图案投影到同一个整数之上。其分布当然可以由酉不变的谱算出，例如
$$
 \mathbb E z^{N_A}=\det(I+(z-1)C_A),\qquad
 V_A=\operatorname{Var}N_A=\operatorname{tr}\big(C_A(1-C_A)\big).
 \tag{26.2}
$$
较早章节对固定总数的热混态可以证明某些块计数也等价于独立硬币；那只是一个计数分布结论，并不自动给出该混态整个约化密度算子的谱。这里使用的额外结构是纯 Slater 态的占据投影。

## 26.2　熵把所有分裂程度加起来，不只取第二矩

取自然对数，记 $h(x)=-x\log x-(1-x)\log(1-x)$ 并作端点连续延拓。由 (26.1)，von Neumann 熵和 $\alpha$ 阶 Rényi 熵（$\alpha>0$、$\alpha\ne1$）是
$$
 S_1(A)=\sum_j h(\lambda_j),\qquad
 S_\alpha(A)=\frac{1}{1-\alpha}
                \sum_j\log\big(\lambda_j^\alpha+(1-\lambda_j)^\alpha\big).
 \tag{26.3}
$$
全局状态为纯态，所以这里的约化熵确可用作跨界纠缠熵；若全局有热混合，约化熵一般还包含混合导致的不确定性。

**命题 26.2（计数方差与两种熵的界）。** 对 $V_A$ 如 (26.2)，
$$
 2V_A\le S_2(A)\le4(\log2)V_A,\qquad
 4(\log2)V_A\le S_1(A)\le2V_A\left[1+\log\frac{d_A}{V_A}\right],
 \tag{26.4}
$$
其中 $d_A=\dim\mathcal H_A$，当 $V_A=0$ 时两种熵均为零，右端取连续值零。

**证明。** 令单模式 $v=x(1-x)\in[0,1/4]$。二阶熵是 $-\log(1-2v)$，其正切下界为 $2v$，在 $0,1/4$ 的割线给 $4(\log2)v$ 上界。对 $h$，写 $z=1-2x$，积分几何级数给
$$
 h(x)=\log 2-\sum_{n\ge1}\frac{z^{2n}}{2n(2n-1)}.
$$
系数和等于 $\log 2$（令 $z\to1$），且 $z^{2n}\le z^2$，故 $h(x)\ge(\log 2)(1-z^2)=4(\log2)v$。上界用 $m=\min(x,1-x)$。因 $-(1-m)\log(1-m)\le m$，有 $h(x)\le m(1+\log(1/m))$。对 $0<m\le1/2$，$v\le m\le2v$，所以这不超过 $2v(1+\log(1/v))$。把各 $v_j$ 相加，再用 $v\mapsto-v\log v$ 的凹性，即得 $S_1$ 的上界。$\square$

因此数方差通常可以证明熵不会太小。但同样的总均值和方差可以来自不同的谱分布，计数的二阶信息不会自动给出熵的精确值。下一章改用整条计数特征函数来保留足够的信息。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　一粒子到底算不算纠缠。** 一个占据轨道为 $\sqrt p\,a+\sqrt{1-p}\,b$，其中 $a,b$ 分属两个区域且已归一。写出两区约化谱、$V_A$、$S_1$ 与 $S_2$，并分别检查 $p=0,1/2,1$。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　换一个占据轨道的基会改变结果吗。** 设 $a_i,b_i$ 分别为两区的正交轨道，先取 $u_1=(a_1+b_1)/\sqrt2$、$u_2=(\sqrt3\,a_2+b_2)/2$。改用 $(u_1+u_2)/\sqrt2,(u_1-u_2)/\sqrt2$ 填充。求 $C_A$ 的谱、计数方差与 $S_1$。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　哪种模式达到二阶熵的界。** 检查 (26.4) 的二阶熵上、下界在单模式何时达到，解释为什么在 $v$ 很小时 $S_2/v$ 接近 $2$。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　知道均值方差还不够。** 比较谱 $(1/2,1/2,0,1)$ 与 $(p,1-p,p,1-p)$，其中 $p=(1-1/\sqrt2)/2$。验证它们的区域计数均值和方差相同，但 von Neumann 熵不同。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　方差能不能直接看成跨越边界的量。** 从 $P^2=P$ 将 $V_A$ 写成 $P$ 的非对角块的平方 Hilbert–Schmidt 范数，并给出纯 Slater 态的约化熵为零的等价条件。

</div>

[查看习题解答](SOLUTIONS.md#第二十六章)
