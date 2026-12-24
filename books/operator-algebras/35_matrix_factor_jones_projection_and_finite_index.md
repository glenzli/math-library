# 第三十五章　矩阵因子的基本构造：把条件期望当作投影

在大矩阵代数里把一个张量因子取平均，结果仍落回原来的小代数。换到所有矩阵组成的迹内积空间上，同一个平均变成了一个正交投影。现在允许将左乘矩阵和这个投影相乘，会得到多大的新代数？算清这个例子既能看到为何 Jones 指数是重数的平方，也能分清它与“每个正矩阵被平均后至少保留多少”的常数并不是一回事。

## 35.1 全矩阵因子的包含只有一种重数

记 $M_d=M_d(\mathbb C)$，$\tau_d(A)=d^{-1}\operatorname{Tr}A$。若 $M_d$ 单位保持地嵌入 $M_D$，则 $D=dr$，经酉换基可写成
$$
 N=M_d\otimes I_r\ \subseteq\ M=M_d\otimes M_r.
 \tag{35.1}
$$
事实上，$M_d$ 的矩阵单位 $E_{ij}$ 的像将各对角投影的像空间两两等距识别。选定第一块的一组正交基，再用 $E_{i1}$ 搬到第 $i$ 块，就得到使原包含变成 $A\mapsto A\otimes I_r$ 的一组正交基；$r$ 是共同的块维数。

在 (35.1) 中记 $\tau_M=\tau_d\otimes\tau_r$。第九章的保迹条件期望在此为
$$
 E_N(A\otimes B)=\tau_r(B)\,A\otimes I_r .
$$
将 $M$ 看作 Hilbert 空间 $H=L^2(M,\tau_M)$，即取内积 $\langle x,y\rangle=\tau_M(x^*y)$，第二槽线性；$E_N$ 是到子空间 $L^2(N,\tau_M|_N)$ 的正交投影，记为 $e_N$。记 $L_x$ 为 $x$ 的左乘算子。对任意 $z\in M$，$E_N(z)\in N$，从 $E_N(xn)=E_N(x)n$（$n\in N$）得
$$
 e_N L_x e_N=L_{E_N(x)}e_N.
 \tag{35.2}
$$
这是投影夹住任意一个矩阵的规则。取 $x\in N$ 时，左乘还与 $e_N$ 交换。

## 35.2 用夹心算子挑出秩一元

**定理 35.1（有限矩阵的基本构造）。** 记 $H_r=L^2(M_r,\tau_r)$。在 $H$ 上由所有 $L_x$ 及 $e_N$ 生成的带单位星代数 $M_1$ 恰为
$$
 M_1=L(M_d)\otimes B(H_r)\cong M_d\otimes M_{r^2}.
 \tag{35.3}
$$
写 $\tau_1$ 为 $M_1$ 的归一化矩阵迹，则对任意 $x,y\in M$，
$$
 \tau_1(L_x e_N L_y)=r^{-2}\tau_M(yx),\qquad
 \tau_1(e_N)=r^{-2}.
 \tag{35.4}
$$
这里基本构造的迹指数定义为 $\tau_1(e_N)^{-1}=r^2$。对应的无限维子因子概念可追溯到 Jones 的论文 [Index for subfactors](https://link.springer.com/article/10.1007/BF01389127)；本章只计算有限全矩阵的情形。

**证明。** 在 $H=L^2(M_d,\tau_d)\otimes H_r$ 下，$e_N=I\otimes P$，其中 $P$ 是到单位向量 $I_r\in H_r$ 的秩一投影。定义 $\Theta_{u,v}(z)=u\langle v,z\rangle$。从 $P(w)=I_r\tau_r(w)$ 直接得到
$$
 L_{A\otimes B}e_N L_{C\otimes T}
   =L_{AC}\otimes\Theta_{B,T^*}.
 \tag{35.5}
$$
所有生成元落在 (35.3) 的右侧，而取 $C=I_d$ 并遍历 $A,B,T$，式 (35.5) 张成右侧，故两边相同。$H_r$ 的维数是 $r^2$，普通迹满足 $\operatorname{Tr}_{H_r}\Theta_{B,T^*}=\langle T^*,B\rangle=\tau_r(TB)$。又 $L(M_d)$ 的归一化代数迹是 $\tau_d$；故 (35.5) 的归一化迹为 $r^{-2}\tau_d(AC)\tau_r(TB)$。由线性与迹的循环性得 (35.4)。

另一个核对是用矩阵单位给出有限重建。令 $u_{ij}=I_d\otimes\sqrt r\,E_{ij}$，则 $\sqrt r\,E_{ij}$ 是 $H_r$ 的正交单位基。所以对每个 $x\in M$，
$$
 \sum_{i,j}u_{ij}E_N(u_{ij}^*x)=x,\qquad
 \sum_{i,j}L_{u_{ij}}e_N L_{u_{ij}^*}=I_H,\qquad
 \sum_{i,j}u_{ij}u_{ij}^*=r^2 I_M .
 \tag{35.6}
$$
第一式是逐个展开末因子的矩阵，第二式改写成左乘算子作用；第三式中每个 $i$ 的 $r$ 个项各贡献 $rI_d\otimes E_{ii}$。取第二式的迹也得 $1=r^2\tau_1(e_N)$。

## 35.3 逐个正元比较时会得到另一种指数

**命题 35.2（正元下界的最优值）。** 当 $X$ 遍历 $M$ 的正半定矩阵，满足 $E_N(X)\ge cX$ 的最大常数为
$$
 c_{\rm max}=\frac1{r\min(d,r)} .
 \tag{35.7}
$$
其倒数称为该期望的 Pimsner–Popa 指数；该类下界的历史出处见 [Entropy and index for subfactors](https://www.numdam.org/item/ASENS_1986_4_19_1_57_0/)。有限型情形中，$d<r$ 时它严格小于基本构造的迹指数。

**证明。** 正矩阵是带非负系数的秩一投影之和，因此只需判断 $X=vv^*$，其中 $v$ 是 $\mathbb C^d\otimes\mathbb C^r$ 的单位向量。将 $v$ 的系数矩阵做奇异值分解，得
$$
 v=\sum_{j=1}^{s}\lambda_j a_j\otimes b_j,\qquad
 R=\sum_{j=1}^{s}\lambda_j^2a_ja_j^*,\qquad
 E_N(vv^*)=A=\frac{1}{r}R\otimes I_r ,
$$
其中 $\lambda_j>0$，两组向量各自正交归一，$s\le\min(d,r)$。$v$ 落在 $A$ 的支撑上；在该支撑上由 $A^{-1/2}$ 作合同变换，条件 $A\ge cvv^*$ 等价于 $I\ge cww^*$，其中 $w=A^{-1/2}v$。每个非零 $\lambda_j$ 被对应的 $\lambda_j/\sqrt r$ 约掉，故 $\|w\|^2=rs$。这恰要求 $c\le 1/(rs)$。任取最大可用的 $s=\min(d,r)$ 即能达到最坏界；对每个正元将秩一界相加，说明这个界也充分。

同一个包含因而有两个不同的问题：重建所有矩阵时需要多少个独立末因子坐标，以及单个正矩阵能怎样跨两因子关联。只有当第一因子足够大，后一个问题才能让全部 $r$ 个坐标一同达到边界。

## 35.4 习题

<div data-mb-exercise="ch35-ex01">

**35.1** 对任意单位保持包含 $M_3\subset M_{12}$，在酉同构意义下求 $M_1$、$\tau_1(e_N)$ 和迹指数。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2** 设 $r\ge2$ 且 $A\in M_d$。直接在置于迹内积的矩阵空间中比较 $e_N L_{A\otimes E_{12}}e_N$ 与 $e_N L_{A\otimes E_{11}}e_N$。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3** 取 $d=1,r=2$，记 $f_{ij}=\sqrt2 E_{ij}$。识别 $T=L_{f_{12}}e_N L_{f_{21}}$ 的像、核与归一化迹。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4** 取 $r=2$。用二阶 Pauli 矩阵 $X=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$、$Y=\left(\begin{smallmatrix}0&-i\\i&0\end{smallmatrix}\right)$、$Z=\operatorname{diag}(1,-1)$ 和 $I_2$ 给出与 (35.6) 等价的正交重建，解释为何这四项的 $\sum u u^*$ 不变。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5** 比较 $d=1,r=3$ 与 $d=2,r=3$ 的两种指数；在第二个情形写出一个使增大 (35.7) 中常数立即失败的秩一投影。

</div>

[查看习题解答](SOLUTIONS.md#第三十五章)
