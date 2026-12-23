# 第十三章　无损 Jones 混合的带符号四面体

一片理想波片不会让偏振球变小，但探测器若把许多来不及分开的波片状态非相干地平均起来，球就可能被压成椭球。只测三个主轴长度还不够：两个椭球外形完全相同的作用，一个可以由轮换波片得到，另一个却不能，差别在于主轴端点的取向。本章用两组无损基准旋转把一般作用化为三项带符号的伸缩，再精确算出实现它所需的四种轮换权重。

## 13.1 旋转输入和旋转输出不是同一件事

沿用[第九章](09_su2_sphere_rotations_and_synthesis.md)的 Pauli 矩阵 $\sigma_1,\sigma_2,\sigma_3$，记 $\sigma_0=I$。把相干矩阵写成 $J=(S_0I+\sum_j S_j\sigma_j)/2$。本章只考虑 Hermitian 上的实线性作用 $\Phi$，满足强度恒等和 $\Phi(I)=I$：前一条保持 $S_0$，后一条不使原本无偏振的输入获得偏振。在这些条件下，它对 $\boldsymbol S=(S_1,S_2,S_3)$ 作用为一个实矩阵 $T$，无从 $S_0$ 到 $\boldsymbol S$ 的偏移。

**命题 13.1（可由波片承担的对角化）。** 任意实 $3\times3$ 矩阵可写成
$$
T=R_{\rm out}\,\operatorname{diag}(\lambda_1,\lambda_2,\lambda_3)\,R_{\rm in},
\qquad R_{\rm in},R_{\rm out}\in SO(3).
$$
对角元的绝对值为奇异值，但不要求都为正。这样的两端旋转可由固定无损 Jones 器件实现，而且不改变中间非相干 Jones 混合能否实现、也不改变其最少分支数。

**证明。** 通常的实奇异值分解给 $T=O_{\rm out}\Sigma O_{\rm in}^{\mathsf T}$。分别在 $O_{\rm out}$ 的右边和 $O_{\rm in}^{\mathsf T}$ 的左边加入对角符号矩阵，使外侧矩阵行列式为正一；把这两次符号改动移入对角矩阵，即得表示。第九章的旋转提升给两端无损器件。若中段用矩阵 $K_j$ 非相干混合，前后各固定一个幺正器件，就把每一分支改为 $U_{\rm out}K_j U_{\rm in}$；若给定的是全段的分支，复合两端的逆可反向恢复。两向都不增加分支数，且若分支原本是无损器件乘权重平方根，改动后仍是如此。

## 13.2 四个顶点与四个权重

对角段满足 $\Phi(\sigma_j)=\lambda_j\sigma_j$、$\Phi(I)=I$。恒等器件对应 $\boldsymbol\lambda=(1,1,1)$；以 $\sigma_j$ 共轭对应绕第 $j$ 轴转半圈，保留该轴、翻转另外两轴。

**定理 13.2（无损混合的精确判据）。** 对角段能由非相干 Jones 分支实现，当且仅当以下四个数非负：
$$
p_0=\frac{1+\lambda_1+\lambda_2+\lambda_3}{4},\qquad
p_j=\frac{1+\lambda_j-\sum_{k\ne j}\lambda_k}{4}\quad(1\le j\le3).
$$
这四个数之和为一；此时直接用 $I$ 和三个 $\sigma_j$ 作无损器件，按 $p_j$ 加权即可。最少分支数是严格正的 $p_j$ 的个数。因此满足本章两条强度和无偏振条件的任意可实现作用，也可用最多四支无损 Jones 器件的混合实现。

**证明。** 对任意实 $\lambda_j$，四个系数由代数反解满足 $p_0+p_j-\sum_{k\ne j,\,k\ge1}p_k=\lambda_j$。故在 $I,\sigma_1,\sigma_2,\sigma_3$ 这个基上，$\Phi$ 与有符号的线性组合 $\sum_{j=0}^3p_j\,\sigma_j(\,\cdot\,)\sigma_j^\dagger$ 完全相同。若 $p_j\ge0$，它已经是所求混合。反之，由[第十一章](11_jones_mixture_covariance_and_branch_rank.md)的构造，其 $4\times4$ 协方差为
$$
C_\Phi=\sum_{j=0}^3 p_j v(\sigma_j)v(\sigma_j)^\dagger,
$$
其中 $v$ 按列堆叠。因为 $\operatorname{tr}(\sigma_i^\dagger\sigma_j)=2\delta_{ij}$，四个 $v(\sigma_j)/\sqrt2$ 构成正交归一基，协方差的特征值正是 $2p_j$。非相干 Jones 混合要求这个矩阵半正定，最少分支数等于其秩，得到必要性和最少分支数。再用命题 13.1 回到一般情形。

这四个非负权重就是四面体的重心坐标。逐点通过 Stokes 球检验只得到 $|\lambda_j|\le1$，范围为一个立方体，远不能代替四面体判据。比如 $(1/2,1/2,1/2)$ 给 $p_0=5/8$、$p_1=p_2=p_3=1/8$；只把第三项改成 $-1/2$ 则 $p_3=-1/8$。两者所得椭球形状相同，却不是同一个物理作用。带符号主轴的更多背景见 [Ruskai、Szarek 与 Werner 对二阶矩阵作用的分类](https://arxiv.org/abs/quant-ph/0101003)。

## 习题

<div data-mb-exercise="ch13-ex01">

**习题 13.1。** 各向同性作用 $T=\lambda I_3$ 可实现的全部 $\lambda$ 是什么？在两个端点及 $\lambda=0$ 时各需几个非相干 Jones 分支？

</div>

<div data-mb-exercise="ch13-ex02">

**习题 13.2。** 求 $(\lambda_1,\lambda_2,\lambda_3)=(1/2,1/4,-1/4)$ 的四个权重和最少分支数。若前后任意加上固定无损器件，分支数是否可能减少？

</div>

<div data-mb-exercise="ch13-ex03">

**习题 13.3。** 说明 $(9/10,9/10,0)$ 虽把每个偏振球内点送回球内，却不能由非相干 Jones 分支实现；给出协方差的一个负特征值。

</div>

<div data-mb-exercise="ch13-ex04">

**习题 13.4。** 证明四面体判据也可写为 $1+\lambda_3\ge|\lambda_1+\lambda_2|$、$1-\lambda_3\ge|\lambda_1-\lambda_2|$。把这个式子用于 $\lambda_1=\lambda_2=a\ge0$，写出允许的 $\lambda_3$ 区间。

</div>

<div data-mb-exercise="ch13-ex05">

**习题 13.5。** 在本章的强度与无偏振前提下，证明只需一个 Jones 分支当且仅当 $T$ 是三维保向旋转。说明这不仅给出三条奇异值的条件。

</div>
