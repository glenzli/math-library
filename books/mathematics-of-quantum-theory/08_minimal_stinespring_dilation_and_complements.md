# 第八章　实现同一个通道，最少需要多大的环境

第七章已经把一个量子通道写成「等距嵌入，再丢掉环境」。同一个通道却可能有许多套 Kraus 算符：拆成更多项也可以，混合原有各项还可以。这些不同写法究竟代表不同的最小环境，还是同一件事换了基？我们从 Choi 矩阵读出环境最小维数，再比较保留系统和保留环境这两个边缘输出。

## 8.1 最小维数是一项矩阵秩

设 $\Phi:M_n\to M_m$ 完全正且保迹。把第七章的表示写成
$$
\Phi(A)=\operatorname{tr}_{\mathcal E}(W A W^\dagger),
\qquad W^\dagger W=I_n,\quad
W:\mathbb C^n\to\mathbb C^m\otimes\mathcal E .
\tag{8.1}
$$
称它为通道的等距扩张，$\mathcal E$ 为环境空间。这里谈的是这种**纯等距表示**所需的维数，不是说每个实现通道的真实环境都必须保持纯态或具有相同维数。

**命题 8.1（最小环境维数）。** 在 (8.1) 中 $\dim\mathcal E$ 的最小值是 $\operatorname{rank}C_\Phi$。

**证明。** 任意给定扩张，在环境选正交基 $(f_j)$，把 $W$ 展成分量 $K_j=(I_m\otimes\langle f_j|)W$。取环境偏迹得到 $\Phi(A)=\sum_jK_jAK_j^\dagger$，所以第七章的秩下界给出 $\operatorname{rank}C_\Phi\le\dim\mathcal E$。反过来，从 Choi 谱分解取恰好该秩数目的 Kraus 算符，它们由保迹性满足 $\sum_jK_j^\dagger K_j=I_n$，按第七章将它们堆入同一环境即可达到下界。

最小维数测量的是独立的联合方向数，不等于随意给出的 Kraus 写法中矩阵的总数。比如两个非零振幅若只代表同一矩阵的不同倍数，可以合并为一项。

## 8.2 最小实现只差环境里的基变换

**定理 8.2（扩张之间的等距关系）。** 若 $W_1,W_2$ 实现同一通道，且 $W_1$ 的环境 $\mathcal E_1$ 最小，则存在等距映射 $U:\mathcal E_1\to\mathcal E_2$，使
$$
W_2=(I_m\otimes U)W_1.
\tag{8.2}
$$
若 $W_2$ 的环境也最小，则 $U$ 是幺正的，并由该等式唯一确定。

**证明。** 对输入、输出的正交基 $e_a,g_i$，将 $W e_a$ 展开为 $\sum_i g_i\otimes h_{ia}$。偏迹公式告诉我们，
$$
\langle h_{jb},h_{ia}\rangle
=\langle g_i,\Phi(|e_a\rangle\langle e_b|)g_j\rangle .
$$
因此两份环境向量列的 Gram 矩阵完全相同。给定线性组合 $\sum_{ia}c_{ia}h^{(1)}_{ia}$，把它送到第二份的同系数组合：由 Gram 矩阵相同，范数相同，零组合也得到零组合，所以这是良定义的等距线性映射。若第一份环境中这些向量没有张满，就能把环境缩到它们的张成空间而仍满足 (8.1)，与最小性矛盾。因而该映射定义在 $\mathcal E_1$ 全部，由基展开立刻得到 (8.2)。两份都最小时，第二份向量也张满环境，等距映射是满射。第一份张满还说明此映射唯一。

这个论证不用先猜一套特殊的 Kraus 规范。只要原通道相同，全部 Gram 内积已经固定；可自由变化的是把那些环境向量放在哪一组坐标上。

## 8.3 保留另一个边缘会得到什么

**定义 8.3（互补通道）。** 给定 (8.1) 的等距扩张，改为把输出系统取偏迹，定义
$$
\Phi^{\rm c}(A)=\operatorname{tr}_{\mathbb C^m}(W A W^\dagger).
\tag{8.3}
$$
它同样完全正、保迹；在环境基中第 $(i,j)$ 项为 $\operatorname{tr}(K_i A K_j^\dagger)$。由 (8.2)，如果更换最小扩张，互补输出只被环境上的幺正矩阵共轭；若改用更大的环境，原输出经等距嵌入，谱只可能多出零。

**命题 8.4（纯输入给两份相同的非零谱）。** 给定单位向量 $\psi$，$\Phi(|\psi\rangle\langle\psi|)$ 与 $\Phi^{\rm c}(|\psi\rangle\langle\psi|)$ 的非零特征值按重数相同。

**证明。** 由于 $W$ 等距，$W\psi$ 是归一化的联合纯态。按第五章的 Schmidt 分解，写为 $\sum_j\sqrt{\lambda_j}\,u_j\otimes v_j$，两列向量都正交归一。对任一边取偏迹，交叉项由另一列的正交性消去，保留的权重正是同一组 $\lambda_j>0$。纯输入的假设不可删去：取恒等通道的最小环境，系统可以输出混合态，环境却仍只有一维。

**例题 8.5（擦掉相位，但两边各自留下可读的边缘）。** 令 $W|0\rangle=|0\rangle\otimes|0\rangle$、$W|1\rangle=|1\rangle\otimes|1\rangle$。对含非零非对角元的输入，两个边缘都只留下原来的对角元；相位没有变成某个边缘的非对角元，而在总态的 $|00\rangle\langle11|$ 与共轭项上。分别看两个边缘，不能恢复全部联合矩阵。

有限等距扩张来自一般表示定理；原始文献为 [Stinespring](https://doi.org/10.1090/S0002-9939-1955-0069403-4)。本章所需唯一性只用有限维内积与偏迹，不依赖无限维表示。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在二维取 $K_0=\sqrt p I$、$K_1=\sqrt{1-p}Z$，$Z=\operatorname{diag}(1,-1)$，$0<p<1$。将 Kraus 算符改为 $B_0=(K_0+K_1)/\sqrt2$、$B_1=(K_0-K_1)/\sqrt2$。两组是否是最小表示？比较两份扩张和环境输出。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 把复合空间 $\mathcal H_A\otimes\mathcal H_B$ 上的状态送到 $\mathcal H_A$ 的偏迹。求最小环境维数，给出一个能看出互补通道的等距扩张。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 对通道 $\Phi(A)=\operatorname{tr}(A)\rho$，其中输入维数为 $n$、固定状态 $\rho$ 的秩为 $r$，求最小环境维数。给出一个达到最小维数的扩张，写出它的环境输出。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 对例题 7.4 的弛豫通道取 $0<p<1$。求其互补通道的矩阵，对纯输入 $\alpha|0\rangle+\beta|1\rangle$ 确认系统与环境输出行列式相同。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 若两个通道的最小环境维数是 $r_1,r_2$，求它们在两个系统上独立作用，即张量积通道的最小环境维数。用 Choi 秩证明不能再少。

</div>
