# 第二十二章　只在一个因子上转置，能看出哪些纠缠

两个系统放在一起，一个联合状态可以来自各自独立制备，也可以先抽取一个经典标签、按标签分别制备，再把标签丢掉。若连这种混合解释都做不到，才称为纠缠。判断一个大矩阵能否这样拆开，不能只看两边各自的状态。本章故意对联合矩阵的一半指标作转置，得到一个不一定能充当状态的矩阵。乘积与乘积的混合始终通过它的正性检查；对纯态，我们能借助 Schmidt 分解把每一个可能的负本征值都算出来，因而对纯态得出确切判定。

## 22.1　整体转置保正，部分转置未必保正

令两个有限维复 Hilbert 空间为 $\mathcal H_A,\mathcal H_B$。在两边选取正交基，记 $\rho$ 为联合密度矩阵，即 Hermitian、正半定、迹为一的矩阵。若
$$
          \rho=\sum_\ell t_\ell\,\alpha_\ell\otimes\beta_\ell,
  \qquad t_\ell\ge0,\quad \sum_\ell t_\ell=1
$$
且局部矩阵 $\alpha_\ell,\beta_\ell$ 都是密度矩阵，称为可分态；这比要求单个乘积宽松。对第二因子作部分转置，规定
$$
       (|i\rangle\langle k|\otimes|j\rangle\langle l|)^{T_B}
            =|i\rangle\langle k|\otimes|l\rangle\langle j|
 \tag{22.1}
$$
并作复线性延拓。它保持 Hermitian 性和迹。若 $\rho$ 可分，每项变为 $\alpha_\ell\otimes\beta_\ell^{\mathsf T}$，仍正半定，因为整体转置保持矩阵本征值。因此 $\rho^{T_B}$ 非正半定足以判定纠缠。本章不把这一充分的纠缠证据直接反过来用于任意混态。

转置的坐标表达依赖基底，判断的结果却不依赖局部正交基。事实上对于局部酉矩阵 $U,V$，
$$
 [ (U\otimes V)\rho(U\otimes V)^*]^{T_B}
       =(U\otimes\bar V)\rho^{T_B}(U\otimes\bar V)^* .
 \tag{22.2}
$$
在每个简单张量上，这是第二块 $(V B V^*)^{\mathsf T}=\bar V B^{\mathsf T}V^{\mathsf T}$ 的顺序倒转；线性延拓至全体矩阵即得。因此部分转置的谱是局部酉不变量，即使矩阵元素因此改变。

## 22.2　纯态的负本征值来自两两交换的二维块

**定理 22.1（纯态的部分转置谱）。** 令 $|\psi\rangle$ 的非零 Schmidt 系数为 $s_1,\ldots,s_r>0$，$\sum_i s_i^2=1$（参见第五章）。则 $\rho=|\psi\rangle\langle\psi|$ 的部分转置的非零本征值为
$$
          s_i^2\ (1\le i\le r),\qquad
          s_i s_j,\ -s_i s_j\ (i<j).
 \tag{22.3}
$$
其余本征值均为零。故对纯态，部分转置正半定当且仅当它是乘积态。

**证明。** 可由 (22.2) 换到 Schmidt 基，写 $|\psi\rangle=\sum_i s_i|i\rangle\otimes|i\rangle$。展开再按 (22.1) 转置，
$$
        \rho^{T_B}=\sum_{i,j=1}^r s_i s_j |ij\rangle\langle ji|.
$$
它保留每条 $|ii\rangle$ 直线，本征值 $s_i^2$；在 $\operatorname{span}(|ij\rangle,|ji\rangle)$ 上则互换两向量、乘 $s_i s_j$，对称向量与反对称向量给正负两个值。其余基向量被送到零。若 $r\ge2$，必有负本征值；若 $r=1$，原态本身是乘积，证毕。$\square$

把 Hermitian 矩阵负本征值绝对值之和作为一个数：
$$
 \mathcal N(\rho)=\tfrac12(\|\rho^{T_B}\|_1-1),\qquad
        \|M\|_1=\operatorname{tr}\sqrt{M^*M}.
$$
这里利用了 $\operatorname{tr}\rho^{T_B}=1$。按 (22.3)，纯态给
$$
        \mathcal N(|\psi\rangle\langle\psi|)
         =\sum_{i<j}s_i s_j
         =\tfrac12\left[\left(\sum_i s_i\right)^2-1\right].
 \tag{22.4}
$$
例如两位的 $(|00\rangle+|11\rangle)/\sqrt2$ 有三个 $1/2$、一个 $-1/2$，所以读数为 $1/2$；纯乘积读数为零。这个数只检测这里的负谱，不由此定义状态之间的距离。

## 习题

<div data-mb-exercise="ch22-ex01">

**22.1　乘积态为什么不会误报。** 若局部矩阵的本征值为 $\{a_i\}$ 和 $\{b_j\}$，求 $\alpha\otimes\beta$ 部分转置后的本征值，说明它仍是一个密度矩阵。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2　两系数的不等权纯态。** 令 $|\psi\rangle=\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle$，$0\le p\le1$。写出部分转置谱和 $\mathcal N$，求使它最大的 $p$。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3　固定 Schmidt 秩，最大读数是多少。** 对秩为 $r$ 的归一化纯态，用 (22.4) 求 $\mathcal N$ 的最大值，并写出等号条件。

</div>

<div data-mb-exercise="ch22-ex04">

**22.4　相位改动不应改变判定。** 在 22.2 题中给 $|11\rangle$ 项乘 $e^{i\theta}$，直接参数化反对角二维块，再对照 (22.2) 说明谱为何不变。

</div>

<div data-mb-exercise="ch22-ex05">

**22.5　两份纠缠纯态混合，也可能得到可分态。** 取 $(|00\rangle\pm|11\rangle)/\sqrt2$ 两个纯态的各半混合。写出混合态，判断可分性，并比较混合前后的 $\mathcal N$。

</div>

[查看本章题解](SOLUTIONS.md#第二十二章)
