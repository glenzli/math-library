# 第二十四章　紧辛群的共轭配对与正弦行列式

特殊正交群的转角可以成对翻转；前两章看到，奇维固定轴和偶维整体定向会留下不同的谱密度。现在将实正交条件换成四元数意义下的酉条件：特征值还是共轭成对，但反向的操作由一个平方为负恒等的反线性映射完成，不再受偶数次反向的限制。另一方面，同一对共轭特征空间内部也多了旋转方向，在积分中产生新的端点因子。

## 24.1 由酉特征向量组成四元数基

本章将秩为 $n\ge1$ 的紧辛群记为 $\mathrm{Sp}(n)$；其复矩阵大小为 $2n$，不是 $n$。它由复酉矩阵中与反线性映射 $\mathcal J$ 交换的那些组成，其中
$$
 \mathcal J(z,w)=(-\bar w,\bar z),\qquad z,w\in\mathbb C^n .
$$
记 $\langle v,w\rangle=v^\dagger w$ 为 Hermitian 内积，$\dagger$ 表示共轭转置。显然 $\mathcal J^2=-I$，且 $\langle\mathcal Jv,\mathcal Jw\rangle=\overline{\langle v,w\rangle}$。这个条件也常用普通矩阵 $J=\left(\begin{smallmatrix}0&-I\\I&0\end{smallmatrix}\right)$ 写为 $UJ=J\bar U$。它描述的是紧矩阵群，而非保持实辛形式的非紧群 $\mathrm{Sp}(2n,\mathbb R)$。

**命题 24.1（配对谱与有序环面）。** 每个 $U\in\mathrm{Sp}(n)$ 都在群内共轭于
$$
 t(\theta)=\operatorname{diag}(e^{\mathrm i\theta_1},\ldots,e^{\mathrm i\theta_n},
             e^{-\mathrm i\theta_1},\ldots,e^{-\mathrm i\theta_n}),
 \qquad 0\le\theta_1\le\cdots\le\theta_n\le\pi .
 \tag{24.1}
$$
若 $0<\theta_1<\cdots<\theta_n<\pi$，则中心化子恰为由 (24.1) 中任意角组成的对角环面 $T$。

**证明。** 由酉谱分解，非实特征值的空间彼此正交；交换条件把特征值 $\lambda$ 的空间通过 $\mathcal J$ 送到 $\bar\lambda$ 的空间。若 $\lambda=\pm1$，相应空间在 $\mathcal J$ 下保持。任何向量 $v$ 都与 $\mathcal Jv$ 正交：将反酉内积公式用于 $v,\mathcal Jv$，一边为 $\langle\mathcal Jv,-v\rangle$，另一边为 $\overline{\langle v,\mathcal Jv\rangle}$，故两者为零。选单位向量配成一对后，其正交补仍在 $\mathcal J$ 下保持，可继续选取。因此在所有实特征空间内也能成对选取正交基。

取每对的第一个向量为 $v_j$，可选择其特征值位于闭上半圆；另一向量取 $\mathcal Jv_j$。由列 $(v_1,\dots,v_n,\mathcal Jv_1,\dots,\mathcal Jv_n)$ 构成的酉矩阵 $Q$ 与 $\mathcal J$ 交换，因为在标准基上也正是这样成对作用。于是 $Q^{-1}UQ=t(\theta)$，并可按角度排列。一般位置所有 $2n$ 个复特征值互异，交换于 $t(\theta)$ 的酉矩阵只能是每个方向乘相位，又因与 $\mathcal J$ 交换，后半相位必须共轭于前半，故为 $T$。

群连通也从此得到：用同一个 $Q$，将各 $\theta_j$ 连续缩到零，便把任一 $U$ 连到恒等。在每对正交基中用 $(\mathcal Jv_j,-v_j)$ 替代 $(v_j,\mathcal Jv_j)$ 是群内的操作，且只反转这一对的角。因此不像上一章的偶维特殊正交群，这里的角没有额外的整体定向分支。

## 24.2 同一对共轭方向内部也有 Jacobian 因子

在单位元处求导，并反过来通过矩阵指数验证，Lie 代数恰由以下矩阵组成：
$$
 X=\begin{pmatrix}A&B\\-\bar B&\bar A\end{pmatrix},
 \qquad A^\dagger=-A,\qquad B^\mathsf T=B .
$$
其中 $A$ 有 $n^2$ 个实参数，复对称 $B$ 有 $n(n+1)$ 个实参数，故群维数为 $n(2n+1)$。给它双不变度量，单位元内积可取 $\tfrac12\operatorname{Re}\operatorname{tr}(X^\dagger Y)$。归一化体积就是 Haar 概率。

**命题 24.2（共轭方向的体积因子）。** 在有序一般位置的角图上，Haar 体积相对于群商 $\mathrm{Sp}(n)/T$ 的体积与角度 Lebesgue 测度的 Jacobian，除掉与角无关的恒定因子，为
$$
 W(\theta)=\prod_{a<b}|1-e^{\mathrm i(\theta_a-\theta_b)}|^2
              |1-e^{\mathrm i(\theta_a+\theta_b)}|^2
           \prod_a|1-e^{2\mathrm i\theta_a}|^2 .
 \tag{24.2}
$$

**证明。** 共轭参数映射 $([Q],\theta)\mapsto Qt(\theta)Q^{-1}$ 在有序一般位置上是双射，由命题 24.1；在单位代表处，沿商方向 $X$ 的导数右平移回单位元，等于 $X-\operatorname{Ad}_{t(\theta)}X$。角度方向为对角切空间，与这些商方向正交。利用前面的分块表示，共轭对 $A_{ab}$（$a<b$，另一条目由斜 Hermitian 条件决定）的复参数乘 $e^{\mathrm i(\theta_a-\theta_b)}$，对 $B_{ab}$（$a<b$，另一条目由对称性决定）的复参数乘 $e^{\mathrm i(\theta_a+\theta_b)}$，对 $B_{aa}$ 乘 $e^{2\mathrm i\theta_a}$。除了 $A$ 的纯虚对角方向，正好分出这么多独立的实二维旋转平面，它们的代表元可按上述内积归一化。每个平面上的恒等减旋转的行列式为 $|1-e^{\mathrm i\varphi}|^2$，乘起来就是 (24.2)。角方向的 Jacobian 恒定，其他代表点又由等距共轭得到，所以没有遗漏依赖角度的因素。

一般位置中 (24.2) 处处非零，因而参数映射局部可逆，结合双射便可换元。未覆盖的一般位置之外的谱，只需在角域边界或角度相等的低维片上参数化；命题 24.1 保证它们仍都在这组共轭参数的像中。群商与这些低维片的乘积维数小于群，其光滑像在群体积下为零（可用低维 Lipschitz 坐标块覆盖）。因此不影响积分。

## 24.3 用正弦的正交性归一化，而不是另猜常数

角度配对因子的乘积满足
$$
 |1-e^{\mathrm i(a-b)}|^2|1-e^{\mathrm i(a+b)}|^2=4(\cos a-\cos b)^2,\qquad
 |1-e^{2\mathrm i a}|^2=4\sin^2 a .
$$
所以角密度正比于余弦 Vandermonde 的平方乘全部 $\sin^2\theta_a$。为了求出常数，不必再积一次多元多项式。

**定理 24.3（紧辛群的 Weyl 概率密度）。** 对 Haar 随机 $U$，若为 (24.1) 的 $n$ 个上半圆角另取均匀随机的标号（使联合律对称），它们在 $[0,\pi]^n$ 的联合概率密度为
$$
 p_n(\theta_1,\dots,\theta_n)
   =\frac1{n!}\left(\frac2\pi\right)^n
      \left(\det[\sin(b\theta_a)]_{a,b=1}^n\right)^2.
 \tag{24.3}
$$
特别地，任何共轭不变的可积函数都能按此联合密度计算其期望。

**证明。** $\sin(b\theta)=\sin\theta\,U_{b-1}(\cos\theta)$，其中 $U_0(x)=1,U_1(x)=2x$，递推 $U_{r+1}(x)=2xU_r(x)-U_{r-1}(x)$ 来自正弦加减公式。这些多项式的最高项系数分别为 $2^{b-1}$。抽出行因子 $\sin\theta_a$，再逐列去掉低次项，得行列式等于
$$
 2^{n(n-1)/2}\prod_a\sin\theta_a
       \prod_{a<b}(\cos\theta_b-\cos\theta_a).
$$
平方后正比于 (24.2)，故只需归一化。平方行列式按两份置换展开，逐角积分用 $\int_0^\pi\sin(jx)\sin(kx)\,dx=(\pi/2)\delta_{jk}$；两份置换只有逐项相同时才留下积分。共 $n!$ 项，每项 $(\pi/2)^n$。这给 (24.3) 的常数。与有序角图的密度相比，这个对称随机标号的密度已除以 $n!$，不能再多除一次。关于随机紧矩阵群的迹与谱，参见 [Diaconis、Shahshahani 的原文](https://doi.org/10.1017/S0021900200106989)。

若改坐标为 $x_a=\cos\theta_a$，则 $\sin^2\theta_a\,d\theta_a$ 化为 $\sqrt{1-x_a^2}\,dx_a$ 的正测度。因此这是区间上带平方根端点权的 Vandermonde 平方分布。下一章将直接在正弦坐标上计算各次迹的精确波动。

## 习题

<div data-mb-exercise="ch24-ex01">

由矩阵条件直接写出 $\mathrm{Sp}(1)$ 的全部元素，证明它作为 $2\times2$ 复矩阵群恰为 $\mathrm{SU}(2)$。说明为何它的任一角可选在 $[0,\pi]$。

</div>

<div data-mb-exercise="ch24-ex02">

取 $n=2$，角为 $\pi/3$、$2\pi/3$。列出四个非对角实二维旋转平面各自的代表角，并求式 (24.2) 的值。

</div>

<div data-mb-exercise="ch24-ex03">

对 $n=2$ 直接展开 (24.3) 的正弦行列式，写成 $\theta_1,\theta_2$ 的乘积密度，再写出 $x_1=\cos\theta_1,x_2=\cos\theta_2$ 的密度；核对两者都带有正确归一化常数。

</div>

<div data-mb-exercise="ch24-ex04">

在 $n=1$ 时求 $x=\cos\theta_1$ 的密度，再直接积分求 $\mathbb E[\operatorname{tr}U]$ 和 $\mathbb E[(\operatorname{tr}U)^2]$。

</div>

<div data-mb-exercise="ch24-ex05">

在 $n=2$ 中固定 $\theta\in(0,\pi)$，比较环面元素的两个角 $(\theta,\theta)$ 与 $(0,\theta)$。对每种情形找出哪些旋转平面多出不动方向，并求中心化子的实维数；说明为何不能按一般位置的 Jacobian 计入整维角体积。

</div>
