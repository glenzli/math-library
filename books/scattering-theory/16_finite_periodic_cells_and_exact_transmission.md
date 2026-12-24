# 第十六章　把一个散射胞元重复许多次，透射一定越来越弱吗

一小段周期材料像几块相同的透明薄片连在一起。波经过第一块时，可能有一部分反射；多放几块，有时几乎过不去，有时反而完全通过。原因是每块之间传下去的不只是强度，还有反射波返回时的相位。第二章为单段势区准备了转移矩阵；这里先把每段的相位统一记在它自己的边界，再将同一张矩阵连乘。只要知道单胞的迹和一次反射的大小，就能精确区分上述两种情形。

## 16.1 在每个边界重新记相位

取 $k>0$，自由区满足 $-\psi''=k^2\psi$。设一个长度为 $a>0$ 的胞元是实的，无吸收，其端点数据转移为 $P$：从左侧的列向量 $(\psi,\psi')^{\mathsf T}$ 得到右侧同类数据 $P(\psi,\psi')^{\mathsf T}$。对于分段有界实势，$P$ 实且行列式为 $1$，因为两组实初值解的 Wronskian 在区间内不变；若再含第三章的有限个实点相互作用，每个跳跃矩阵也实且行列式为 $1$。一个胞元的右端跳跃，只算在这个胞元一次。

在位置 $x_0$ 用边界相对相位，定义列向量 $(u_+,u_-)^{\mathsf T}$ 使
$$
 \begin{pmatrix}\psi(x_0)\\\psi'(x_0)\end{pmatrix}
     =W_k\begin{pmatrix}u_+\\u_-\end{pmatrix},\qquad
 W_k=\begin{pmatrix}1&1\\ik&-ik\end{pmatrix}.
$$
在真正的自由区，这两系数分别乘 $e^{ik(x-x_0)}$、$e^{-ik(x-x_0)}$；在接合边界，这也可单纯视为坐标变换。因为每个边界都用相同的 $W_k$，重复 $N$ 次且外部为自由区时，转移是 $M^N$，其中
$$
 M=W_k^{-1}PW_k
    =\begin{pmatrix}\alpha&\overline\beta\\
                    \beta&\overline\alpha\end{pmatrix},\qquad
 |\alpha|^2-|\beta|^2=1 .
 \tag{16.1}
$$
实矩阵 $P$ 与取共轭可交换，在行波坐标中共轭恰交换两分量，给出这个列结构；行列式保持不变则给出模方差。若改用固定原点的行波系数，每个平移胞元的矩阵通常不是同一张，这正是需要重置边界相位的原因。两端参考原点的区别只改变透射振幅的相位，不改变透射率。

## 16.2 矩阵幂只需要一个标量递推

记胞元的半迹为
$$
 \Delta=\tfrac12\operatorname{tr}P
       =\tfrac12\operatorname{tr}M=\operatorname{Re}\alpha.
$$
定义第二类 Chebyshev 多项式 $U_{-1}(x)=0$、$U_0(x)=1$，以及
$$
 U_{m+1}(x)=2xU_m(x)-U_{m-1}(x)\qquad(m\ge0).
$$

**定理 16.1（有限重复胞元的透射）。** 对 $N\ge1$ 个相同胞元，外部两侧的自由波数同为 $k$；从左入射、右侧无入射时，透射率为
$$
 T_N(k)=\frac{1}{1+|\beta|^2\,U_{N-1}(\Delta)^2}.
 \tag{16.2}
$$

**证明。** 由 $\det M=1$，Cayley–Hamilton 恒等式给出 $M^2=2\Delta M-I$；从 $N=1$ 开始归纳，
$$
 M^N=U_{N-1}(\Delta)M-U_{N-2}(\Delta)I.
$$
因此 $M^N$ 左下角为 $\beta_N=U_{N-1}(\Delta)\beta$，而它仍有 (16.1) 的矩阵结构。若 $M^N$ 的左上角为 $\alpha_N$，在边界相对坐标中写 $(t,0)^{\mathsf T}=M^N(1,r)^{\mathsf T}$。第二行求得 $r=-\beta_N/\overline{\alpha_N}$；代入第一行并用行列式为 $1$，得 $t=1/\overline{\alpha_N}$。取平方模并用 $|\alpha_N|^2=1+|\beta_N|^2$ 即得 (16.2)。

公式不是 $T_N=T_1^N$。后一种相乘相当于没记返回波与后来入射的波再相遇；实际的干涉集中在多项式因子里。

## 16.3 带内、带外与带边是三种不同的增长

**命题 16.2（固定波数，增厚周期段）。** 令 $k$ 固定，$\Delta$ 与 $\beta$ 均指单胞在这个波数的参数。

- 当 $|\Delta|<1$，写 $\Delta=\cos\theta$、$0<\theta<\pi$。有
  $$
   U_{N-1}(\Delta)=\frac{\sin(N\theta)}{\sin\theta}.
  $$
  在这一固定波数上，任意厚度都有 $T_N\ge (1+|\beta|^2/\sin^2\theta)^{-1}>0$。若 $\beta\ne0$，则 $T_N=1$ 当且仅当 $N\theta$ 为 $\pi$ 的整数倍。
- 当 $|\Delta|>1$，写 $\xi=\operatorname{arcosh}|\Delta|>0$。有
  $$
   |U_{N-1}(\Delta)|=\frac{\sinh(N\xi)}{\sinh\xi},\qquad
   \lim_{N\to\infty}N^{-1}\log T_N=-2\xi .
  $$
- 当 $|\Delta|=1$，有 $T_N=(1+|\beta|^2 N^2)^{-1}$。若 $\beta=0$，$M=\Delta I$，所有厚度都透明；否则 $N^2T_N\to|\beta|^{-2}$。

**证明。** $\sin((m+2)\theta)=2\cos\theta\sin((m+1)\theta)-\sin(m\theta)$，且在 $m=-1,0$ 的初值相符，给出第一种公式。将正弦换为双曲正弦给出 $\Delta>1$ 的公式；由递推得到 $U_m(-x)=(-1)^mU_m(x)$，覆盖 $\Delta<-1$。此时 $\beta$ 不能是零，否则 $|\alpha|=1$ 导致 $|\operatorname{Re}\alpha|\le1$。由 $\sinh(N\xi)$ 随 $N$ 的指数阶，(16.2) 给出所列对数极限。最后在 $\Delta=1$，递推给 $U_{N-1}(1)=N$；$\Delta=-1$ 只多符号。若半迹等于 $\pm1$ 且 $\beta=0$，$|\alpha|=1$ 与 $\operatorname{Re}\alpha=\pm1$ 强制 $\alpha=\pm1$。其余结论直接由 (16.2) 得到。

“带外”表示固定能量下穿过许多周期的透射变得指数小，不表示有限片的透射真的为零。带边也不能从带内的下界取消掉 $\sin\theta$ 后直接推断。下一章把同一个半迹用到无限点晶格，再解释为什么它也支配可有界传播的能量区间。

## 16.4 习题

<div data-mb-exercise="ch16-ex01">

**16.1** 胞元内也完全自由。求 $M,\Delta,\beta$ 并求 $T_N$。在 $ka$ 为 $\pi$ 的整数倍时，为什么半迹处于带边仍没有 $N^{-2}$ 的衰减？

</div>

<div data-mb-exercise="ch16-ex02">

**16.2** 假设 $\alpha=i\sqrt2$、$\beta=1$。算出所有正整数 $N$ 的 $T_N$，说明单胞不透明与偶数胞元透明并不冲突。

</div>

<div data-mb-exercise="ch16-ex03">

**16.3** 假设 $\alpha=-1+2i$、$\beta=2$。求 $N$ 次转移矩阵左下角的符号与大小，再求 $N^2T_N$ 的极限。

</div>

<div data-mb-exercise="ch16-ex04">

**16.4** 取 $\alpha=5/4$、$\beta=3/4$。求 $\xi$、$T_3$ 及 $N^{-1}\log T_N$ 的极限。

</div>

<div data-mb-exercise="ch16-ex05">

**16.5** 从 (16.2) 推出只用 $T_1$ 和 $\Delta$ 写出的 $T_2$。当单胞有反射时，分别判定双胞什么时候比单胞更透、一样透、更不透。

</div>

[查看习题解答](SOLUTIONS.md#第十六章)
