# 第十八章　环上的 Ising 配分函数为何有一串精确的零点

在第十六、十七章，正转移矩阵把一条长链的实场压力交给最大的特征值。把外场换成复数以后，两个特征值却可能大小相等，正好抵消。环形边界让配分函数成为矩阵幂的迹，这种抵消便能逐个算出。我们不仅要知道零点在圆上，还要算清圆上哪一段空着、哪两个离实场最近，以及结果如何随链长移动。

## 18.1 环上的迹与外场多项式

设 $N\ge2$，自旋 $\sigma_j\in\{-1,1\}$，环上 $\sigma_{N+1}=\sigma_1$。记无量纲铁磁耦合为 $K>0$，无量纲外场为 $b\in\mathbb C$：
$$
Z_N(b)=\sum_{\sigma}\exp\left(K\sum_{j=1}^N\sigma_j\sigma_{j+1}+b\sum_{j=1}^N\sigma_j\right).
\tag{18.1}
$$
这里按周期编号逐条记 $N$ 份键能；$N=2$ 时同一对自旋的两份键能都计入。令 $W(\sigma)$ 为不等相邻键的数量，$D(\sigma)$ 为负自旋个数，并写
$$
a=e^{-2K},\qquad z=e^{-2b},\qquad
P_N(z)=\sum_{\sigma}a^{W(\sigma)}z^{D(\sigma)}.
$$
由于 $\sum_j\sigma_j\sigma_{j+1}=N-2W(\sigma)$、$\sum_j\sigma_j=N-2D(\sigma)$，便有 $Z_N(b)=e^{KN+Nb}P_N(e^{-2b})$。$P_N$ 是 $N$ 次首一多项式，常数项一；整体翻转自旋保留 $W$ 并把 $D$ 换成 $N-D$，所以 $P_N(z)=z^NP_N(1/z)$。互反性本身只说明根会成互逆对，并不能推出每个根都在单位圆上。

每条边分摊两个端点各一半的外场，沿环相乘并对自旋求和，得到
$$
Z_N(b)=e^{KN}\operatorname{tr}A(b)^N,\qquad
A(b)=
\begin{pmatrix}e^b&a\\a&e^{-b}\end{pmatrix}.
\tag{18.2}
$$
实场下它与 Gibbs 权重相容；复场下这里仅是整函数恒等式，不再把各项当作概率。

## 18.2 用二阶递推避开特征值分支

令 $\kappa=\sqrt{1-a^2}>0$，由（18.2）知 $\det A(b)=\kappa^2$，与外场无关。定义 Chebyshev 多项式 $T_0(x)=1$、$T_1(x)=x$、$T_{j+1}(x)=2xT_j(x)-T_{j-1}(x)$。余弦加法公式给出 $T_j(\cos t)=\cos(jt)$。

**命题 18.1（迹的精确公式）。** 对所有复场 $b$，
$$
Z_N(b)=2(e^K\kappa)^N T_N\!\left(\frac{\cosh b}{\kappa}\right).
\tag{18.3}
$$

**证明。** 令 $B=A(b)/\kappa$、$x=\cosh b/\kappa$。矩阵 $B$ 的行列式为一、迹为 $2x$，故 Cayley–Hamilton 公式给 $B^2-2xB+I=0$。乘 $B^{j-1}$ 再取迹，得到 $\operatorname{tr}B^{j+1}=2x\operatorname{tr}B^j-\operatorname{tr}B^{j-1}$，初始迹为二和 $2x$。由同一递推知 $\operatorname{tr}B^N=2T_N(x)$。证明在特征值恰相合时也有效，不需要先选一个复平方根的分支。

## 18.3 圆上哪一段没有零点

**定理 18.2（所有零点与一个无零缺口）。** 令
$$
\theta_{j,N}=\frac{(j-\tfrac12)\pi}{N},\qquad
t_{j,N}=\arccos(\kappa\cos\theta_{j,N}),\qquad
t_*=\arcsin a,\qquad 1\le j\le N,
\tag{18.4}
$$
其中 $\arccos$ 取实值于 $[0,\pi]$。$Z_N$ 在 $0\le\operatorname{Im} b<\pi$ 内的全部零点是 $b=i t_{j,N}$。它们是单根，且位于 $t_*<t_{j,N}<\pi-t_*$ 内。等价地，$P_N$ 的全部零点是单位圆上的 $e^{-2i t_{j,N}}$；由 $|t|<t_*$ 描述的靠近正实轴的那段圆弧没有零点。

**证明。** $T_N(\cos\theta_{j,N})=\cos((j-\tfrac12)\pi)=0$，而 $N$ 个 $\cos\theta_{j,N}$ 互异，已穷尽这个 $N$ 次多项式的根。于是任何零点都满足 $\cosh b=\kappa\cos\theta_{j,N}\in(-1,1)$。写 $b=x+it$，其虚部为 $\sinh x\sin t$。若 $\sin t=0$，实部的绝对值至少一，不合条件；故 $x=0$。在 $0\le t<\pi$ 上余弦严格递减，得到唯一的 $t_{j,N}$。$\arccos\kappa=\arcsin a$，所以角度落在所述开区间。$T_N$ 的这些根均简单，且 $\sinh(i t_{j,N})=i\sin t_{j,N}\ne0$，故复场中的根也简单。指数换元在该条带的虚轴上把这 $N$ 个不同点送到单位圆上 $N$ 个不同点；由多项式次数及指数前因子不为零，配分多项式没有别的根。

由（18.1）可见，$b$ 加 $i\pi$ 只把 $Z_N$ 乘上 $(-1)^N$。因此最靠近 $b=0$ 的零点是 $\pm i t_{1,N}$，而 $t_{1,N}\downarrow t_*>0$。单看圆定理看不出这个正缺口，它在本模型中却直接说明体积增大时，配分零点不会逼近实轴上的零场点。

## 继续阅读

- T. D. Lee、C. N. Yang，[Statistical Theory of Equations of State and Phase Transitions II](https://doi.org/10.1103/PhysRev.87.410)，给出铁磁 Ising 根位于圆上的经典结果。本章不调用一般圆定理，而在环上显式求出每个根。

## 习题

[本章习题解答](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 不使用转移矩阵，按负自旋个数与畴壁数枚举 $N=4$ 的 $P_4$。用 $u=z+z^{-1}$ 将根方程降成二次式，并核对单位圆结论。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 判断何时 $z=-1$ 是根，以及此时的重数。用整体翻转对称性的多项式恒等式独立解释奇数 $N$ 时必出现该根。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 固定 $N$，分别令 $a\to1$、$a\to0$。直接从畴壁权重求两个极限的 $P_N$，并用（18.4）说明根的位置怎样趋近各自的极限。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 固定 $K>0$。证明从 $N$ 到 $N+1$ 时零点严格交错，即 $t_{j,N+1}<t_{j,N}<t_{j+1,N+1}$ 对 $1\le j\le N$ 成立。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 固定 $a\in(0,1)$ 和正整数 $j$。求 $\lim_{N\to\infty}N^2(t_{j,N}-t_*)$，并解释为什么这不是零点到实轴的距离的衰减率。

</div>
