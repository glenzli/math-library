# 第四十六章　模素数的零空间：哪些解能提升到模素数平方

对图的去根 Laplace 矩阵取模素数，零空间有多大，就说明临界群里有多少个循环因子的阶被该素数整除。可是只知道模素数的秩，还不能区分三阶和九阶，也看不出一个模素数的零向量能否在更高模数下继续成为零向量。办法不是直接猜一个更大的整数解，而是先选原零向量的任意整数代表，计算它没有完全消掉的余项。利用 Laplace 矩阵的对称性把这个余项与所有零向量配对，就能在一个较小的有限域空间里辨认提升障碍。

## 46.1 素数阶子群及其零向量

设连通图的去根 Laplace 矩阵为 $L$，大小为 $r\times r$，它是非奇异对称整数矩阵。固定素数 $p$，以横杠表示整矩阵或整向量模 $p$ 的约化。设
$$
 K=\mathbb Z^r/L\mathbb Z^r,\qquad N=\ker(\bar L:\mathbb F_p^r\to\mathbb F_p^r).
$$
写 $K[p]=\{k\in K:pk=0\}$，它自然是一个 $\mathbb F_p$ 线性空间。

**引理。** $N$ 与 $K[p]$ 有自然的同构
$$
 \phi(\bar x)=\left[\frac{Lx}{p}\right],
$$
其中 $x$ 是 $\bar x$ 的任意整数代表。

**证明。** 零向量条件使 $Lx/p$ 为整数。改变代表 $x$ 为 $x+pu$，结果只差 $Lu$，故类不变；将该类乘 $p$ 得零。若 $\phi(\bar x)=0$，则 $Lx/p=Lv$ 对某整数 $v$ 成立，非奇异性给 $x=pv$，所以 $\bar x=0$。若 $[D]\in K[p]$，则 $pD=Lx$ 对某整数 $x$ 成立，于是 $\bar x\in N$ 且 $\phi(\bar x)=[D]$。加法与素数域标量乘法也由此公式保留。

由 Smith 标准形，若 $L$ 的正不变量因子为 $d_1,\ldots,d_r$，则 $\dim N$ 恰等于这些数中被 $p$ 整除的个数。它只记录每个因子是否含有 $p$，不记录含有多少次。

## 46.2 首阶提升障碍是一份对称型

对 $\bar x,\bar y\in N$ 定义
$$
 \beta(\bar x,\bar y)=\frac{x^\mathsf T Ly}{p}\bmod p.
$$
分子可被 $p$ 整除。改变 $y$ 为 $y+pu$，所得改变量为 $x^\mathsf TLu\bmod p=0$，因为 $L$ 对称且 $\bar L\bar x=0$；改变 $x$ 同理。所以 $\beta$ 是 $N$ 上良定义的对称双线性型。

**定理。** $\bar y\in N$ 存在模 $p^2$ 的零向量代表，当且仅当 $\beta(\bar x,\bar y)=0$ 对所有 $\bar x\in N$ 成立。也就是说，可提升的向量恰组成 $\beta$ 的根基
$$
 \operatorname{rad}\beta=\{\bar y\in N:\beta(\bar x,\bar y)=0\ \text{对每个 }\bar x\in N\}.
$$

**证明。** 写提升后的代表为 $y+pu$。其像被 $p^2$ 整除的条件等价于有限域方程
$$
 \bar L\bar u=-\overline{Ly/p}.
$$
在普通坐标点积下，$\operatorname{im}\bar L$ 正是 $N^\perp$：对称性给包含关系，而秩–零度公式给维数相同。于是该方程可解当且仅当对每个 $\bar x\in N$，$x^\mathsf TLy/p$ 模 $p$ 为零。这正是所述条件。证明也给出了实际提升办法：在有限域解出 $\bar u$、将其取任一整数代表即可。

## 46.3 与临界群分数配对的联系

沿用[临界群的电势配对](42_critical_group_monodromy_pairing_and_resistance.md)，代入两个形如 $D=Lx/p$ 的除子，得到
$$
 \langle\phi(\bar x),\phi(\bar y)\rangle_G
 =\frac{x^\mathsf T Ly}{p^2}\bmod\mathbb Z
 =\frac{\beta(\bar x,\bar y)}{p}\bmod\mathbb Z.
$$
最后一项先将 $\mathbb F_p$ 中的值取任一整数代表再除以 $p$。因此 $\beta$ 正是临界群配对限制在 $p$ 阶子群后得到的有限域形式。

在同构 $\phi$ 下，可提升零向量恰对应 $K[p]\cap pK$。若 $L(y+pu)$ 被 $p^2$ 整除，则 $Ly/p$ 的类等于 $L(y+pu)/p$ 的类，后一类属于 $pK$。反过来，若 $Ly/p=pE+Lu$，则 $L(y-pu)=p^2E$，给出要求的提升。因此在一个阶含 $p$ 的循环因子中，若其阶只含一次 $p$，它贡献一个非退化方向；若含至少两次，它贡献一个根基方向。零空间的维数加上这个根基维数，已能读出前两层信息，下一章继续提升。

## 习题

<div data-mb-exercise="ch46-ex01">

两点以六条平行边相连。取 $p=2$ 和 $p=3$，分别计算 $N,\beta$ 和根基，解释为何相应零向量都不能任意提升到模 $p^2$。

</div>

<div data-mb-exercise="ch46-ex02">

把平行边数改为十二。重新做第1题，展示 $p=2$ 与 $p=3$ 的不同，并在有非零可提升向量时直接给出一个提升代表。

</div>

<div data-mb-exercise="ch46-ex03">

圈 $C_n$ 取编号零的顶点为根，令 $x_i=i$（$1\le i<n$）。若 $p\mid n$，验证 $\bar x$ 生成 $N$，求 $\beta(\bar x,\bar x)$，判断何时可提升。

</div>

<div data-mb-exercise="ch46-ex04">

对去根矩阵 $L=\begin{bmatrix}6&-2\\-2&6\end{bmatrix}$，取 $p=2$，在 $\mathbb F_2^2$ 中直接算出 $\beta$ 及根基，给出非零根基向量模四的提升。

</div>

<div data-mb-exercise="ch46-ex05">

设临界群的二主部分为 $\mathbb Z/2\mathbb Z\oplus\mathbb Z/8\mathbb Z\oplus\mathbb Z/16\mathbb Z$。不用具体矩阵，求 $N$ 及 $\operatorname{rad}\beta$ 的维数，说明此时能否只凭这两个维数恢复群阶。

</div>
