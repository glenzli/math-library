# 第三十八章　用随机改符号，量一个空间离欧氏几何有多远

在 Hilbert 空间里，把几个向量的符号独立打乱再平方平均，交叉项恰好消失，结果是这些向量长度的平方和。一般空间没有这样的恒等式，但上、下两个方向可以分开量。比如有的空间允许随机和比平方和大许多，有的则让许多彼此分离的向量看起来过于小。型与余型就是用来量这两种不同偏差的指数；先在熟悉的序列空间里算清，就能看到指数如何限制高维结构能否被低失真地嵌进去。

## 38.1 两个不等式记录不同方向

在实 Banach 空间 $X$ 中，对有限向量序列 $(x_j)$ 定义
$$
 R_X(x_1,\ldots,x_N)=
    \bigl(\mathbb E\|\textstyle\sum_j\varepsilon_jx_j\|_X^2\bigr)^{1/2}.
$$
若某个 $1\le r\le2$ 有维数无关的 $T_r$ 使
$$
 R_X(x_1,\ldots,x_N)\le T_r\bigl(\textstyle\sum_j\|x_j\|_X^r\bigr)^{1/r},
 \tag{38.1}
$$
则空间有 **Rademacher 型 $r$**。若某个 $2\le s<\infty$ 有 $C_s$ 使
$$
 \bigl(\textstyle\sum_j\|x_j\|_X^s\bigr)^{1/s}
       \le C_s R_X(x_1,\ldots,x_N),
 \tag{38.2}
$$
则称有 **Rademacher 余型 $s$**。型指数越大要求越强，余型指数越小要求越强。每个空间靠三角不等式都有型 $1$；Hilbert 空间由独立符号的正交消去同时有型 $2$ 和余型 $2$，两个常数均为一。如果形式上尝试型超过 $2$ 或余型低于 $2$，重复同一个非零向量 $N$ 次便会失败，因为随机矩恰为 $\sqrt N$ 倍的单个范数。

## 38.2 $\ell^p$ 的转折点为何正好在二

**定理 38.1（$\ell^p$ 的型和余型）。** 对 $1\le p<\infty$，$\ell^p$ 的最大型指数为 $\min(p,2)$、最小余型指数为 $\max(p,2)$，都在临界指数达到。对 $\ell^\infty$，最大型指数是一，而且没有任何有限余型。

**证明。** 对有限向量序列 $x_j=(x_{j,k})_k$，定义
$$
 B_p=\left(\sum_k\left(\sum_j|x_{j,k}|^2\right)^{p/2}\right)^{1/p}.
 \tag{38.3}
$$
在每个坐标用[标量 Khintchine 不等式](35_rademacher_sums_and_khintchine_geometry.md)，再用非负和交换期望及坐标和，得到
$$
 \bigl(\mathbb E\|\textstyle\sum_j\varepsilon_jx_j\|_p^p\bigr)^{1/p}
      \asymp_p B_p.
$$
由[向量值矩比较](37_vector_rademacher_moments_and_two_point_tensorization.md)，这个 $p$ 阶矩又与 $R_{\ell^p}$ 可比。因此只需比较 $B_p$ 与由个体 $\ell^p$ 范数组成的量。

若 $p\ge2$，在坐标 $k$ 上用 $\ell^{p/2}$ 的三角不等式，及非负数幂的不等式，有
$$
 B_p^2\le\sum_j\|x_j\|_p^2,\qquad B_p^p\ge\sum_j\|x_j\|_p^p.
$$
第一式把 $\sum_j|x_{j,k}|^2$ 当作 $\ell^{p/2}$ 中的和；第二式对每个 $k$ 使用 $(\sum_j a_j)^{p/2}\ge\sum_j a_j^{p/2}$。由此得到型二和余型 $p$。

若 $1\le p\le2$，同一个非负幂不等式方向改变，给 $B_p^p\le\sum_j\|x_j\|_p^p$。余型二来自交换哪一维先求范数：在下式对 $j$ 用 $\ell^{2/p}$ 的三角不等式，
$$
 \left(\sum_j\|x_j\|_p^2\right)^{p/2}
   =\left\|\sum_k (|x_{j,k}|^p)_j\right\|_{\ell^{2/p}}
   \le\sum_k\left(\sum_j|x_{j,k}|^2\right)^{p/2}=B_p^p.
$$
故得到型 $p$ 和余型二。坐标无限时，对有限头部证完再由单调收敛取极限即可。

取 $x_j=e_j$，即 $N$ 个互异坐标的单位向量，个体范数都是一，而随机和的 $\ell^p$ 范数恒为 $N^{1/p}$。因此型指数不能大于 $p$、余型指数不能小于 $p$。配合定义的二界，已证明有限 $p$ 的最优指数。

当 $p=\infty$，同样的坐标例子给 $R_{\ell^\infty}=1$，与任一有限余型的左边 $N^{1/s}$ 矛盾。为了排除型 $r>1$，改用前 $2^N$ 个坐标编号为所有 $\eta\in\{-1,1\}^N$，令 $x_j$ 的第 $\eta$ 坐标为 $\eta_j$，其余坐标为零。各向量范数为一；对任意符号向量 $\varepsilon$，取坐标 $\eta=\varepsilon$，随机和在该坐标等于 $N$，故其范数恒为 $N$。型 $r$ 的右边只是 $T_rN^{1/r}$，不能对任意 $N$ 成立。$\square$

证明也适用于 $L^p([0,1])$：用对基变量的积分代替对 $k$ 的求和，得到同样的上、下界；用有限族两两不交、归一化的区间指示函数代替坐标向量得到必要指数。一般有限原子空间则不一定有任意长的这种相互分离序列，不能不看维数就据此声称同样的最优性。

## 38.3 型和余型能限制整个高维空间怎样坐进去

考虑线性单射 $J:E\to X$，其逆是定义在 $J(E)$ 上的逆，令失真 $D=\|J\|\|J^{-1}\|$。这是相对放大与相对缩小程度的乘积，不会因整体放缩 $J$ 改变。设 $X$ 有型 $r>1$，若 $E=\ell^1_N$，取 $x_j=Je_j$。每个范数至多 $\|J\|$，而任何符号和的原像在 $\ell^1_N$ 中都有范数 $N$，故 (38.1) 给
$$
 D\ge \frac{N^{1-1/r}}{T_r}.
 \tag{38.4}
$$
类似地，若 $X$ 有有限余型 $s$，取 $E=\ell^\infty_N$。此时个体像范数至少 $1/\|J^{-1}\|$，每个符号和的像范数至多 $\|J\|$，从 (38.2) 得
$$
 D\ge \frac{N^{1/s}}{C_s}.
 \tag{38.5}
$$
因此型、余型的估计不是局部某一个随机实验的巧合，它们能阻止某些几何块以统一失真出现在任意高维。Hilbert 空间本身同时具有型二与余型二；反过来从这两个性质恢复与 Hilbert 空间的同构要用更深的 [Kwapień 定理](https://www.impan.pl/en/publishing-house/journals-and-series/studia-mathematica/all/44/6/98434/isomorphic-characterizations-of-inner-product-spaces-by-orthogonal-series-with-vector-valued-coefficients)，本章没有证明这个反命题。

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1　先排除错误的指数范围。** 取全部 $x_j=x\ne0$。算出 $R_X$，说明为什么 (38.1) 不可能用任何 $r>2$，而 (38.2) 不可能用任何 $s<2$ 在所有 $N$ 上统一成立。

</div>

<div data-mb-exercise="ch38-ex02">

**38.2　三个坐标例子排出位置。** 对 $p=1,2,4$，取 $x_j=e_j$，分别算出随机和的范数及 $(\sum_j\|x_j\|_p^2)^{1/2}$，确定在哪些情形它能直接排除型二或余型二。

</div>

<div data-mb-exercise="ch38-ex03">

**38.3　小于二时为什么要调换范数次序。** 对一个有限实数组 $(a_{j,k})$，用 $\ell^{2/p}$ 的三角不等式证明定理中 $p\le2$ 的余型二所用的 $B_p$ 下界，并核对 $p=2$ 时取等号。

</div>

<div data-mb-exercise="ch38-ex04">

**38.4　Hilbert 空间里的失真。** 用型二和余型二计算 $\ell^1_N$、$\ell^\infty_N$ 到 Hilbert 空间的线性嵌入的失真下界。再检验自然恒等嵌入到 $\ell^2_N$ 是否达到。

</div>

<div data-mb-exercise="ch38-ex05">

**38.5　积分空间也能放进互不相交的列。** 在 $L^p([0,1])$ 中取 $N$ 个等长不相交区间 $I_j$，令 $x_j=|I_j|^{-1/p}\mathbf1_{I_j}$。求个体范数及随机和范数，并由此排除不可能的型与余型指数。为什么单点上的 $L^p$ 空间不支持同样的反证？

</div>

[本章习题解答](SOLUTIONS.md#第三十八章)
