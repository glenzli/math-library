# 第二十六章　把向量上的凸函数搬到奇异值上，如何写出最优性证书

核范数是把奇异值加起来，但同样可以先把奇异值平方、取最大值，或者只惩罚超过阈值的那一部分。这样的矩阵函数看上去与向量函数相似，真正要证明凸性时，却不能把矩阵的相加当成奇异值的逐项相加。本章改从对偶看：固定一个测试矩阵，所有矩阵方向中能达到的最好内积，已经由迹不等式给出。这样既能把向量凸性正确地搬到矩阵上，也能分清一个次梯度证书需要检查数值还是还要检查方向。

## 26.1 固定对偶矩阵，再选择奇异方向

固定正整数 $m,n$，令 $p=\min(m,n)$。对 $Y\in\mathbb R^{m\times n}$，记 $\sigma(Y)=(\sigma_1(Y),\ldots,\sigma_p(Y))$ 为按非增序排列的非负奇异值，矩阵内积采用[第二十五章](25_singular_value_trace_inequality_and_best_low_rank_proofs.md)的 Frobenius 内积。

设 $g:\mathbb R^p\to(-\infty,+\infty]$ 是适当的下半连续凸函数；「适当」指不取 $-\infty$ 且至少有一个有限值。假定 $g$ 在任意坐标置换及逐坐标改变正负号后不变，定义
$$
 F(X)=g(\sigma(X)),\qquad
 F^*(Y)=\sup_{X\in\mathbb R^{m\times n}}
          \{\langle X,Y\rangle_{\mathrm F}-F(X)\}.
$$
向量共轭 $g^*(b)$ 则是在 $b$ 固定时，对所有 $x\in\mathbb R^p$ 取 $b\cdot x-g(x)$ 的上确界。由凸性与 $g(x)=g(-x)$，对每个 $x$ 有 $g(0)\le g(x)$；选一个有限值点可见 $g(0)<+\infty$。

**定理 26.1（奇异值函数的凸提升与共轭）。** $F$ 是适当的下半连续凸函数，且对每个 $Y\in\mathbb R^{m\times n}$，
$$
 F^*(Y)=g^*(\sigma(Y)).
 \tag{26.1}
$$

**证明。** 先固定 $Y$，令 $b=\sigma(Y)$。对任意变化的 $X$，迹不等式给
$$
 \langle X,Y\rangle_{\mathrm F}-g(\sigma(X))
  \le b\cdot\sigma(X)-g(\sigma(X)).
$$
反向，对于任意给定的非增非负 $p$ 元组 $a$，沿固定的 $Y$ 的左右奇异向量放入奇异值 $a_i$，所构造 $X$ 在这一步取等。因此左侧对所有 $X$ 的上确界，等于 $b\cdot a-g(a)$ 对所有非增非负 $a$ 的上确界。给任意 $x\in\mathbb R^p$，先取绝对值，再按与 $b$ 相同的方向排序，点积只能增大；这是因 $b_i\ge0$ 及重排不等式。$g$ 在这两步中不变，故所得上确界就是 $g^*(b)$。

以上并未假定 $F$ 已凸。现在 $g^*$ 也对相同的置换和变号不变，这直接来自定义中对所有 $x$ 的上确界。它适当、下半连续且凸，因为它是仿射函数的上确界，并且 $g^*(0)=-g(0)$ 有限。把刚算过的变分公式用在 $g^*$ 上，得到 $F^{**}(X)=g^{**}(\sigma(X))$。有限维 Fenchel–Moreau 定理给 $g^{**}=g$，所以 $F=F^{**}$ 本身就是仿射连续函数的上确界，下半连续且凸；又 $F(0)=g(0)$ 有限，故适当。

## 26.2 次梯度有两项要验

当 $F(X)$ 有限时，$Y\in\partial F(X)$ 表示对所有同型矩阵 $Z$ 都有 $F(Z)\ge F(X)+\langle Y,Z-X\rangle_{\mathrm F}$。向量的次梯度作同样定义。

**命题 26.2（奇异值和方向的双重证书）。** 固定矩阵 $X,Y$，令 $a=\sigma(X)$、$b=\sigma(Y)$，且 $F(X)<+\infty$。则 $Y\in\partial F(X)$，当且仅当
$$
 b\in\partial g(a),\qquad \langle X,Y\rangle_{\mathrm F}=a\cdot b.
 \tag{26.2}
$$

**证明。** 根据共轭定义，$Y\in\partial F(X)$ 等价于 $F^*(Y)=\langle X,Y\rangle_{\mathrm F}-F(X)$：这就是说固定 $Y$ 时，$X$ 达到定义共轭所需的上确界。由迹不等式与向量共轭的定义，
$$
 \langle X,Y\rangle_{\mathrm F}\ \le\ a\cdot b\ \le\ g(a)+g^*(b).
$$
再用 (26.1)，矩阵的次梯度条件恰要求左右两端相等。两段不等式必须各自取等；第二段取等由向量共轭定义等价于 $b\in\partial g(a)$，第一段取等就是 (26.2) 的方向条件。

这一区分在重奇异值时尤其有用：达到等号不意味着必须选定某一套唯一的方向。反过来，仅验证两个奇异值列之间的次梯度关系，也不能替代方向上的取等。

## 26.3 核范数的次梯度是什么形状

设 $X$ 的秩为 $r$。固定一份紧奇异值分解，其正奇异值对应的左右正交列收在 $U_r\in\mathbb R^{m\times r}$、$V_r\in\mathbb R^{n\times r}$，两者的第 $i$ 列分别记为 $u_i,v_i$（$1\le i\le r$）。

**推论 26.3（核范数的固定块与自由块）。** 有
$$
 \partial\|X\|_*=
 \{\,U_rV_r^{\mathsf T}+W:
      U_r^{\mathsf T}W=0,\quad WV_r=0,\quad
      \|W\|_{\rm op}\le1\,\}.
 \tag{26.3}
$$
若 $r=0$，两个正交约束为空，第一项为零。

**证明。** 由[核范数的范数球对偶](25_singular_value_trace_inequality_and_best_low_rank_proofs.md)，$Y$ 是次梯度当且仅当 $\|Y\|_{\rm op}\le1$ 且 $\langle X,Y\rangle_{\mathrm F}=\|X\|_*$。具体地，核范数的共轭在谱范数单位球上等于零，在球外等于 $+\infty$；后者可取某个单位秩一矩阵并放大，使线性配对超出核范数，前者直接来自对偶不等式。于是用命题 26.2 证明中给出的共轭等号即可。

在正奇异值分解中，内积取等意味着
$$
 \sum_{i=1}^r\sigma_i(X)\,u_i^{\mathsf T}Yv_i
  =\sum_{i=1}^r\sigma_i(X).
$$
对每个固定的 $i$，$u_i^{\mathsf T}Yv_i\le1$；系数均为正，所以每项都达到了 $1$。由 Cauchy–Schwarz 的等号与 $\|Y\|_{\rm op}\le1$，有 $Yv_i=u_i$；同样 $\|Y^{\mathsf T}\|_{\rm op}=\|Y\|_{\rm op}$，故 $Y^{\mathsf T}u_i=v_i$。令 $W=Y-U_rV_r^{\mathsf T}$，即得两侧正交条件。$W$ 也等于将 $Y$ 的定义域和靶空间分别投影到这两组列向量的正交补后所得的压缩；正交投影不放大范数，故 $\|W\|_{\rm op}\le1$。反过来，若 $W$ 满足所列条件，则 $Y$ 在 $V_r$ 的列空间上等距映向 $U_r$ 的列空间，在正交补上由 $W$ 映向正交补，动作范数不超过一，故 $\|Y\|_{\rm op}\le1$，且每个 $Yv_i=u_i$ 保证内积取等。

## 习题

<div data-mb-exercise="ch26-ex01">

取 $g(a)=\sum_{i=1}^p |a_i|$。直接计算 $g^*(b)$，并由定理 26.1 给出核范数共轭。边界 $\|Y\|_{\rm op}=1$ 位于哪个分支？

</div>

<div data-mb-exercise="ch26-ex02">

取 $g(a)=\tfrac12\sum_{i=1}^p a_i^2$，用配方求向量共轭。再用定理 26.1 求 Frobenius 范数平方一半的矩阵共轭，并独立指出对每个 $Y$ 在何处取到上确界。

</div>

<div data-mb-exercise="ch26-ex03">

设 $X$ 为 $3\times2$ 矩阵，只有第一行第一列是 $2$，其余各项为零。把 (26.3) 写成所有矩阵条目的明确条件，说明哪些槽固定，哪些槽服从共同的范数约束。

</div>

<div data-mb-exercise="ch26-ex04">

若 $X$ 是满秩的 $m\times n$ 矩阵（秩为 $\min(m,n)$），证明 $\partial\|X\|_*$ 恰有一个元素。若 $X=0$ 又怎样？说明为何不必为重奇异值挑出唯一一套奇异向量。

</div>

<div data-mb-exercise="ch26-ex05">

令 $g(a)=(\|a\|_\infty-1)_+$，其中 $u_+=\max(u,0)$。把 $g^*(b)$ 化为关于半径 $t\ge0$ 的一个单变量上确界，再写出 $F(X)=(\|X\|_{\rm op}-1)_+$ 的共轭。

</div>

[本章习题解答](SOLUTIONS.md#第二十六章)

[本章习题解答](SOLUTIONS.md#第二十六章)
