# 第二十四章　只检查一道隐式方程，为什么整条轨道也会收敛

用一个便于计算的算子替代原来的耗散模型时，通常比较容易检查一次隐式更新是否算对，却很难直接比较无穷多个小步组成的连续运动。问题不只是能不能交换两次极限：不同的算子甚至有不同的定义域，近似模型的初始速度也可能越来越大。本章先用一次预解把各个起点拉回自己的定义域，顺便拿到统一的速度上界；然后让固定网格上的有限个小步传递算子极限，最后才加密网格。

## 24.1 选一个尺度检验所有预解

设 $A_j,A$ 为同一个实 Hilbert 空间 $H$ 上的极大单调算子，记
$$
 R_h^{(j)}=(I+hA_j)^{-1},\qquad R_h=(I+hA)^{-1}.
$$
这些预解都在 $H$ 上定义且非扩张。这里的强收敛意思是：固定输入后，输出在 $H$ 的范数下收敛，并不声称算子范数收敛。

**引理 24.1（一个固定尺度就够）。** 假设某个 $b>0$ 使 $R_b^{(j)}x\to R_bx$ 对所有 $x\in H$ 成立。那么 $R_h^{(j)}x\to R_hx$ 对每个 $h>0$ 成立。原假设只在一个范数稠密子集成立也足够。

**证明。** 先用非扩张性和一个邻近的稠密集点补齐输入。若 $h>b/2$，设 $y_j=R_h^{(j)}x$，$y=R_hx$。图关系说明
$$
 y_j=R_b^{(j)}\bigl((b/h)x+(1-b/h)y_j\bigr),\qquad
 y=R_b\bigl((b/h)x+(1-b/h)y\bigr).
$$
这是用另一尺度读同一个图点：两个对应的输入减去输出，其差之比为 $b:h$。记 $\theta=|1-b/h|<1$、$w=(b/h)x+(1-b/h)y$，用非扩张性得到
$$
 (1-\theta)\|y_j-y\|\le\|R_b^{(j)}w-R_bw\|\longrightarrow0.
$$
因此可把新的检验尺度换成 $3b/4$，再重复。阈值 $(3/4)^k b/2$ 趋到零，所以每个正尺度最终都覆盖到。$\square$

另一方面，若 $x\in\overline{\operatorname{dom}A}$，则 $R_hx\to x$ 当 $h\downarrow0$。事实上，任取 $z\in\operatorname{dom}A$ 和 $a\in Az$，有 $R_h(z+ha)=z$，于是
$$
              \|x-R_hx\|\le 2\|x-z\|+h\|a\|.
 \tag{24.1}
$$
先取邻近的 $z$，再缩小 $h$，而不是假设 $x$ 自己已有一个有限速度。预解输出本来就在 $\operatorname{dom}A$，此式也给了闭包内点的明确逼近办法。

## 24.2 近端初始化，固定网格，最后缩短时间步

记 $S_j,S$ 为[第二十二章](22_nonlinear_contraction_semigroups_from_implicit_euler.md)构造的非线性收缩半群，分别在 $\overline{\operatorname{dom}A_j}$、$\overline{\operatorname{dom}A}$ 上作用。

**定理 24.2（非线性半群的预解稳定性）。** 在引理 24.1 的假设下，若 $x_j\in\overline{\operatorname{dom}A_j}$、$x\in\overline{\operatorname{dom}A}$ 且 $x_j\to x$ 强，则每个 $T<\infty$ 都有
$$
                \sup_{0\le t\le T}\|S_j(t)x_j-S(t)x\|\longrightarrow0 .
 \tag{24.2}
$$

**证明。** 先固定一个正数 $a$，令 $y=R_ax$、$y_j=R_a^{(j)}x$。有 $y_j\to y$，且 $(x-y_j)/a\in A_jy_j$、$(x-y)/a\in Ay$；这些向量有一个共同的范数上界 $M_a$。现在再固定时间步 $h>0$。若 $p_k=(R_h)^k y$、$p_k^{(j)}=(R_h^{(j)})^k y_j$，逐次使用非扩张性给
$$
  \|p_k^{(j)}-p_k\|
     \le \|y_j-y\|+\sum_{i=0}^{k-1}\|R_h^{(j)}p_i-R_h p_i\|.
 \tag{24.3}
$$
对 $[0,T]$ 只用前 $\lceil T/h\rceil$ 步，右边有限项全趋于零。连接这些迭代点所得的两条折线，在该时间区间也一致趋于同一条折线。第二十二章的估计 (22.4) 给每条折线与本身半群轨道之间至多 $2M_a\sqrt{Th}$ 的误差。由此
$$
 \limsup_j\sup_{0\le t\le T}\|S_j(t)y_j-S(t)y\|
                      \le 4M_a\sqrt{Th}.
$$
固定 $a$ 后可令 $h\downarrow0$，先得到正则起点的结论。最终用两份半群的收缩性把 $y_j,y$ 换回 $x_j,x$；新增误差至多 $\|x_j-y_j\|+\|x-y\|$，其上极限为 $2\|x-R_a x\|$，再由 (24.1) 随 $a\downarrow0$ 消失。$\square$

证明中 $a$ 管起点，$h$ 管时间。先固定 $a$ 可保住共同速度界，固定 $h$ 后才能让有限串预解收敛；没有对任意随 $j$ 变化的 $h_j$ 作无条件保证。这是 [Brézis–Pazy 半群逼近定理](https://doi.org/10.1016/0022-1236(72)90014-6)在当前 Hilbert 框架下的证明。

## 24.3 两个边界：起点不能错，能量常数却可以没定

**例 24.3（瞬间压缩与初始层）。** 在 $\mathbb R$ 上取 $A_j=jI$、$A=N_{\{0\}}$。每个 $h>0$ 都有 $R_h^{(j)}x=x/(1+jh)\to0=R_hx$。若取固定但不属于极限闭定义域的 $x=1$，近似轨道为 $e^{-jt}$，在每个固定 $t>0$ 时趋于零，却不能在含有 $0$ 的时间区间上一致收敛到连续轨道。缺的是初值相容性，并非预解的精度。

**推论 24.4（梯度流的能量近似）。** 若真下半连续凸 $F_j$ Mosco 收敛到 $F$，则在 (24.2) 的闭定义域初值条件下，其次梯度流同样一致收敛。

**证明。** 《优化与变分方法》第二十三章的 Mosco 近端定理给 $J_h^{F_j}x\to J_h^F x$，而凸次梯度的预解就是该近端点。将定理 24.2 用于 $A_j=\partial F_j$、$A=\partial F$ 即可。$\square$

轨道收敛本身不检验能量的加法常数。举例，$F_j=F+(-1)^j$ 时，每一条轨道完全没变，但 $F_j$ 没有 Mosco 极限；能量归一化是另一个问题。

## 习题

<div data-mb-exercise="ch24-ex01">

**24.1** 令 $A_j=\alpha_j I$、$A=\alpha I$，其中 $\alpha_j,\alpha\ge0$ 且 $\alpha_j\to\alpha$。求预解和半群，并对 $0\le t\le T$ 给出带 $\|x_j-x\|$ 和 $|\alpha_j-\alpha|$ 的显式一致误差界。

</div>

<div data-mb-exercise="ch24-ex02">

**24.2** 在 $H=\ell^2$，取 $A_j=n_j\langle e_j,\cdot\rangle e_j$，其中 $n_j\to\infty$，且 $n_j\ge0$。证明其预解强趋于恒等映射，半群则对固定初值一致趋于常轨道；对任意固定 $t>0$，计算 $\|S_j(t)-I\|$ 并判断它是否趋零。

</div>

<div data-mb-exercise="ch24-ex03">

**24.3** 保持定理中的预解假设，但只给定一个极限初值 $x\in\overline{\operatorname{dom}A}$。证明可以选出一列 $x_j\in\operatorname{dom}A_j$ 并使 $x_j\to x$。不允许预先知道任何 $A_j$ 的定义域与极限定义域相同。

</div>

<div data-mb-exercise="ch24-ex04">

**24.4** 假设在共同的闭定义域上，初值 $x_j,x$ 已在算子的定义域内，且在它们处能选到范数不超过 $M$ 的图值。固定 $h>0$，再假设对 $i<\lceil T/h\rceil$ 有 $\|R_h^{(j)}(R_h)^i x-R_h(R_h)^i x\|\le\eta$。书写 $\sup_{t\le T}\|S_j(t)x_j-S(t)x\|$ 的显式上界；不能把 $\eta$ 当成只用一次的误差。

</div>

<div data-mb-exercise="ch24-ex05">

**24.5** 设真下半连续凸 $F$ 有某个连续仿射下界。证明 $\overline{\operatorname{dom}\partial F}=\overline{\operatorname{dom}F}$；特别说明能量有限的任意初值为什么不必事先拥有次梯度，也能定义唯一的收缩轨道。

</div>

[本章习题解答](SOLUTIONS.md#第二十四章)
