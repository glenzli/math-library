# 第七十章　无限列模上的紧矩阵怎样通过有限截断识别

有限列模里，每个可伴随算子都是由秩一矩阵组成的。当列向量允许有无穷多坐标时，逐坐标矩阵仍然能够记录算子，但不能只根据元素是否有界就断言这张无限矩阵定义了有界算子。本章先确定哪类列向量具有范数收敛的代数值内积，然后从有限坐标截断构造紧矩阵代数。最终的判据使我们无需观察整个无限矩阵，就能判断一个可伴随算子是否模紧，并明确区分逐向量逼近和算子范数逼近。

## 70.1　平方和必须在代数范数下收敛

固定非零含幺 $C^*$ 代数 $\mathcal A$。定义标准列模
$$
H_{\mathcal A}=\left\{(x_j)_{j\ge1}:x_j\in\mathcal A,\
\sum_{j\ge1}x_j^*x_j\text{ 在范数下收敛}\right\}.
$$
向量和与右作用逐坐标定义。对任意两个这样的列，有限列模的 Cauchy–Schwarz 范数界说明
$$
\left\|\sum_{j=m}^n x_j^*y_j\right\|
\le
\left\|\sum_{j=m}^n x_j^*x_j\right\|^{1/2}
\left\|\sum_{j=m}^n y_j^*y_j\right\|^{1/2}.
$$
右边在两个尾端同时趋于无穷时趋零。因此交叉内积级数范数收敛。对 $x+y$ 展开正平方和、对 $xa$ 用 $a^*(\sum_j x_j^*x_j)a$，即知 $H_{\mathcal A}$ 对模运算封闭。定义 $\langle x,y\rangle=\sum_j x_j^*y_j$，由有限和取极限核对右模内积公理，其中正定性来自 $0\le x_i^*x_i\le\sum_j x_j^*x_j$。范数由[第六十八章](68_hilbert_cstar_modules_and_adjointable_operators.md)给出。

**命题 70.1（标准无限列模完备）。** $H_{\mathcal A}$ 对模范数完备，有限支撑列稠密。

**证明。** 若 $(x^{(k)})_{k\ge1}$ 为 Cauchy 列，则每个坐标由 $\|x_j^{(k)}-x_j^{(\ell)}\|\le\|x^{(k)}-x^{(\ell)}\|$ 可知收敛到 $x_j\in\mathcal A$。给定 $\varepsilon>0$，选 $K$ 使得 $k,\ell\ge K$ 时模距离不超过 $\varepsilon$。对固定 $k\ge K$ 及任意有限区间 $[m,n]$，先在这段坐标上令 $\ell\to\infty$，得
$$
\left\|\sum_{j=m}^n (x_j-x_j^{(k)})^*(x_j-x_j^{(k)})\right\|^{1/2}
\le\varepsilon.
$$
选择固定 $k=K$，再选 $m$ 充分大使 $x^{(K)}$ 的所有尾段模范数均不超过 $\varepsilon$。有限列模中的三角不等式给出 $x$ 的这些尾段模范数不超过 $2\varepsilon$。因 $\varepsilon$ 可任意小，非负平方和级数为范数 Cauchy，故 $x\in H_{\mathcal A}$。在第一条有限段不等式取 $m=1,n\to\infty$ 得 $\|x-x^{(k)}\|\le\varepsilon$ 对 $k\ge K$ 成立，证明完备性。

令 $P_N$ 截断到前 $N$ 个坐标。由级数收敛，$\|x-P_Nx\|^2=\|\sum_{j>N}x_j^*x_j\|\to0$，这同时证明有限支撑列稠密。

这里不能将条件减弱为“所有部分平方和范数有界”。例如 $\mathcal A=\ell^\infty(\mathbb N)$，取 $x_j$ 为在第 $j$ 个位置取一、其余取零的函数。每个非空有限部分平方和的范数都是一，尾段范数也总是一，因此这个列不属于 $H_{\mathcal A}$。

## 70.2　有限坐标角与紧算子的判据

标准列 $e_j$ 在第 $j$ 个位置为 $1$、其余为零。直接由内积可知 $P_N^*=P_N=P_N^2$，且 $P_N=\sum_{j=1}^N\theta_{e_j,e_j}$。于是 $P_N$ 是模紧算子，范数为 $1$。设 $T\in\mathcal L(H_{\mathcal A})$；截断角 $P_NTP_N$ 可看作只在前 $N$ 个坐标有矩阵块的算子，通过命题 68.4 属于 $\mathcal K(H_{\mathcal A})$，具体地，
$$
P_N T P_N=\sum_{i,j\le N}\theta_{e_i t_{ij},e_j},
\qquad t_{ij}=(Te_j)_i.
$$

**定理 70.2（模紧性等价于有限角范数逼近）。** 对 $T\in\mathcal L(H_{\mathcal A})$，以下四个条件等价：

1. $T\in\mathcal K(H_{\mathcal A})$；
2. $\|T-P_NTP_N\|\to0$；
3. $\|(1-P_N)T\|\to0$；
4. $\|T(1-P_N)\|\to0$。

**证明。** 对秩一算子，$P_N\theta_{x,y}=\theta_{P_Nx,y}$、$\theta_{x,y}P_N=\theta_{x,P_Ny}$，由秩一范数上界和逐向量收敛可知左右误差范数趋零。对有限和成立，并因 $\|1-P_N\|\le1$，结论可由范数逼近推广到整个 $\mathcal K(H_{\mathcal A})$。这已给出 1 推出 3 和 4；再由
$$
T-P_NTP_N=(1-P_N)T+P_NT(1-P_N)
$$
得到 2。任意 $P_NTP_N$ 都模紧，由理想范数闭性则 2 推出 1。若 3 成立，则 $P_N T$ 为模紧且范数趋于 $T$，故推出 1；若 4 成立，同理用 $TP_N$。注意 3 或 4 中任一侧单独成立就足够，这用到了 $T$ 可伴随以及模紧算子形成双边理想。

因此 $\mathcal K(H_{\mathcal A})$ 可等距地识别为有限矩阵角 $M_N(\mathcal A)$ 的范数闭并，嵌入方式为添零矩阵块，并非添单位。每个有限角的范数，与在 $\mathcal A^N$ 上的算子范数相同：限制给一个方向，另一个方向由截断投影的收缩性得出。

## 70.3　对角算子与单边移位

**命题 70.3（有界对角列的紧性）。** 若 $b_j\in\mathcal A$ 且 $M=\sup_j\|b_j\|<\infty$，则
$$
D_b(x_1,x_2,\ldots)=(b_1x_1,b_2x_2,\ldots)
$$
是可伴随算子，伴随为 $D_{(b_j^*)}$，范数为 $M$。它模紧当且仅当 $\|b_j\|\to0$。

**证明。** 每个 $b_j^*b_j\le M^2 1$，因此有限尾段有
$$
0\le\sum_{j=m}^n x_j^*b_j^*b_jx_j
\le M^2\sum_{j=m}^n x_j^*x_j .
$$
范数单调性确保像列属于标准模且 $\|D_b\|\le M$。伴随式可先在有限支撑列核对，再利用有界性延拓；在 $e_j$ 上测试得到反向范数界。$D_b-P_ND_bP_N$ 正是前 $N$ 项置零后的对角算子，范数为 $\sup_{j>N}\|b_j\|$，定理 70.2 给出充要条件。

特别地，恒等算子不模紧：$\|(1-P_N)1\|=1$。尽管 $P_Nx\to x$ 对每个 $x$ 成立，并不意味着 $P_N$ 算子范数收敛到恒等算子。

右移 $S(x_1,x_2,\ldots)=(0,x_1,x_2,\ldots)$ 保持内积，其伴随为左移（从第二坐标开始），并有
$$
S^*S=1,\qquad SS^*=1-\theta_{e_1,e_1}.
$$
这里 $1$ 是模恒等算子。它不是模紧，因为若 $S$ 模紧，则 $S^*S$ 也模紧，与上述结论矛盾。模紧理想的商中，右移的像却成为酉元：两份缺陷均已落在理想中。

## 习题

[查看本章题解](SOLUTIONS.md#第七十章)

<div data-mb-exercise="ch70-ex01">

**练习 70.1（几何列的模范数）。** 令 $x_j=2^{-j}1$，$j\ge1$。证明 $x\in H_{\mathcal A}$，求 $\|x\|$ 和 $\|x-P_Nx\|$。

</div>

<div data-mb-exercise="ch70-ex02">

**练习 70.2（对角态的有限逼近误差）。** 设 $b_j=(1+j)^{-1}1$。求 $\|D_b\|$、$\|D_b-P_N D_b P_N\|$，然后改为 $b_j=(-1)^j1$ 重新计算并判断紧性。

</div>

<div data-mb-exercise="ch70-ex03">

**练习 70.3（移位截断的差别）。** 对右移 $S$ 和 $N\ge1$，求 $\|S-P_NS P_N\|$，并说明 $P_N S P_Nx$ 是否逐向量收敛到 $Sx$。

</div>

<div data-mb-exercise="ch70-ex04">

**练习 70.4（坐标矩阵单位）。** 令 $F_{ij}(a)=\theta_{e_i a,e_j}$。证明 $F_{ij}(a)^*=F_{ji}(a^*)$、$F_{ij}(a)F_{k\ell}(b)=\delta_{jk}F_{i\ell}(ab)$，求 $\|F_{ij}(a)\|$。

</div>

<div data-mb-exercise="ch70-ex05">

**练习 70.5（为什么元素有界不够）。** 在 $\mathcal A$ 上考察形式无限矩阵，其第一行每项都是 $1$，其余位置均为零。证明它虽然能作用于有限支撑列且所有元素范数至多一，却没有有界的模算子延拓至 $H_{\mathcal A}$。

</div>
