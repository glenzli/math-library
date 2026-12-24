# 第四十章　A 型 Kostant 公式：在正根堆里数一个权

Weyl 特征标公式把一个不可约表示写成两个交替行列式的比。它能迅速给出整个表示的维数，但若只问某一个权出现几次，先做完整的多项式除法就显得绕。分母其实有一个更适合读取单项的分解：每个正根给一条几何级数，问指定权的系数，变成问某个差向量可用几份正根凑出。分子要求对这些答案带符号求和。抵消不是计算误差；在三维对称幂这样最简单的例子里，同一个权的计数也会先得到二，再减去一。

## 40.1　正根和有穷的分拆计数

在 $\mathbb C$ 上考察 $GL_r$ 的有限维有理表示，允许对角权含负整数。最高权 $\lambda=(\lambda_1,\ldots,\lambda_r)$ 满足 $\lambda_1\ge\cdots\ge\lambda_r$，允许负部件。记 $L_\lambda$ 为对应不可约表示，$m_\lambda(\mu)$ 为整权 $\mu$ 的重数。若有负部件，整体添足够多的整数可使 $\lambda$ 成为分拆，再乘行列式的负幂来还原，故第二十章的 Weyl 特征标公式仍适用。

记 $\varepsilon_i$ 为第 $i$ 个坐标权，取正根为 $\varepsilon_i-\varepsilon_j$（$i<j$），简单根为 $\alpha_i=\varepsilon_i-\varepsilon_{i+1}$。对整向量 $\beta$，令 $K_r(\beta)$ 为下式的非负整数解数：
$$
\sum_{i<j}k_{ij}(\varepsilon_i-\varepsilon_j)=\beta,\qquad k_{ij}\ge0 .
\tag{40.1}
$$
若 $\beta$ 不在正根非负整数锥内，取值为零。每条正根是相邻简单根之和，且高度（简单根系数和）至少为一。给定 $\beta$ 时，$\sum k_{ij}$ 因而被它的高度界住，所以 (40.1) 的方案有限，且 $K_r(0)=1$。

这里的“分拆”只记每种根用多少次，同一种根内部不排序；对不同正根，也不额外将它们的摆放顺序算成不同方案。

## 40.2　从分母只展开需要的方向

写 $\rho=(r-1,r-2,\ldots,0)$，对任意整权 $\eta$ 记交替式
$$
a_\eta(x)=\sum_{w\in S_r}\operatorname{sgn}(w)x^{w\eta}.
$$
与常见的半正根和相比，这份 $\rho$ 只差一个置换不动的常向量，足以直接用整数 Laurent 单项式。Weyl 公式为 $\operatorname{ch}L_\lambda=a_{\lambda+\rho}/a_\rho$。对分母的 Vandermonde 分解给
$$
a_\rho(x)=x^\rho\prod_{i<j}(1-x^{-(\varepsilon_i-\varepsilon_j)}).
$$

**定理 40.1（A 型 Kostant 权重数公式）。** 对任意整权 $\mu$，
$$
m_\lambda(\mu)=
\sum_{w\in S_r}\operatorname{sgn}(w)
K_r\bigl(w(\lambda+\rho)-(\mu+\rho)\bigr).
\tag{40.2}
$$

**证明。** 将每个分母因子的逆按负根方向展开，得到
$$
\prod_{i<j}(1-x^{-(\varepsilon_i-\varepsilon_j)})^{-1}
=\sum_{\beta}K_r(\beta)x^{-\beta}.
$$
这是沿负根锥的形式级数：固定 $\beta$ 的系数只是 (40.1) 的有限和，不需要给 $x$ 选任何收敛域。在形式级数中每个几何级数确与相应因子相消；再乘分子只有有限个指数平移，所以每个指定系数也仍有限。代入 Weyl 公式，分子的 $w$ 项在分母外因子 $x^\rho$ 除去后，从指数 $w(\lambda+\rho)-\rho$ 向负根方向展开。它要落到 $\mu$，所减去的向量就必须是 $w(\lambda+\rho)-(\mu+\rho)$。把带符号的系数相加即得 (40.2)。$\square$

如果 $\sum\lambda_i\ne\sum\mu_i$，每项的待分拆向量坐标和均不为零，故该权重数为零。这是用公式时可以先剪掉的第一类项。

## 40.3　三坐标时，正根分拆只剩一个自由整数

当 $r=3$ 时正根只有 $\alpha_1,\alpha_2,\alpha_1+\alpha_2$。对总和为零的 $\beta=(\beta_1,\beta_2,\beta_3)$，写
$$
\beta=s\alpha_1+t\alpha_2,\qquad s=\beta_1,\quad t=-\beta_3.
$$
若 $\alpha_1+\alpha_2$ 用 $k$ 份，其余两根只可分别用 $s-k,t-k$ 份。因此
$$
K_3(\beta)=
\begin{cases}
1+\min(s,t),&s,t\ge0,\\
0,&\text{其他情形}.
\end{cases}
\tag{40.3}
$$
这给一个便捷的逐项筛法：给定 $\mu+\rho$，置换后的 $\lambda+\rho$ 的第一坐标不得比它小，第三坐标不得比它大，其余的项马上扔掉。

**例 40.2（对称三次幂中的一次真实抵消）。** 取 $\lambda=(3,0,0)$ 和 $\mu=(1,1,1)$。两个平移权为 $(5,1,0)$ 及 $(3,2,1)$。置换后第一坐标至少为三，必取五；第三坐标至多为一，可取零或一。只有两项：恒等置换给 $(s,t)=(2,1)$，贡献 $+2$；交换后两坐标给 $(s,t)=(2,0)$，贡献 $-1$。所以重数为一，与 $\operatorname{Sym}^3\mathbb C^3$ 的单项式 $x_1x_2x_3$ 只有一份一致。

**例 40.3（伴随型的零权）。** 取 $\lambda=(2,1,0)$，它是 $\mathfrak{sl}_3$ 的伴随表示乘一份行列式，零权相应移到 $\mu=(1,1,1)$。此时平移最高权为 $(4,2,0)$；要通过首、末坐标筛法，只能保留 $(4,2,0)$ 本身，得到 $(s,t)=(1,1)$ 和重数二。这与无迹对角子空间为二维一致。

## 习题

<div data-mb-exercise="ch40-ex01">

将 $(3,-1,-2)$ 写成 A₂ 的简单根组合，列出其所有正根分拆。再说明 $(1,2,-2)$ 的正根分拆数为何为零，即使第一项为正、末项为负。

</div>

<div data-mb-exercise="ch40-ex02">

从 (40.2)–(40.3) 推出：在 $\operatorname{Sym}^d\mathbb C^3$ 中，任意非负整数权 $(a,b,c)$ 若满足 $a+b+c=d$，其重数都为一。要求写出哪些置换可能有贡献。

</div>

<div data-mb-exercise="ch40-ex03">

对于 $\lambda=(4,2,0)$，用 (40.2) 求权 $(2,2,2)$ 与 $(4,2,0)$ 的重数，分别指出哪些交替项非零。

</div>

<div data-mb-exercise="ch40-ex04">

在 $GL_2$ 中，用 (40.2) 推出 $L_{(a,b)}$（$a\ge b$）的任意权重数。若 $\mu=(u,v)$ 与 $\lambda$ 同总和，将答案写成对 $u$ 的区间判定。

</div>

<div data-mb-exercise="ch40-ex05">

对整数 $c$，证明将 $\lambda$ 和 $\mu$ 同时平移 $c(1,\ldots,1)$ 不改变 (40.2) 的各项。再解释这和张量乘行列式的 $c$ 次幂怎样对应。

</div>
