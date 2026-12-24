# 第二十五章　逐列反解精度矩阵：CLIME 的误差与选边

知道某个优化问题有唯一解，不等于知道它的某一条边估得准。反过来，只要对样本协方差的每个元素有统一误差界，就能在尚未求出样本逆矩阵时，把「近似反解」做成逐列的小问题。本章把这种反解的误差一路传到精度条目、选边和谱误差，并逐一说明：得到一张对称矩阵、不引入假边、保持正定，是三个需要分别验证的性质。

## 25.1　用列约束代替把样本矩阵真的求逆

设总体协方差 $\Sigma\succ0$，精度 $\Omega=\Sigma^{-1}$。记 $\|A\|_{\max}=\max_{ij}|A_{ij}|$、$\|A\|_{1,\mathrm{col}}=\max_j\sum_i|A_{ij}|$。假定已知 $\|\Omega\|_{1,\mathrm{col}}\le M$ 的界，并在事件
$$
\|S-\Sigma\|_{\max}\le\delta
\tag{25.1}
$$
上作确定性分析。固定 $\lambda\ge M\delta$，对每列 $j$ 解
$$
\widehat c_j\in\mathop{\arg\min}_{c\in\mathbb R^d}\|c\|_1
\quad\text{使 }\ \|Sc-e_j\|_\infty\le\lambda.
\tag{25.2}
$$
$e_j$ 是第 $j$ 个坐标向量。这是 CLIME 的列问题，绝对值可以用辅助变量改写成线性规划。把各列拼为 $C$ 后，令 $B$ 对称：对 $i<j$ 在 $C_{ij},C_{ji}$ 中选绝对值较小的那个赋给两个位置（并列时定下任一共同选择），对角不变。

**定理 25.1（反解的逐元素误差）。** 在 (25.1) 上，(25.2) 可解，并有
$$
\|C-\Omega\|_{\max}\le e,\qquad
\|B-\Omega\|_{\max}\le e,\qquad e=2M\lambda.
\tag{25.3}
$$

**证明。** 真列 $\omega_j$ 满足 $\Sigma\omega_j=e_j$，偏离的每一项都由 $\|S-\Sigma\|_{\max}\|\omega_j\|_1\le\delta M$ 控制，所以可行。而把可行域限制在 $\|c\|_1\le\|\omega_j\|_1$ 后是闭且有界，故能取到最小值，且 $\|\widehat c_j\|_1\le M$。于是
$$
\|\Sigma C-I\|_{\max}
\le \|SC-I\|_{\max}+\|(S-\Sigma)C\|_{\max}
\le\lambda+\delta M\le2\lambda.
$$
左乘 $\Omega$ 恢复 $C-\Omega$；$\Omega$ 对称，最大行绝对和也是 $\|\Omega\|_{1,\mathrm{col}}\le M$，故逐项误差至多 $2M\lambda$。在对称化时两个候选都与同一个 $\Omega_{ij}=\Omega_{ji}$ 相差至多 $e$，选择其中任一不破坏界。

## 25.2　即便方向很多，也可逐条控制协方差误差

**命题 25.2（已知中心的高斯样本）。** 设 $X_i$ 独立来自 $N(0,\Sigma)$，$S=n^{-1}\sum_i X_iX_i^\top$，且 $\max_j\Sigma_{jj}\le B_0$。令 $x=\log(4d^2/\eta)$，$0<\eta<1$。则取
$$
\delta=B_0\left(2\sqrt{x/n}+2x/n\right)
$$
可使 (25.1) 以至少 $1-\eta$ 的概率成立。

**证明。** 对任一坐标对，把样本协方差写成 $X_{i,j}+X_{i,k}$ 与 $X_{i,j}-X_{i,k}$ 两种读数平方均值之差再除以四。设两个总体方差为 $v_+,v_-$，则 $v_++v_-=2(\Sigma_{jj}+\Sigma_{kk})\le4B_0$；零方差的作用项恰为零。其余每项平方均值除以方差服从 $\chi_n^2/n$。若 $V\sim\chi_n^2$，则
$$
\log\mathbb E e^{t(V-n)}\le\frac{nt^2}{1-2t}\ (0<t<1/2),\qquad
\log\mathbb E e^{-t(V-n)}\le nt^2\ (t>0).
$$
第一式由 $-\log(1-u)-u\le u^2/[2(1-u)]$ 得到，第二式由 $u-\log(1+u)\le u^2/2$ 得到。指数 Markov 分别取 $t=\sqrt x/(\sqrt n+2\sqrt x)$ 和 $t=\sqrt{x/n}$，给两侧失败概率各至多 $e^{-x}$，两侧共用偏差上界 $2\sqrt{nx}+2x$。对所有有序坐标对的两个符号作联合界（至多 $2d^2$ 项）后，对每个条目相加误差再除以四，得到所述 $\delta$。

## 25.3　控制边和控制矩阵是两步

在 $B$ 上把满足 $|B_{ij}|\le e$ 的非对角元置零，其余和对角元不动，得到对称矩阵 $T$。如果总体 $\Omega_{ij}=0$，由 (25.3) 该边必被删除；如果 $|\Omega_{ij}|>2e$，则 $|B_{ij}|>e$ 且其符号与真值相同。较弱的真边可以保留也可以丢失。置零的条目有 $|\Omega_{ij}|\le|B_{ij}|+|B_{ij}-\Omega_{ij}|\le 2e$，因此 $\|T-\Omega\|_{\max}\le2e$。

若 $\Omega$ 每行至多有 $s$ 个非零元（含对角），由于没有引入假边，误差矩阵每行也至多有 $s$ 项非零。于是
$$
\|T-\Omega\|_{\mathrm{op}}\le 2se.
\tag{25.4}
$$
例如取任一单位特征向量中绝对值最大的坐标，沿该坐标用绝对行和控制特征值的绝对值，就得此式。如果 $2se<\lambda_{\min}(\Omega)$，$T$ 还必为正定；若不满足，逐元素结论本身不保证正定。该设计与[图形 Lasso](24_graphical_lasso_duality_and_exact_blocks.md)不同，后者把正定性直接写进模型，但本章并未用 CLIME 的误差结论替它作逐边保证。

## 习题

<div data-mb-exercise="ch25-ex01">

取 $M=2,\delta=0.01,\lambda=M\delta,s=3$。求逐元素误差界、必恢复的非零边阈值、谱误差界。若 $\lambda_{\min}(\Omega)\ge0.6$，阈值估计是否必正定？

</div>

<div data-mb-exercise="ch25-ex02">

令 $S=I_d$。对 $0\le\lambda<1$ 求 (25.2) 的每列解；若 $\lambda\ge1$，哪一个可行点会使目标最小？

</div>

<div data-mb-exercise="ch25-ex03">

假设 (25.3) 的 $e=0.05$。一个估计条目的绝对值正好是 $0.05$ 时，应否保留？分别举一个真边为 $0.09$ 但会被删除的允许误差，以及真边为 $0.11$ 时必保留的理由。

</div>

<div data-mb-exercise="ch25-ex04">

将任意矩阵 $C=\begin{pmatrix}1&2\\3&1\end{pmatrix}$ 按 (25.2) 后的对称化规则处理，结果是否正定？这个例子说明了什么，又没有说明什么？

</div>

<div data-mb-exercise="ch25-ex05">

若 $d=n^2$、$\eta=n^{-2}$、$B_0$ 与 $M$ 一致有界，取 $\lambda=M\delta$，且 $s\le n^{1/5}$。求 (25.4) 的误差阶。再假设 $\lambda_{\min}(\Omega)$ 有共同正下界，能否保证正定的概率趋一？

</div>

## 延伸阅读

[Cai、Liu 与 Luo 的 CLIME 论文](https://arxiv.org/abs/1102.2233) 研究按列受约束的稀疏精度估计，包括矩阵范数误差和图选择。这里将确定性列界、一个高斯样本事件、阈值后的谱界分开推导。
