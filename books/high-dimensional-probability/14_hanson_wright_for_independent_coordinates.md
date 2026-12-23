# 第十四章　二次型中的交叉项，怎样拆成两组独立读数

一列互不相干的读数进入同一张二次权重表以后，输出里会同时出现平方和交叉乘积。平方项可以逐个读数控制，交叉项却常共用原变量：$X_1X_2$ 和 $X_1X_3$ 显然不能当成两条独立记录。也不能照搬高斯情形的对角化，旋转后的一批非高斯变量未必还能保持独立。本章改用一次随机的分组，把交叉乘积重写成跨两组的线性读数，再在指数矩里引入高斯辅助变量，保留下两个真正控制尾部的矩阵尺度。

## 14.1　哪些地方能照用次高斯独立和

设 $X=(X_1,\ldots,X_n)^\mathsf T$ 的分量独立、中心化，共同满足[第四章](04_subgaussian_sums_and_bernstein_bounds.md)的次高斯尺度条件
$$
\mathbb E e^{tX_i}\le e^{K^2t^2/2}\quad(t\in\mathbb R),\qquad K>0.
$$
不要求各坐标同分布或方差为一。$A$ 为确定实对称矩阵，记 $\|A\|_{\rm op}$ 为 Euclidean 算子范数、$\|A\|_F$ 为 Frobenius 范数。写中心化二次型为
$$
X^\mathsf TAX-\mathbb E X^\mathsf TAX
=D+O,\quad
D=\sum_i a_{ii}(X_i^2-\mathbb E X_i^2),\quad
O=\sum_{i\ne j}a_{ij}X_iX_j.
$$
不同坐标中心化且独立，所以 $O$ 期望为零。对角项的独立性还在，交叉项的逐项独立性已不存在。

**引理 14.1（对角指数矩）。** 若 $8K^2|s|\max_i|a_{ii}|\le1$，则
$$
\log\mathbb E e^{sD}\le64K^4s^2\sum_i a_{ii}^2.
$$

**证明。** 用第四章 (4.4) 的第一条及平方的中心化不等式，$p\ge2$ 时有
$\mathbb E|X_i^2-\mathbb EX_i^2|^p\le 2p!(4K^2)^p$。令 $u=4K^2|sa_{ii}|\le1/2$。按幂级数展开单项指数矩，先用这个矩界保证绝对收敛；一阶中心项为零，余下最多 $2\sum_{p\ge2}u^p\le4u^2$。取对数并利用独立性乘起各项，即得所列常数。

## 14.2　先随机分组，再用一个辅助积分

**引理 14.2（交叉项的指数矩）。** 若 $16K^4s^2\|A\|_{\rm op}^2\le1/2$，则
$$
\log\mathbb E e^{sO}\le16K^4s^2\|A\|_F^2.
\tag{14.1}
$$

**证明。** 取与 $X$ 独立的随机集合 $\Lambda$，每个坐标独立以 $1/2$ 的概率入组。固定 $X$，因每对 $i\ne j$ 以 $1/4$ 的概率满足 $i\in\Lambda,j\notin\Lambda$，
$$
O=4\mathbb E_\Lambda\bigl[X_\Lambda^\mathsf T B X_{\Lambda^c}\bigr],
\qquad B=A_{\Lambda,\Lambda^c}.
$$
指数函数的 Jensen 给 $\mathbb E_X e^{sO}\le\mathbb E_\Lambda\mathbb E_X e^{4sX_\Lambda^\mathsf T B X_{\Lambda^c}}$。对固定分组，条件于 $X_{\Lambda^c}$，内侧是独立坐标的线性和，故
$$
\mathbb E_{X_\Lambda}\bigl[e^{4sX_\Lambda^\mathsf T B X_{\Lambda^c}}\mid X_{\Lambda^c}\bigr]
\le \exp(8K^2s^2\|B X_{\Lambda^c}\|_2^2).
$$
令 $\theta=8K^2s^2$，取维数与 $BX_{\Lambda^c}$ 相同的独立标准高斯向量 $g$。对于任意确定向量 $v$，$\exp(\theta\|v\|^2)=\mathbb E_g e^{\sqrt{2\theta}g^\mathsf Tv}$。把这条恒等式代入，再条件于 $g$，对 $X_{\Lambda^c}$ 的独立线性和应用同一尺度界，得到
$$
\mathbb E_X e^{\theta\|B X_{\Lambda^c}\|_2^2}
\le \mathbb E_g e^{K^2\theta\|B^\mathsf T g\|_2^2}
=\prod_\ell (1-2K^2\theta\sigma_\ell(B)^2)^{-1/2}.
$$
末式只对辅助**高斯**作正交分解，$\sigma_\ell(B)$ 是 $B$ 的奇异值。由于 $B$ 是 $A$ 的坐标限制，$\|B\|_{\rm op}\le\|A\|_{\rm op}$，$\|B\|_F\le\|A\|_F$。所设的 $s$ 使各 $2K^2\theta\sigma_\ell(B)^2\le1/2$；用 $-\log(1-u)\le2u$，对数至多是 $16K^4s^2\|A\|_F^2$。与分组选法无关的这条界放回 $\mathbb E_\Lambda$，得到 (14.1)。若某一组为空，乘积为空积且交叉项是零，结论仍然成立。

## 14.3　两个矩阵尺度都不能被「维数」代替

**定理 14.3（Hanson–Wright 型二次集中）。** 在上述假设下，若 $A\ne0$，对 $t>0$ 有
$$
P\bigl(|X^\mathsf TAX-\mathbb E X^\mathsf TAX|\ge t\bigr)
\le 2\exp\!\left[-\min\left\{
\frac{t^2}{640K^4\|A\|_F^2},
\frac{t}{32K^2\|A\|_{\rm op}}
\right\}\right].
\tag{14.2}
$$
若 $A=0$ 则误差恒为零。这里给的是一组可追溯到证明的常数，不声称最佳。

**证明。** $D$ 与 $O$ 一般不独立，用 Cauchy–Schwarz 代替指数矩相乘：
$$
\mathbb E e^{s(D+O)}
\le(\mathbb E e^{2sD})^{1/2}(\mathbb E e^{2sO})^{1/2}.
$$
若 $|s|\le1/(16K^2\|A\|_{\rm op})$，两个 $\pm2s$ 都进入引理允许的区间；对角最大绝对值不超过算子范数。由两引理，
$\log\mathbb E e^{s(D+O)}\le160K^4\|A\|_F^2s^2$。
记二次系数为 $a=160K^4\|A\|_F^2$，参数半宽为 $b=1/(16K^2\|A\|_{\rm op})$。Chernoff 上尾取 $s=\min\{t/(2a),b\}$，有 $as^2\le st/2$，因此上尾至多 $e^{-\min(t^2/(4a),bt/2)}$。对负的二次型再做一次，得到 (14.2)。

$\|A\|_F^2$ 是各平方奇异值相加，衡量许多方向合起来的波动；$\|A\|_{\rm op}$ 是最大奇异值，决定可用指数参数的范围。即使每个边际很温和，独立性也不能删：若全体坐标都是同一个标准正态 $G$，取到全一方向的单位投影 $A$，两个范数都为 $1$，却有 $X^\mathsf TAX=nG^2$，波动与 $n$ 同阶。

现代解耦证明及更一般的次高斯表述见 [Rudelson 与 Vershynin（2013）](https://doi.org/10.1214/ECP.v18-2865)；[下一章](15_quadratic_energy_and_random_sign_trace.md)用这两个范数读矩阵能量，并从便宜的随机读数估计矩阵的迹。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 若矩阵 $M$ 不对称，说明二次型只看见它的对称部分；比较该部分的两个范数与 $M$ 的范数，推出 (14.2) 仍可用 $M$ 的范数写一个上界。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 若 $A$ 是对角矩阵，$X_i$ 是独立的公平正负号，中心化二次型等于什么？改用独立标准正态时，求二次型的方差。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 用 $m$ 个 $2\times2$ 对角块 $\left(\begin{smallmatrix}0&1/2\\1/2&0\end{smallmatrix}\right)$ 组成 $A$，令 $X$ 由 $2m$ 个独立公平符号构成。求二次型的分布表示和方差；将两个矩阵范数代入 (14.2)，比较直接对符号和使用 Hoeffding 估计的结果。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 令所有 $X_i=G$，而 $G$ 是标准正态。明确写出对应的全一方向投影矩阵，证明在偏差 $n/2$ 处 (14.2) 若仍被使用会产生矛盾。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 对 $n=2$ 的固定向量 $(x_1,x_2)$，将 $\Lambda$ 的四个可能性逐个列出，验证交叉部分的分组恒等式。为什么这一步不能把原矩阵的对角项也带进去？

</div>
