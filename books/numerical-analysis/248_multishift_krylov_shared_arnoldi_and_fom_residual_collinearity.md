# 第二百四十八章 多移位 Krylov 方法：共用 Arnoldi 关系与重启残量共线性

计算有理逼近、矩阵函数或一族参数系统时，常需要反复求解 $(A+\sigma I)x=b$，其中各方程的矩阵只差一个标量移位。若每个系统都从头建立 Krylov 基，会重复许多相同的矩阵作用。本章给出移位不变性、共享的小矩阵求解，以及为什么重启不一定能保留这种共用能力。

## 248.1 移位不变性只来自多项式空间

设 $A\in\mathbb C^{n\times n}$，$v\in\mathbb C^n$ 非零，$\sigma\in\mathbb C$。由于 $A$ 和 $I$ 可交换，二项式展开给出

$$
(A+\sigma I)^jv=\sum_{i=0}^j\binom ji\sigma^{j-i}A^i v .
$$

因此 $\mathcal K_m(A+\sigma I,v)\subseteq\mathcal K_m(A,v)$。反过来写 $A=(A+\sigma I)-\sigma I$，同样得到反包含，故

$$
\mathcal K_m(A+\sigma I,v)=\mathcal K_m(A,v).
$$

这一结论不依赖 $A$ 或移位矩阵的可逆性，也不依赖正规性和谱的分布。若在同一批移位系统中初始残量恰为 $r_{0,\sigma}=\beta_\sigma v_1$，其中 $\|v_1\|_2=1$，各 $\beta_\sigma$ 可以是复数（零表示已解），就可共享从 $v_1$ 构造的 Arnoldi 基。若多个右端和初值使实际初始残量不再共线，则这个单基论证不能直接使用；可以另行考虑上一章的块搜索。

## 248.2 一个 Arnoldi 关系，多份小问题

从 $v_1$ 作未终止的 Arnoldi，得到

$$
AV_m=V_{m+1}\overline H_m,\qquad
\overline H_m=\begin{pmatrix}H_m\\h e_m^*\end{pmatrix},\qquad
V_{m+1}^*V_{m+1}=I .
$$

记 $\overline I_m$ 为 $m+1$ 行、$m$ 列的矩阵，由 $m$ 阶单位阵及末行零组成。由于 $V_m=V_{m+1}\overline I_m$，对于任意移位都有

$$
(A+\sigma I)V_m=V_{m+1}(\overline H_m+\sigma\overline I_m).
$$

于是候选 $x_\sigma=x_{0,\sigma}+V_m y_\sigma$ 的原残量为

$$
r_\sigma=V_{m+1}
\left[\beta_\sigma e_1-(\overline H_m+\sigma\overline I_m)y_\sigma\right].
$$

多移位 GMRES 可在这个相同的大基上分别极小化每个小残量的二范数。若 Arnoldi 外部和内部次对角元均非零，加入对角移位不改变这些次对角元，所以扩展矩阵依然满列秩，每个小最小二乘解唯一。矩阵向量乘法由共享基承担，剩下的是针对不同移位的 Hessenberg 小问题及不同解向量的恢复。要得到完整近似解可能仍需存储基或重建方向，这与是否共享矩阵作用是不同的计算资源问题。

若 Arnoldi 完全终止，则使用方块 $H_m$ 表示其不变空间。只要某个移位原矩阵可逆，它限制在同一不变空间上也是可逆的，并且初始残量位于其中，从而可在该空间内精确求解对应方程。

## 248.3 多移位 FOM 为什么天然保持重启共线性

FOM 对第 $\sigma$ 个系统选择 $y_\sigma$ 满足

$$
(H_m+\sigma I)y_\sigma=\beta_\sigma e_1 .
$$

假设该移位压缩矩阵可逆。由上节的原残量公式，残量的前 $m$ 个基坐标全部为零，只剩外部 Arnoldi 方向：

$$
r_\sigma=-h(e_m^*y_\sigma)v_{m+1}.
$$

所以所有活动移位残量都共线于 $v_{m+1}$，允许在重启时仍使用同一个起始基向量；各移位只需记录新的标量 $\beta'_\sigma=-h e_m^*y_\sigma$。若某个标量为0，其方程已经得到零残量，可从下一轮移位集合中去掉。

这种共线性即使在 $A$ 高度非正规或移位为复数时也成立，因为它直接来自正交投影方程，并未用到谱分解。适用条件是各个小方程有相应的解；例如在压缩矩阵可逆情况下，若有 $\sigma_{\min}(H_m+\sigma I)\ge a_\sigma>0$，则

$$
|\beta'_\sigma|\le |h|\,|\beta_\sigma|/a_\sigma .
$$

这是残量放大或缩小的一种保守证书，不过 FOM 残量并不自动随步数非增。若某个移位使小方程奇异，更不能直接继续三角反代。比如 $A=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，$v_1=e_1$，移位 $\sigma=0$。原矩阵可逆，第一步压缩矩阵 $H_1$ 却为零。需要选择独立的保护措施（例如对这个移位改用小最小二乘或重新建立搜索），而不是从其他移位成功的结果推断它也成功了；例外移位采用不同残量方向后，共用下一轮基的条件必须重新检查。

## 248.4 多移位 GMRES 不会自动保持残量共线

同一轮共享 Arnoldi 基并不意味着下一轮仍可共享。GMRES 对每个移位极小化原残量范数，对应小残量正交于各自的 $\overline H_m+\sigma\overline I_m$ 的值域。不同移位的这些值域一般不同，因此其最优残量方向也可能不同。

一个可手算的例子是 $A=\operatorname{diag}(1,2)$、两个移位 $\sigma=0,1$、共同初始残量 $r_0=(1,1)^T$。一步 GMRES 的校正是 $\alpha_\sigma r_0$。平方残量最小化给

$$
\alpha_0=\frac{1+2}{1^2+2^2}=\frac35,\qquad
\alpha_1=\frac{2+3}{2^2+3^2}=\frac5{13}.
$$

两个最终残量分别为

$$
r_0^{(1)}=(2/5,-1/5)^T,\qquad
r_1^{(1)}=(3/13,-2/13)^T .
$$

它们的二维行列式非零，故不共线。重启长度1时若仍坚持每个移位独立的 GMRES 最优值，就不能直接为下一轮使用一个共同起始向量。若希望强制共线，需要在某些移位上引入额外约束并重新验证跨移位的小方程是否可解；也可以为不同残量分组、采用块 Krylov 或分别启动。不能把一次迭代中的移位不变性当作任意重启策略的无条件成立证明。

另外，固定左或右预条件的一般移位矩阵未必还具有 $K+\sigma I$ 的共同形式。例如左预条件后是 $M^{-1}A+\sigma M^{-1}$，除非具有额外结构，否则前述关于标量单位阵的二项式证明不能直接使用。这是设计多移位预条件器时必须保留的条件。

## 248.5 有理矩阵函数中的残量误差预算

设需要计算部分分式形式的有理函数作用

$$
u=\omega_0 b+\sum_{j=1}^s\omega_j(A+\sigma_j I)^{-1}b,
$$

假设所有移位矩阵均可逆。若已获得近似解 $\widehat x_j$，对应真实残量 $r_j=b-(A+\sigma_j I)\widehat x_j$，则近似组合 $\widehat u=\omega_0 b+\sum_j\omega_j\widehat x_j$ 的误差满足

$$
\|u-\widehat u\|_2
\le\sum_{j=1}^s|\omega_j|\|(A+\sigma_j I)^{-1}\|_2\|r_j\|_2 .
$$

证明只需逐项代入 $\widehat x_j$ 的误差 $(A+\sigma_j I)^{-1}r_j$ 并用三角不等式。若 $A$ 是 Hermitian 矩阵，借助酉谱分解还可计算 $\|(A+\sigma_j I)^{-1}\|_2=1/\min_{\lambda\in\sigma(A)}|\lambda+\sigma_j|$；一般非正规矩阵则应使用可靠的最小奇异值下界或逆范数上界。若目标是某个非有理的矩阵函数 $f(A)b$，上述误差仅覆盖移位求解，仍需另外控制有理逼近与目标矩阵函数作用之间的误差。

在有限精度下，若实际基关系有误差 $AV_m=V_{m+1}\overline H_m+E$，并且每个初始残量满足 $r_{0,\sigma}=\beta_\sigma V_{m+1}e_1+d_\sigma$，则真实残量严格等于

$$
V_{m+1}[\beta_\sigma e_1-(\overline H_m+\sigma\overline I_m)y_\sigma]+d_\sigma-Ey_\sigma.
$$

因此共享的关系缺陷会乘以不同的移位系数；不同系统的残量误差预算仍可能相差很大。即使某个共享小残量极小，仍需结合本移位的系数、初始残量偏差和真实残量复核，再将其用于有理组合的误差认证。

## 习题

<div data-mb-exercise="ch248-ex01">

对任意矩阵 $A$、非零向量 $v$，将 $(A+2I)^2v$ 和 $(A+2I)^3v$ 展开为 $v,Av,A^2v,A^3v$ 的组合，并证明两个四步 Krylov 空间相同。这个结论要求 $A+2I$ 可逆吗？

</div>

<div data-mb-exercise="ch248-ex02">

设 $A=\operatorname{diag}(1,3)$、$v_1=(1,1)^T/\sqrt2$、两个移位为0和2，两方程初始残量均为 $v_1$。计算共享的一步 Arnoldi 关系及各移位的第一步 FOM 系数、残量，直接验证共线性。

</div>

<div data-mb-exercise="ch248-ex03">

设 $A=\operatorname{diag}(2,4)$，移位0与1，初始残量均为 $(1,1)^T$。求两次独立的一步 GMRES 最优系数及真实残量，证明它们不共线。

</div>

<div data-mb-exercise="ch248-ex04">

给定共享 Arnoldi 小压缩矩阵 $H_2=\begin{pmatrix}2&1\\1&3\end{pmatrix}$、外部系数 $h=1/2$。考虑移位 $-1$、初始标量 $\beta=2$，计算该移位的两步 FOM 小解与重启标量 $\beta'$。说明若改用 $-\lambda$，其中 $\lambda$ 是 $H_2$ 的任一特征值，逆矩阵公式会发生什么。

</div>

<div data-mb-exercise="ch248-ex05">

对实对称矩阵 $A$，已知所有特征值位于 $[2,5]$。两个移位为 $1,-1$，有理组合的权重分别为 $2,-3$，真实残量范数上界分别为 $10^{-6},2\cdot10^{-6}$。给出移位求解造成的合计矩阵函数作用误差上界。该界是否覆盖原函数的有理逼近误差？

</div>

[本章习题解答](SOLUTIONS.md#第二百四十八章)
