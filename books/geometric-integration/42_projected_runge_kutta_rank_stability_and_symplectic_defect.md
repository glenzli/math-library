# 第四十二章　投影 Runge–Kutta 法的低秩结构、稳定性与辛形式亏损

上章的 Hamilton 线积分法可以在曲线次数固定时增加积分节点，以精确保持越来越高次的多项式 Hamilton 函数。表面上看，这就像使用了越来越多阶段的 Runge–Kutta 公式，似乎线性稳定函数的分母次数也会提高。本章把全部阶段写成两份矩阵的乘积，证明真正决定非线性阶段数和线性稳定函数的仍是曲线次数。随后用 Legendre 基函数的积分递推算出 Runge–Kutta 辛条件的精确缺失项，并在一个简单的一自由度 Hamilton 系统上证实：能量精确守恒与保辛并不是一件事。

## 42.1 阶段表的低秩分解

沿用[第四十一章](41_legendre_projected_line_integral_and_polynomial_energy.md)的 $k\ge s$、$P_\ell,c_i,b_i,I_\ell$。定义矩阵

$$
\mathcal P_{i,\ell}=P_\ell(c_i),\qquad
\mathcal I_{i,\ell}=I_\ell(c_i),\qquad
B=\operatorname{diag}(b_1,\ldots,b_k),
$$

其中 $i=1,\ldots,k$、$\ell=0,\ldots,s-1$，$\mathcal P,\mathcal I$ 皆为 $k\times s$。由 (41.2) 和 (41.4) 得到通常形式的 Runge–Kutta 表

$$
\boxed{A=\mathcal I\mathcal P^TB,\qquad b=B\mathbf1.}
\tag{42.1}
$$

的确 $Y_i=y_0+h\sum_j a_{ij}f(Y_j)$，$y_1=y_0+h\sum_i b_i f(Y_i)$。虽然这里写出了 $k$ 组阶段未知量，$A$ 的秩恰为 $s$。因为 $\mathcal P^TB\mathcal P=I_s$，所以 $\mathcal P^TB$ 满行秩。若 $\mathcal I v=0$，则 $W(\tau)=\sum_{\ell=0}^{s-1}v_\ell I_\ell(\tau)$ 是次数至多 $s$ 的多项式，在 $0$ 以及 $k$ 个互异内点处均为零。因 $k\ge s$，零点至少 $s+1$ 个，只能恒零。求导后正交多项式的线性无关性给 $v=0$，所以 $\mathcal I$ 满列秩。两者乘积因前者的像为整个 $s$ 维空间，秩即为 $s$。

这从线性代数角度解释为何求积节点数可以与真正的隐式非线性未知数数量分离。并不意味着每一步的函数评价只有 $s$ 次：实际仍需要在 $k$ 个节点处计算 $f$，只是它们由 $s$ 组曲线系数统一决定。

## 42.2 线性稳定函数对 $s$ 的依赖及关于 $k$ 的不变性

对标量测试方程 $y'=\lambda y$，记 $z=h\lambda$，仍可用归一化曲线 $V(\tau)=y_0+\sum_\ell I_\ell(\tau)\alpha_\ell$（这里 $\alpha=h\gamma$，把步长直接吸进系数）。阶段线性方程给

$$
\alpha=z\mathcal P^TB(\mathbf1 y_0+\mathcal I\alpha)
=z e_0 y_0+zG_s\alpha,
\qquad G_s=\mathcal P^TB\mathcal I ,
\tag{42.2}
$$

其中 $e_0=(1,0,\ldots,0)^T$，第一等式使用 $\sum_i b_iP_\ell(c_i)=\delta_{\ell0}$。每个 $G_s$ 元素为

$$
(G_s)_{\ell j}=\sum_i b_iP_\ell(c_i)I_j(c_i)
=\int_0^1P_\ell(t)I_j(t)\,dt.
\tag{42.3}
$$

等式成立是因为被积多项式次数不超过 $2s-1\le2k-1$。右端与 $k$ 完全无关。端点只取第一系数 $y_1=y_0+\alpha_0$，故

$$
\mathcal R_{k,s}(z)=1+z e_0^T(I_s-zG_s)^{-1}e_0.
\tag{42.4}
$$

这个表达起初在零附近成立，再视为同一有理函数。从 $k=s$ 时退化为 Gauss 配点，结合[第四十章](40_gauss_pade_stability_and_oscillator_phase_lag.md)的结论，它就是 $s$ 阶段 Gauss 的 $[s/s]$ Padé 逼近，故对所有 $k\ge s$ 完全一样。由于仿射的节点残差计算仍取积分，上一章练习中的一般仿射情形也具有这种节点数独立性（矩阵算子代替标量，仍限于可解分支）。

此外，《矩阵行列式引理》的矩形版本 $\det(I_k-z\mathcal I\mathcal P^TB)=\det(I_s-z\mathcal P^TB\mathcal I)$ 给阶段解算矩阵的行列式与 $k$ 无关。从第四十章 Gauss 在闭左半平面的可逆性，可知对 $\operatorname{Re}z\le0$，所有 $k\ge s$ 的线性阶段方程均可解；并且 $\lvert\mathcal R_{k,s}(z)\rvert\le1$。在测试振子 $z=ih\omega$ 上，它的模精确一，且相位误差仍按 $s$ 阶段 Gauss 的公式给出。这些结论并不要求其一般非线性一步映射保辛。由于 Padé 与指数的首个非零差在 $z^{2s+1}$，结合上一章一般自治问题的局部误差，整个方法的通常阶数恰为 $2s$；增加 $k$ 不会把一般阶数变成 $2k$。

## 42.3 Legendre 积分递推与辛条件亏损

记 $\xi_j=1/[2\sqrt{4j^2-1}]$（$j\ge1$）。对平移正交归一 Legendre 多项式，有

$$
I_0(t)=\frac12 P_0(t)+\xi_1P_1(t),
\qquad
I_j(t)=\xi_{j+1}P_{j+1}(t)-\xi_jP_{j-1}(t)\quad (j\ge1).
\tag{42.5}
$$

可从标准 Legendre 多项式 $L_j$ 的导数差公式 $(2j+1)L_j=(L_{j+1}-L_{j-1})'$ 推导：作 $x=2t-1$ 代换，用 $P_j(t)=\sqrt{2j+1}\,L_j(2t-1)$，并注意 $L_{j+1}(-1)=L_{j-1}(-1)$ 使积分下限项消去。这里的导数公式也可由 Rodrigues 公式求导得到。$j=0$ 时直接由 $P_1(t)=\sqrt3(2t-1)$ 验证 (42.5)。

设 $p_j=(P_j(c_1),\ldots,P_j(c_k))^T$，含 $j=s$ 的额外一份读数。将 (42.5) 代入 $A$ 的各项，有

$$
\begin{aligned}
\frac{a_{ij}}{b_j}+\frac{a_{ji}}{b_i}
&=\sum_{\ell=0}^{s-1}\bigl(I_\ell(c_i)P_\ell(c_j)+I_\ell(c_j)P_\ell(c_i)\bigr)\\
&=1+\xi_s\bigl(P_s(c_i)P_{s-1}(c_j)+P_s(c_j)P_{s-1}(c_i)\bigr).
\end{aligned}
$$

因为相邻阶在对称和里一个系数为 $\xi_\ell$、另一个为 $-\xi_\ell$，从内向外逐项抵消，只剩最后一阶与常数项。于是第九章辛系数条件的缺失矩阵（此处取“左端减右端”的符号）为

$$
\boxed{BA+A^TB-bb^T
=\xi_s B(p_s p_{s-1}^T+p_{s-1}p_s^T)B.}
\tag{42.6}
$$

$k=s$ 时，节点是 $P_s$ 的零点，故缺失矩阵为零，恢复 Gauss 辛系数条件。$k>s$ 时，$p_s,p_{s-1}$ 线性无关：若某个线性组合节点值恒零，则相应次数至多 $s$ 的多项式有 $k>s$ 个不同零点，故恒零，两基函数又独立。两份向量均非零且独立，对称外积和的像恰为它们张成的二维空间。可写为 $[p_s,p_{s-1}]\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)[p_s,p_{s-1}]^T$，中间矩阵可逆。正权 $B$ 也可逆，故该缺失矩阵秩正好为二。

这严格说明这张表当 $k>s$ 时不满足一般 Runge–Kutta 保辛系数条件。单独违反充分条件还不能自动断言对每个 Hamilton 问题的不保辛性；特别是上节线性振子仍保辛。下一节给出真正的非线性反例。

## 42.4 一个守能但不保辛的二维映射

取 $s=1,k=2$，Hamilton 函数 $H(q,p)=p^2/2+q^3/3$。曲线为连接起终点的直线，两个 Gauss 点对沿它的向量场（次数至多二）求积精确。因此一步端点满足

$$
q_1-q_0=\frac h2(p_0+p_1),\qquad
p_1-p_0=-\frac h3(q_0^2+q_0q_1+q_1^2).
\tag{42.7}
$$

第三次能量项的精确消去可以不调用一般结论，直接计算

$$
\begin{aligned}
H(q_1,p_1)-H(q_0,p_0)
&=\frac{p_1+p_0}{2}(p_1-p_0)
+\frac{q_1^2+q_1q_0+q_0^2}{3}(q_1-q_0)=0.
\end{aligned}
$$

不过对 (42.7) 两式取微分，整理得

$$
\begin{pmatrix}1&-h/2\\h(q_0+2q_1)/3&1\end{pmatrix}
\binom{dq_1}{dp_1}
=
\begin{pmatrix}1&h/2\\-h(2q_0+q_1)/3&1\end{pmatrix}
\binom{dq_0}{dp_0}.
$$

在小步长分支左矩阵可逆，因此一步映射 $\Phi_h$ 的 Jacobian 行列式为

$$
\boxed{\det D\Phi_h=
\frac{1+h^2(2q_0+q_1)/6}{1+h^2(q_0+2q_1)/6}.}
\tag{42.8}
$$

二维的标准辛形式是 $dq\wedge dp$，保辛等价于这个行列式等于一。若 $p_0\ne0$，由一致性 $q_1-q_0=hp_0+O(h^2)$，充分小的非零步长使 $q_1\ne q_0$，故 (42.8) 不为一。于是该法确实在此非线性问题上守能而不保辛。它在能量曲线上可能很准确地行走，沿途还保持离散能量，但不能由此推断周围邻近能量曲线之间的面积也保持不变。这说明利用结构设计数值方法时，守恒量、辛形式及端点精度需要分别检验。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 当 $s=1$、任意 $k\ge1$ 时，写出 $A$ 和 $G_1$ 的具体表达，并由 (42.4) 算出稳定函数。明确它为何不随节点数变化。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 当 $s=2$ 时，利用 (42.5) 写出 $G_2$；代入 (42.4) 直接得到它的有理稳定函数，不调用 Padé 定理。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 证明 (42.6) 的辛系数缺失矩阵在 $k>s$ 时除了秩二之外，恰有一个正特征值和一个负特征值。写出用于证明的二次型因式分解。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 对 (42.7)，取 $q_0=0,p_0=1$，求 $q_1$ 关于小步长的首个非线性改正项，并展开 $\det D\Phi_h$ 的首个非零辛缺失项。它们与二阶解精度和精确守能矛盾吗？

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 比较 $k=s=2$ 和 $s=2,k=4$。若 Hamilton 函数总次数四，两种方法各能否从本章和上一章的结论保证精确守能、一般辛系数条件、一般全局阶数、线性稳定函数一致？区分“未获保证”与“必定不守能”。

</div>
