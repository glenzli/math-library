# 第八十一章　有限框架怎样在 Fock 代数中检测真空和紧理想

产生算子通常会把原来的向量送入更高次数，其伴随再把它拉回较低次数。在自由有限张量词的情形，所有产生算子的值域合起来恰好覆盖真空以外的层；对一般对应模，我们可以用不必正交的有限框架恢复同样的投影公式。这将把真空投影放进产生算子代数，并利用高次产生算子把真空投影移动到每个次数。随后通过按次数旋转的圆周作用来识别哪些算子和保持总次数，并说明取模紧理想的商时哪些关系仍然成立。

## 81.1　具体 Toeplitz 代数与真空投影

沿用[第八十章](80_fock_correspondences_and_creation_operators.md)中的 $\mathcal F(E),\pi_\infty,T_x$，定义具体的 Fock Toeplitz 代数
$$
\mathcal T_F(E)=C^*(\pi_\infty(\mathcal A),T_x:x\in E)
\subset\mathcal L(\mathcal F(E)).
$$
这里由 $\pi_\infty(1)$ 知它含幺。这个定义直接选择了 Fock 表示；本章不假设所有满足 Toeplitz 关系的表示都能从它得到，也不需要先证明相应的普遍性质。

设 $E$ 有有限 Parseval 框架 $\eta_1,\ldots,\eta_r$，即
$$
\sum_{i=1}^r \theta_{\eta_i,\eta_i}=1_E.
$$
第七十四章已证明这与代数有限生成等价。若 $E=0$，约定使用空框架。

**命题 81.1（真空缺陷投影）。** 在有限 Parseval 框架条件下，真空层投影 $P_0$ 属于 $\mathcal T_F(E)$，且
$$
P_0=1_{\mathcal F(E)}-\sum_{i=1}^r T_{\eta_i}T_{\eta_i}^*.
$$

**证明。** 真空上的 $T_{\eta_i}^*$ 为零，故右边作用于真空层为单位。在第 $n+1$ 层，对纯张量 $x\otimes y$ 有
$$
\begin{aligned}
\sum_i T_{\eta_i}T_{\eta_i}^*(x\otimes y)
&=\sum_i\eta_i\otimes\varphi_n(\langle\eta_i,x\rangle)y\\
&=\sum_i\bigl(\eta_i\langle\eta_i,x\rangle\bigr)\otimes y
=x\otimes y .
\end{aligned}
$$
第二步使用平衡关系，第三步使用有限框架等式。有限和纯张量稠密，故这一层上为单位；所有高次层都如此。于是公式恰为真空层的正交投影。空框架的情形只有真空层，$P_0=1$，仍然成立。

由于 $P_0=\theta_{\Omega,\Omega}$（真空层是标准模 $\mathcal A$），它在模紧代数中。对于一般无有限框架的 $E$，我们仍可以定义 $P_0\in\mathcal L(\mathcal F(E))$，但不能从有限框架公式直接断言它属于所生成的代数。

## 81.2　把一个真空投影移动到所有秩一算子

**定理 81.2（真空生成模紧理想）。** 若 $E$ 有有限 Parseval 框架，则
$$
\mathcal K(\mathcal F(E))
=\overline{\operatorname{span}}\mathcal T_F(E)P_0\mathcal T_F(E)
\subset\mathcal T_F(E).
$$

**证明。** 先看任意两次齐次向量 $z\in E^{\otimes n}$、$w\in E^{\otimes m}$，把它们分别包含至 $\mathcal F(E)$ 的第 $n,m$ 层（记为 $\widehat z,\widehat w$）。按第八十章的高次产生算子约定，
$$
T^{(n)}_z\Omega=\widehat z,\qquad
T^{(m)}_w\Omega=\widehat w .
$$
利用模秩一算子的合成规则（命题 68.3）和 $P_0=\theta_{\Omega,\Omega}$，
$$
T^{(n)}_zP_0(T^{(m)}_w)^*=\theta_{\widehat z,\widehat w}.
$$
因高次产生算子属于 $\mathcal T_F(E)$，所以所有这样的齐次秩一算子都在真空生成的理想中。任意两个 Fock 模向量可由有限次截断列范数逼近，而秩一算子满足 $\|\theta_{x,y}\|\le\|x\|\|y\|$ 且对两个变量加性。因此任意秩一算子可由齐次秩一的有限和逼近。闭线性张成给出全部 $\mathcal K(\mathcal F(E))$，包含于真空生成理想。

反过来，$\mathcal K(\mathcal F(E))$ 是全部可伴随算子中的闭双边理想且包含 $P_0$，所以每个 $aP_0b$（$a,b\in\mathcal T_F(E)$）都属于模紧理想，闭线性张成仍在其中。这证明反向包含和等式。注意这里不把模紧概念替换为通常 Banach 空间紧性。

定义具体商代数
$$
\mathcal Q_F(E)=\mathcal T_F(E)/\mathcal K(\mathcal F(E))
$$
（以上述有限框架为假设）。商中仍有 80.3 节的全部 Toeplitz 对应关系，且真空缺陷消失：
$$
\sum_i \overline T_{\eta_i}\overline T_{\eta_i}^{\,*}=1_{\mathcal Q_F(E)}.
$$
这里允许商为零代数；并不仅由这些等式宣称一般 Cuntz–Pimsner 代数的普遍性质。

若有无穷多非零次数层，则商不为零。确实令 $P_{\le N}$ 截断到次数 $0,\ldots,N$。它在每个向量上趋于单位，由
$$
(1-P_{\le N})\theta_{x,y}=\theta_{(1-P_{\le N})x,y}
$$
和秩一算子范数界，可推知 $\|(1-P_{\le N})K\|\to0$ 对每个模紧算子 $K$ 成立。但无穷多非零层保证对每个 $N$，$1-P_{\le N}$ 是非零正交投影，范数为一。因此恒等算子不模紧，商非零。没有无穷多非零层的假设时这个证明不能使用。例如练习 80.4 中只有两个非零层，有限框架下确会产生零商。

## 81.3　按次数旋转的规范作用

对 $z\in\mathbb T=\{z\in\mathbb C:|z|=1\}$，定义 $G_z$ 于 Fock 模：第 $n$ 层乘标量 $z^n$。它保持内积，逆为 $G_{\bar z}$，故酉。虽然 $z\mapsto G_z$ 未必要在算子范数下连续（无限多层时可产生高次振荡），它的共轭作用在所生成的代数上有更好的连续性。

**命题 81.3（规范作用及其平均）。** 令 $\gamma_z=\operatorname{Ad}G_z$ 限制在 $\mathcal T_F(E)$。则它是一族星自同构，满足
$$
\gamma_z(\pi_\infty(a))=\pi_\infty(a),\qquad
\gamma_z(T_x)=zT_x,
$$
且对每个 $b\in\mathcal T_F(E)$，$z\mapsto\gamma_z(b)$ 范数连续。以归一化圆周测度平均
$$
\mathbb E_\gamma(b)=\int_{\mathbb T}\gamma_z(b)\,dz
$$
得到忠实的完全正条件期望到不动点代数。

**证明。** 两个生成元公式逐层计算得到；由于 $T_x$ 增加一次，共轭产生因子 $z^{n+1}\bar z^n=z$。所以 $\operatorname{Ad}G_z$ 与逆映射保持所生成的代数，并形成圆周群作用。对有限生成元的星多项式，作用仅乘连续的整数次幂 $z^k$；任意代数元素按范数由这类多项式逼近，而所有自同构等距，所以作用对每个固定元素范数连续。

积分是紧空间上 Banach 值连续函数的范数积分；其线性、单位保持和完全正性由有限正权平均的范数极限得到（每级矩阵正锥闭）。平移不变性给出平均像固定，固定元素的平均为自身；固定元素乘在被平均元素的任一侧可以移出积分，所以这是条件期望。若 $b\ge0$ 且 $\mathbb E_\gamma(b)=0$，对任意状态 $\omega$，函数 $z\mapsto\omega(\gamma_z(b))$ 连续非负且积分为零，故处处为零，特别在 $z=1$ 处有 $\omega(b)=0$。状态分离非零正元，故 $b=0$，即忠实。

例如对于高次产生算子单项式，
$$
\gamma_z\bigl(T^{(n)}_x(T^{(m)}_y)^*\bigr)
=z^{n-m}T^{(n)}_x(T^{(m)}_y)^*.
$$
故平均保留 $n=m$ 的单项式并消去其余。又模紧理想在酉共轭下保持，因为 $\operatorname{Ad}G_z(\theta_{x,y})=\theta_{G_zx,G_zy}$。在有限框架的情况下，这说明作用和平均降到商代数中，且商上仍是范数连续自同构群的平均（若商非零，同样忠实）。规范作用不是针对具体向量的偶然对称，而是由产生算子的次数确定的代数结构。

## 习题

[查看本章题解](SOLUTIONS.md#第八十一章)

<div data-mb-exercise="ch81-ex01">

**练习 81.1（单边移位的缺陷）。** 令 $E=\mathcal A$ 为乘法对应模，证明 $\{1\}$ 是有限框架。写出 $P_0$ 的移位公式，并说明产生算子 $T_1$ 的像在具体商中为何为酉。

</div>

<div data-mb-exercise="ch81-ex02">

**练习 81.2（有限自由列的行关系）。** 令 $E=\mathcal A^r$、$r\ge1$，具有标准列有限框架。证明具体商中的 $\overline T_{e_i}$ 满足 $\overline T_{e_i}^{\,*}\overline T_{e_j}=\delta_{ij}1$ 及 $\sum_i\overline T_{e_i}\overline T_{e_i}^{\,*}=1$，并证明商非零。

</div>

<div data-mb-exercise="ch81-ex03">

**练习 81.3（真空搬运的具体矩阵）。** 对 $E=\mathcal A$ 使用练习 80.1 的标准列识别，令 $S=T_1$。证明 $S^nP_0(S^m)^*$ 恰是将第 $m$ 次坐标移到第 $n$ 次坐标的矩阵单位（次数从零开始），并给出乘积公式。

</div>

<div data-mb-exercise="ch81-ex04">

**练习 81.4（平均与真假齐次）。** 对 $a,b\in\mathcal A$、$x,y\in E$，计算 $\mathbb E_\gamma(\pi_\infty(a)T_xT_y^*)$、$\mathbb E_\gamma(T_x^*\pi_\infty(b))$ 和 $\mathbb E_\gamma(T_xT_y)$。

</div>

<div data-mb-exercise="ch81-ex05">

**练习 81.5（两层 Fock 模的零商）。** 沿用练习 80.4 的左右不匹配对应模 $E$。证明它具有单向量有限框架，Fock 模也有有限框架，并由此证明 $\mathcal Q_F(E)=0$。

</div>
