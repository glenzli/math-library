# 习题解答

## 第一章

<div data-mb-solution="optical-unitary-endpoints-answer" data-mb-for="optical-unitary-endpoints">

**练习 1.1 解。** 两列的平方范数都是 $\eta+(1-\eta)=1$，内积由一正一负的 $\sqrt{\eta(1-\eta)}$ 抵消，所以 $B_\eta^*B_\eta=I$，矩阵为酉。输入是第一基向量，输出按第一列给出，概率依次为 $\eta,1-\eta$。在 $\eta=0$，矩阵交换两条路径且对应振幅均为 $+1$。在 $\eta=1$，它保持路径，第一路振幅乘 $+1$，第二路振幅乘 $-1$。

</div>

<div data-mb-solution="optical-two-in-one-port-answer" data-mb-for="optical-two-in-one-port">

**练习 1.2 解。** 令 $t=\sqrt\eta,r=\sqrt{1-\eta}$。输出为 $(t a_1^\dagger+r a_2^\dagger)^2|0\rangle/\sqrt2$。展开后，将平方创建项还原成归一化基态，得
$$
\Gamma(B_\eta)|2,0\rangle=t^2|2,0\rangle+\sqrt2tr|1,1\rangle+r^2|0,2\rangle.
$$
各概率为 $T^2,2TR,R^2$，其中 $T=\eta,R=1-\eta$，总和为 $(T+R)^2=1$。取 $\eta=1/3$，三项依次为 $1/9,4/9,4/9$。

</div>

<div data-mb-solution="optical-occupation-phase-answer" data-mb-for="optical-occupation-phase">

**练习 1.3 解。** 第一模式的每个创建算子乘 $\mathrm e^{\mathrm i\alpha}$，第二模式的每个乘 $\mathrm e^{\mathrm i\beta}$，所以 $|n_1,n_2\rangle$ 的乘子是 $\exp[\mathrm i(n_1\alpha+n_2\beta)]$。对给出的叠加，提取共同因子 $\mathrm e^{2\mathrm i\alpha}$ 以后，$|0,2\rangle$ 的相对乘子为 $\mathrm e^{2\mathrm i(\beta-\alpha)}$。两基态正交且系数原本都非零，故变换后与原叠加只差整体相位的充要条件是 $2(\beta-\alpha)\in2\pi\mathbb Z$。

</div>

<div data-mb-solution="optical-order-of-two-transformations-answer" data-mb-for="optical-order-of-two-transformations">

**练习 1.4 解。** 先分束再相移给 $DB e_1=(e_1+\mathrm i e_2)/\sqrt2$。先相移再分束时，$D e_1=e_1$，所以 $BD e_1=(e_1+e_2)/\sqrt2$。直接计数，两种情形的概率都为 $(1/2,1/2)$。若再作用 $B$，第一种输出变为 $[(1+\mathrm i)e_1+(1-\mathrm i)e_2]/2$，两概率仍各为 $1/2$。第二种输出变为 $B^2D e_1=e_1$，概率为 $(1,0)$。

</div>

<div data-mb-solution="optical-common-phase-across-number-answer" data-mb-for="optical-common-phase-across-number">

**练习 1.5 解。** $-I$ 在真空扇区的提升为 $1$，在一粒子扇区则为 $-I$。所以输出是 $(|0\rangle-|1,0\rangle)/\sqrt2$，与原态的内积为 $(1-1)/2=0$。两态的总光子数统计相同，在 $n=0,1$ 各有概率 $1/2$，因为这些概率只取对应扇区向量的平方范数。相对符号的改变使两个归一向量正交。

</div>

## 第二章

<div data-mb-solution="optical-pure-overlap-numbers-answer" data-mb-for="optical-pure-overlap-numbers">

**练习 2.1 解。** 对给定的两个内态，$|\gamma|^2=|\sqrt3/2|^2=3/4$。对均衡分束，
$$
p_{11}=\tfrac12(1-3/4)=\tfrac18,\qquad
p_{20}=p_{02}=\tfrac14(1+3/4)=\tfrac7{16}.
$$
分束器对内态取恒等，计数只读取输出路径。交叉项使用的是内积模平方，而 $g$ 分量与 $f$ 正交，所以其相位 $\alpha$ 不进入内积。

</div>

<div data-mb-solution="optical-unbalanced-distinguishable-and-identical-answer" data-mb-for="optical-unbalanced-distinguishable-and-identical">

**练习 2.2 解。** $T=3/4$、$R=1/4$。相同内态时 $|\gamma|^2=1$，所以 $p_{11}=(3/4-1/4)^2=1/4$，同路概率各为 $2TR=3/8$。在重合扇区，两条振幅方向相同但符号相反，其大小为 $T,R$，因大小不同而没有完全相消。正交内态时 $|\gamma|^2=0$，故 $p_{11}=T^2+R^2=5/8$，同路概率各为 $TR=3/16$。每一情形的三个概率之和均为一。

</div>

<div data-mb-solution="optical-coincidence-overlap-not-state-answer" data-mb-for="optical-coincidence-overlap-not-state">

**练习 2.3 解。** 均衡时 $1/5=(1-|\gamma|^2)/2$，所以 $|\gamma|^2=3/5$。选取与 $f$ 正交的单位向量 $g$，可令第二输入为
$$
\phi_+=\sqrt{3/5}\,f+\sqrt{2/5}\,g,\qquad
\phi_-=\sqrt{3/5}\,f-\sqrt{2/5}\,g .
$$
两内态都是单位向量，且与 $f$ 的重叠模平方都是 $3/5$。若它们只差整体相位，对比 $f$ 的分量会强制该乘子为一，但对比 $g$ 的分量又要它为负一，矛盾。因此它们是不同射线，却有相同重合概率。

</div>

<div data-mb-solution="optical-classical-correlations-vs-product-answer" data-mb-for="optical-classical-correlations-vs-product">

**练习 2.4 解。** 独立输入的交换期望为 $\operatorname{Tr}(\rho\sigma)=2(3/4)(1/4)=3/8$，所以均衡重合概率为 $(1-3/8)/2=5/16$。对统计混合，第一路径以权重 $3/4,1/4$ 取 $f,g$，第二路径则以权重 $1/4,3/4$ 取 $f,g$，故约化密度矩阵分别为原来的 $\rho,\sigma$。但每个共同纯态分量的交换期望均为零，例如 $\langle f\otimes g,S(f\otimes g)\rangle=\langle f,g\rangle\langle g,f\rangle=0$。平均后仍为零，因而重合概率为 $1/2$。

</div>

<div data-mb-solution="optical-two-photons-enter-same-path-answer" data-mb-for="optical-two-photons-enter-same-path">

**练习 2.5 解。** 记 $G=|\langle\psi,\phi\rangle|^2$。同一路径里的对称张量平方范数为 $1+G$，所以将给定向量除以 $\sqrt{1+G}$。两创建算子分别按矩阵第一列变换，取每路一个光子的部分，得到
$$
\frac{tr}{\sqrt{1+G}}W(\psi\otimes\phi+\phi\otimes\psi).
$$
括号向量的平方范数为 $2(1+G)$，所以重合概率为 $2TR$，归一化因子正好把 $G$ 消去。它与两输入路径各一个光子的占据条件不同。

</div>

## 第三章

<div data-mb-solution="optical-interferometer-one-photon-answer" data-mb-for="optical-interferometer-one-photon">

**练习 3.1 解。** 在 $\varphi=\pi/3$，从 $U_\varphi$ 的第一列读出振幅 $3/4+\mathrm i\sqrt3/4$、$1/4-\mathrm i\sqrt3/4$，平方模分别为 $3/4,1/4$。在 $\varphi=\pi$，有 $1+\mathrm e^{\mathrm i\varphi}=0$ 且 $1-\mathrm e^{\mathrm i\varphi}=2$，所以
$$
U_\pi=\begin{pmatrix}0&1\\1&0\end{pmatrix},
$$
将 $e_1$ 送到 $e_2$，将 $e_2$ 送到 $e_1$。

</div>

<div data-mb-solution="optical-interferometer-binomial-count-answer" data-mb-for="optical-interferometer-binomial-count">

**练习 3.2 解。** $\varphi=\pi/2$ 给 $p=1/2$，所以命题 3.1 给出四项概率 $(1,3,3,1)/8$。由离散求和，
$$
\mathbb E[N_1]=\frac{3+6+3}{8}=\frac32,\qquad
\mathbb E[N_1^2]=\frac{3+12+9}{8}=3.
$$
故 $\operatorname{Var}(N_1)=3-(3/2)^2=3/4$。每个输出中的第二路占据数是 $3-N_1$。

</div>

<div data-mb-solution="optical-interferometer-partial-overlap-answer" data-mb-for="optical-interferometer-partial-overlap">

**练习 3.3 解。** 有效矩阵的 $T=p(\varphi)=\cos^2(\varphi/2)$、$R=\sin^2(\varphi/2)$。由第二章公式，
$$
p_{11}=1-2TR(1+|\gamma|^2)
=1-\frac58\sin^2\varphi .
$$
这里用了 $T+R=1$ 与 $4TR=\sin^2\varphi$。故 $\varphi=0$ 时 $p_{11}=1$，$\varphi=\pi/2$ 时 $p_{11}=3/8$。

</div>

<div data-mb-solution="optical-two-point-phase-mixture-answer" data-mb-for="optical-two-point-phase-mixture">

**练习 3.4 解。** 对称的两个相位给 $\chi_1=\cos(\pi/3)=1/2$，$\chi_2=\cos(2\pi/3)=-1/2$。因此单光子第一路概率为 $(1+1/2)/2=3/4$，双光子重合概率为 $(1-1/2)/2=1/4$。若直接在矩阵中使用相位的算术平均 $0$，就有 $U_0=I$，由相应输入得到两个概率均为 $1$。统计混合平均的是概率，而把相位值代入的映射是非线性的，所以两种运算结果不同。

</div>

<div data-mb-solution="optical-number-superposition-nth-harmonic-answer" data-mb-for="optical-number-superposition-nth-harmonic">

**练习 3.5 解。** 相位变换把 $|0,n\rangle$ 的幅度乘以 $\mathrm e^{\mathrm i n\varphi}$，而 $|n,0\rangle$ 保持原值。平衡矩阵的第一行两个元素都为 $1/\sqrt2$。因此任一纯占据输入向第一路的 $n$ 光子振幅均为 $2^{-n/2}$。叠加的总振幅为 $2^{-(n+1)/2}(1+\mathrm e^{\mathrm i n\varphi})$，平方模为
$$
2^{-(n+1)}(2+2\cos n\varphi)=2^{-n}(1+\cos n\varphi).
$$
因为 $n\ge1$，两个输入基态是不同的正交向量。计数的相位变化出现在第 $n$ 个谐波，极大时概率 $2^{1-n}$ 不超过一。

</div>
