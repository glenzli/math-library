# 习题解答

## 第一章

[返回第一章习题](01_free_associative_polynomials_and_polarization.md#习题)

<div data-mb-solution="answer-pi-01-different-words" data-mb-for="pi-01-different-words">

**1.1。** 分配律给
$$
(X+Y)^2-X^2-Y^2=XY+YX.
$$
自由代数里的两个词不同，所以这并非 $2XY$。在所给矩阵上 $XY=E_{11}$、$YX=E_{22}$，上述式子等于 $I_2$，而 $2XY=2E_{11}$。它们的 $(2,2)$ 项分别是 $1$ 和 $0$。

</div>

<div data-mb-solution="answer-pi-01-characteristic-two" data-mb-for="pi-01-characteristic-two">

**1.2。** $XY-YX=E_{11}-E_{22}=I_2$，末等式用 $-1=1\in\mathbb F_2$。两个代入值 $X,Y$ 是不同的矩阵，交错多项式在重复代入时消失的结论没有排除这个值。若 $X=Y$，两个词在代入后都是 $X^2$，相减确为零。

</div>

<div data-mb-solution="answer-pi-01-linearize" data-mb-for="pi-01-linearize">

**1.3。** 式 (1.1) 只保留同时用了 $U,V,W$ 的展开项。常数项消失，结果为
$$
UVW+VUW+WUV+WVU.
$$
四个词不同，各系数为 $1$，所以在特征 $2$ 的自由代数中仍非零。将 $V$ 换回 $U$，第一对和后一对各重复一次，结果为 $2U^2W+2WU^2=0$。

</div>

<div data-mb-solution="answer-pi-01-commutative-quotient" data-mb-for="pi-01-commutative-quotient">

**1.4。** 把 $X,Y$ 送到交换不定元 $x,y$，得到满同态 $R\langle X,Y\rangle\to R[x,y]$，它使 $XY-YX$ 为零，故诱导商环同态。反过来，商环的 $\bar X,\bar Y$ 可交换，所以 $x^iy^j\mapsto\bar X^i\bar Y^j$ 按 $R$ 线性延拓后是同态，且两边的复合固定各自的生成元与 $R$。因而两个同态互逆。给定交换 $R$-代数中的任意代入，$XY-YX$ 的值为零，代入核为双边理想，所以它包含 $J$。

</div>

<div data-mb-solution="answer-pi-01-last-factor" data-mb-for="pi-01-last-factor">

**1.5。** 标签 $j$ 从第 $j$ 位移到第 $r+1$ 位时，要穿过 $r+1-j$ 个标签。于是按末项分组得到
$$
s_{r+1}(X_1,\ldots,X_{r+1})
=\sum_{j=1}^{r+1}(-1)^{r+1-j}
s_r(X_1,\ldots,X_{j-1},X_{j+1},\ldots,X_{r+1})X_j.
$$
对 $r+1=3$，三项是 $(X_2X_3-X_3X_2)X_1$、$-(X_1X_3-X_3X_1)X_2$ 和 $(X_1X_2-X_2X_1)X_3$，展开得到按排列符号取正负的六个词。

</div>

## 第二章

[返回第二章习题](02_exterior_algebra_and_amitsur_levitzki.md#习题)

<div data-mb-solution="answer-pi-02-exterior-products" data-mb-for="pi-02-exterior-products">

**2.1。** $e_2^2=0$，所以
$$
\alpha\beta=e_1e_2+e_1e_3+e_2e_3,\qquad
\beta\alpha=-e_1e_2-e_1e_3-e_2e_3.
$$
第二式把三个含逆序指标的乘积各交换一次。$e_3(e_1e_2)$ 中把 $e_3$ 先越过 $e_1$，再越过 $e_2$，产生两个负号，所得就是 $(e_1e_2)e_3$。

</div>

<div data-mb-solution="answer-pi-02-odd-matrix" data-mb-for="pi-02-odd-matrix">

**2.2。** 矩阵乘法给 $X^2=\operatorname{diag}(e_1e_2,e_2e_1)=\operatorname{diag}(e_1e_2,-e_1e_2)$，故迹是零。再次平方，对角项都是 $(e_1e_2)^2$，而 $e_1e_2e_1e_2=-e_1^2e_2^2=0$，故 $X^4=0$。

</div>

<div data-mb-solution="answer-pi-02-two-traces" data-mb-for="pi-02-two-traces">

**2.3。** 对二阶矩阵，$D(t)=1-p_1t+(\det B)t^2$。式 (2.2) 左侧的 $t$ 一次项为 $2(\det B)t$，右侧 $-D(t)(p_1+p_2t+\cdots)$ 的 $t$ 一次项为 $(p_1^2-p_2)t$。因此 $\det B=(p_1^2-p_2)/2$。

</div>

<div data-mb-solution="answer-pi-02-four-units" data-mb-for="pi-02-four-units">

**2.4。** 每个非零积中，相邻矩阵单位的中间指标必须接得上，所以只能沿两条非环边 $1\to2$ 和 $2\to1$ 各走一次。起点为 $1$ 时，顶点 $2$ 的环只能在中途用，顶点 $1$ 的环可以在开始或结束用，给出 $(1,2,4,3)$ 与 $(2,4,3,1)$，两积均为 $E_{11}$，排列符号分别为 $-$ 和 $+$。起点为 $2$ 时同理得到 $(4,3,1,2)$ 与 $(3,1,2,4)$，两积均为 $E_{22}$，符号分别为 $-$ 和 $+$。各组抵消，值为零。

</div>

<div data-mb-solution="answer-pi-02-small-characteristic" data-mb-for="pi-02-small-characteristic">

**2.5。** 每个 $B^j$ 仍为 $I_2$，迹为 $1+1=0$，但 $B^2=I_2\ne0$。这里 $D(t)=(1-t)^2=1+t^2$，故 $D'(t)=0$ 却不是常数。引理 2.2 需要正整数在底环可逆，才能从导数为零推出系数都为零。定理 2.3 先在 $\mathbb Q$ 上作这一步，再通过矩阵单位上的整数恒等式和多线性移到 $\mathbb F_2$，没有在 $\mathbb F_2$ 上做除法。

</div>

## 第三章

[返回第三章习题](03_matrix_unit_paths_and_minimal_degree.md#习题)

<div data-mb-solution="answer-pi-03-five-unit-chain" data-mb-for="pi-03-five-unit-chain">

**3.1。** 这五个单位正好是式 (3.1) 的完整序列。引理 3.1 说明只有恒等排列相乘非零，得到 $E_{13}$。该排列的符号为 $1$，所以 $s_5$ 的值为 $E_{13}$。

</div>

<div data-mb-solution="answer-pi-03-isolated-coefficient" data-mb-for="pi-03-isolated-coefficient">

**3.2。** 按词 $YXZ$ 的次序，代 $Y=E_{11},X=E_{12},Z=E_{22}$。这三个单位只有正序乘积不为零。故 $YXZ=E_{12}$，另两项为零。在 $\mathbb Q$ 上 $g=-E_{12}$，在 $\mathbb F_2$ 上则为 $E_{12}$，两者都非零。

</div>

<div data-mb-solution="answer-pi-03-nonhomogeneous" data-mb-for="pi-03-nonhomogeneous">

**3.3。** 新字母取 $U,V$ 对应 $X$，$W$ 对应 $Y$。只有 $X^2Y$ 展开后能包含全部三个新字母，得到 $UVW+VUW$。取 $U=E_{11},V=E_{12},W=E_{22}$，则 $UVW=E_{12}$，而 $VUW=0$，所以值为 $E_{12}\ne0$。若 $f$ 是恒等式，定理 1.3 的求和对所有新字母代入都给零，这个计算排除了它。

</div>

<div data-mb-solution="answer-pi-03-zero-divisor-coefficient" data-mb-for="pi-03-zero-divisor-coefficient">

**3.4。** $E_{11}E_{12}=E_{12}$，而 $E_{12}E_{11}=0$，故所求为 $3E_{12}$，其 $(1,2)$ 格为非零的 $3\bmod6$。命题 3.2 得到的是单独一个矩阵单位乘非零系数，那个格恰等于该系数本身，无须乘逆元。

</div>

<div data-mb-solution="answer-pi-03-two-sizes" data-mb-for="pi-03-two-sizes">

**3.5。** 定理 2.3 给出 $s_4$ 在 $M_2(R)$ 上恒等于零。在 $M_3(R)$ 代入 $(E_{11},E_{12},E_{22},E_{23})$，它们是式 (3.1) 的长度四前缀。按引理 3.1，只有恒等排列非零，其值是 $E_{13}$，所以 $s_4$ 在 $M_3(R)$ 上不是恒等式。

</div>
