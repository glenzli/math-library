# 习题解答

## 第一章　一道二次约束怎样变成矩阵可行性

<div data-mb-solution="sdp-01-sol01" data-mb-for="sdp-01-ex01">

**解答 1.1。** 对 $(r,s)^{\mathsf T}\ne0$，二次式为 $2r^2-2rs+2s^2=(r-s)^2+r^2+s^2>0$，所以 $M$ 正定。$vv^{\mathsf T}=\begin{pmatrix}1&2\\2&4\end{pmatrix}$，逐项相乘再相加得 $2-2-2+8=6$。直接算 $Mv=(0,3)^{\mathsf T}$，所以 $v^{\mathsf T}Mv=6$。

</div>

<div data-mb-solution="sdp-01-sol02" data-mb-for="sdp-01-ex02">

**解答 1.2。** 右下块等于 $1$。Schur 补为 $4-z^2$，所以半正定的范围是 $|z|\le2$，正定的范围是 $|z|<2$。达到任一边界 $z=\pm2$ 时，非零向量 $(1,-z)^{\mathsf T}$ 被矩阵送到 $(4-z^2,0)^{\mathsf T}=0$。

</div>

<div data-mb-solution="sdp-01-sol03" data-mb-for="sdp-01-ex03">

**解答 1.3。** $B(t)$ 的两个特征值为 $1+t,1-t$，故半正定的范围是 $-1\le t\le1$。迹内积为 $2+2t$，在 $t=-1$ 时为零。此时 $A=(1,1)^{\mathsf T}(1,1)$，$B(-1)=(1,-1)^{\mathsf T}(1,-1)$，外积两侧的向量正交，所以 $AB(-1)=0$，尽管二者都非零。

</div>

<div data-mb-solution="sdp-01-sol04" data-mb-for="sdp-01-ex04">

**解答 1.4。** 在方向 $(r,u,v)^{\mathsf T}$ 上的二次式为 $t r^2+2ru+2srv+u^2$。取 $r=1,u=0$，对所有实数 $v$ 非负迫使 $s=0$。此时配方为 $(u+r)^2+(t-1)r^2$，取 $u=-r$ 可见必须 $t\ge1$。反之满足 $s=0,\ t\ge1$ 时，这两个平方项之和对任意方向非负。

</div>

<div data-mb-solution="sdp-01-sol05" data-mb-for="sdp-01-ex05">

**解答 1.5。** 最小化 $t$，约束为 $2x_1-x_2=3$ 及

$$
\begin{pmatrix}t&x_1&x_2\\x_1&1&0\\x_2&0&1\end{pmatrix}\succeq0 .
$$

由 Schur 补有 $t\ge x_1^2+x_2^2$。Cauchy–Schwarz 给 $9=(2x_1-x_2)^2\le5(x_1^2+x_2^2)$。取 $(x_1,x_2)=(6/5,-3/5)$ 达到等号，所以最优值为 $t=9/5$。同一对 $(x_1,x_2)$ 配 $t=2$ 时，Schur 补是 $1/5>0$，得到正定可行矩阵。

</div>

## 第二章　从半正定约束读出一个最优值证书

<div data-mb-solution="sdp-02-sol01" data-mb-for="sdp-02-ex01">

**解答 2.1。** 因为非对角位置在迹内积中出现两次，两个等式矩阵分别为 $\operatorname{diag}(1,2)$ 和 $\begin{pmatrix}0&1/2\\1/2&0\end{pmatrix}$。故

$$
Z=\begin{pmatrix}-y_1&-y_2/2\\-y_2/2&1-2y_1\end{pmatrix},\qquad
b^{\mathsf T}y=3y_1.
$$

$X=I_2$ 严格原可行。$y=(-1,0)^{\mathsf T}$ 的松弛是 $\operatorname{diag}(1,3)$，严格对偶可行。取 $X=\operatorname{diag}(3,0)$、$y=(0,0)^{\mathsf T}$，则 $Z=\operatorname{diag}(0,1)\succeq0$ 且双方的值都为零，所以这一对最优。

</div>

<div data-mb-solution="sdp-02-sol02" data-mb-for="sdp-02-ex02">

**解答 2.2。** 在可行矩阵上，原目标为 $2\operatorname{tr}X+3X_{22}=2+3X_{22}\ge2$。$X=\operatorname{diag}(1,0)$ 达到下界。令 $h=y_1+2y_2$，则 $Z=\operatorname{diag}(2-h,5-h)$，可行等价于 $h\le2$，对偶目标正好为 $h$。所以最优乘子是整条直线 $y_1+2y_2=2$。原问题有正定可行点 $I_2/2$，且值有限。分离论证在 $\operatorname{ran}\mathcal A$ 中进行，本例的像是一条直线，故重复约束不破坏定理 2.2 的假设。

</div>

<div data-mb-solution="sdp-02-sol03" data-mb-for="sdp-02-ex03">

**解答 2.3。** 半正定矩阵的零对角元迫使相应行的非对角元全为零。这里可固定第二个方向系数为任意实数，并把第一个系数取为 $1$，从而推出 $X_{12}=0$。故唯一可行矩阵是 $\operatorname{diag}(1,0)$，最优值零。对偶为

$$
\sup y_1\qquad
  \text{使得}\quad
  \begin{pmatrix}-y_1&1/2\\1/2&-y_2\end{pmatrix}\succeq0 .
$$

同一个零对角条件表明每个可行 $y$ 都有 $y_1<0$。对任意 $\varepsilon>0$，取 $y_1=-\varepsilon$、$y_2=-1/(4\varepsilon)$，松弛矩阵对角元为正而行列式为零，所以半正定。对偶值从下方趋于零，没有可行乘子达到零。

</div>

<div data-mb-solution="sdp-02-sol04" data-mb-for="sdp-02-ex04">

**解答 2.4。** 从 $ZX=0$ 可知 $\operatorname{ran}X\subseteq\ker Z$，故 $\operatorname{rank}X\le n-\operatorname{rank} Z$。在题给例中，所有原可行点的目标都是 $1$。选 $X=\operatorname{diag}(1,0)$，取对偶乘子 $y=1$，有 $Z=I_2-y I_2=0$ 且对偶目标也为 $1$。于是二者最优，秩和是 $1<2$。

</div>

<div data-mb-solution="sdp-02-sol05" data-mb-for="sdp-02-ex05">

**解答 2.5。** 若 $X$ 可行，则 $b^{\mathsf T}y=\langle\mathcal A^*y,X\rangle$，由两矩阵半正定得右边非负，与负值条件矛盾。第一组等式按 $X_{11},X_{22},X_{12}$ 排列，选 $y=(1,1,-2)^{\mathsf T}$。这给 $\mathcal A^*y=\begin{pmatrix}1&-1\\-1&1\end{pmatrix}\succeq0$，而 $b^{\mathsf T}y=1+1-4=-2$。第二组等式不可能满足，因为零对角和非零同一行的非对角元不能共存。然而 $\mathcal A^*y=\begin{pmatrix}y_1&y_2/2\\y_2/2&0\end{pmatrix}\succeq0$ 强制 $y_2=0$，这使 $b^{\mathsf T}y=y_2=0$，所以这一组没有所述形式的证书。

</div>

## 第三章　把每个正负号放宽为一个单位向量

<div data-mb-solution="sdp-03-sol01" data-mb-for="sdp-03-ex01">

**解答 3.1。** 两种可能的有符号非零重量是 $\pm7$，故 $p_{\mathrm{sign}}=49$。在半定问题中，$aa^{\mathsf T}=\operatorname{diag}(0,49)$，所以每个可行矩阵都给 $49X_{22}=49$。选 $X=I_2$，它有秩二。对偶选 $y=(0,49)^{\mathsf T}$，其松弛为零且目标为 $49$，所以二者最优。

</div>

<div data-mb-solution="sdp-03-sol02" data-mb-for="sdp-03-ex02">

**解答 3.2。** 最大权是 $6$，余权总和 $3$，所以任意符号和的绝对值至少为 $3$。选 $s^0=(-1,-1,1)^{\mathsf T}$，平方恰是 $9$。由命题 3.2 取 $y=(-3,-6,18)^{\mathsf T}$，逐项验证有 $Zs^0=0$。对任意 $v$ 写 $w=v-v_3s^0$，则 $w_3=0$，所以

$$
v^{\mathsf T}Zv=w^{\mathsf T}Zw=(w_1+2w_2)^2+3w_1^2+6w_2^2\ge0.
$$

相应原可行矩阵 $s^0(s^0)^{\mathsf T}$ 和这个对偶乘子的目标都为 $9$。

</div>

<div data-mb-solution="sdp-03-sol03" data-mb-for="sdp-03-ex03">

**解答 3.3。** 取 $u_1=(3,\sqrt7)^{\mathsf T}/4$、$u_2=(3,-\sqrt7)^{\mathsf T}/4$、$u_3=(-1,0)^{\mathsf T}$，均为单位向量，且 $2u_1+2u_2+3u_3=0$。其 Gram 矩阵为

$$
\begin{pmatrix}
1&1/8&-3/4\\
1/8&1&-3/4\\
-3/4&-3/4&1
\end{pmatrix}.
$$

所以半定值至多为零，对偶乘子 $y=0$ 给出零下界。符号和都是奇数，且 $2+2-3=1$，故符号值为 $1$。

</div>

<div data-mb-solution="sdp-03-sol04" data-mb-for="sdp-03-ex04">

**解答 3.4。** 令 $X_{12}=X_{21}=\rho$，可行条件等价于 $|\rho|\le1$。目标是 $a_1^2+a_2^2+2a_1a_2\rho$。若 $a_1a_2>0$，唯一最优非对角元是 $\rho=-1$，矩阵有秩一，最优值为 $(a_1-a_2)^2$。若 $a_1a_2=0$，目标独立于 $\rho$，值仍为 $(a_1-a_2)^2$，此时 $\rho=0$ 给出秩二的最优解，故只有前一情形所有最优矩阵都为秩一。

</div>

<div data-mb-solution="sdp-03-sol05" data-mb-for="sdp-03-ex05">

**解答 3.5。** 条件 $2M\le S$ 使 $d=0$，故 $p_{\mathrm{sdp}}=0$。任意符号和是 $S$ 减去某组权的两倍，因而与 $S$ 同奇偶。$S$ 为奇数时，平方至少为 $1$。偶数总和也可能有严格差距。以 $(2,2,2)$ 为例，总和是 $6$，最大权是 $2$，所以半定值仍为零；符号和只可能为 $-6,-2,2,6$，最小平方为 $4$。

</div>
