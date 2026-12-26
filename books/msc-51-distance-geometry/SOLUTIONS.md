# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**解 1.1。** $\Delta=\mathbf1\mathbf1^{\mathsf T}-I$，所以 $J\Delta J=-J$，$B=J/2$。$J$ 在零和子空间上是恒等，且在 $\mathbb R\mathbf1$ 上为零，故 $B$ 半正定、秩为 $n-1$。最小实现维数是 $n-1$。质心化以后第 $i$ 个点的平方范数是 $B_{ii}=(n-1)/(2n)$，它到质心的距离是 $\sqrt{(n-1)/(2n)}$。可以在 $\mathbb R^n$ 的零和子空间内直接取 $q_i=(e_i-\mathbf1/n)/\sqrt2$，核算得 $\|q_i-q_j\|^2=1$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**解 1.2。** 试取质心化坐标 $q=(-2/3,-2/3,4/3)^{\mathsf T}$。它的坐标和为零，第一、二坐标到第三坐标的差的绝对值都为二，故平方距离与输入相符。相应 Gram 矩阵为

$$
B=qq^{\mathsf T}=\frac19\begin{pmatrix}4&4&-8\\4&4&-8\\-8&-8&16\end{pmatrix}.
$$

$q\ne0$，所以 $\operatorname{rank}B=1$，零维无法实现。任意实现均满足 $\|p_1-p_2\|^2=\delta_{12}=0$，由欧氏范数的正定性知 $p_1=p_2$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**解 1.3。** 取 $z=(1,-2,1)^{\mathsf T}$，它的坐标和为零。对角元为零，非对角项两两对称，故

$$
z^{\mathsf T}\Delta z=2\big((-2)\cdot 1+1\cdot 9+(-2)\cdot1\big)=10.
$$

这个值严格为正，违反零和检验，所以任何有限维欧氏空间都无法实现这张表。若直接观察原距离，$1+1<3$ 也能解释失败，但零和向量给出了矩阵判据要求的见证。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**解 1.4。** 设 $q_i$ 是质心化的实现。对所有有序标签对求和，

$$
\begin{aligned}
\sum_{i,j}\|q_i-q_j\|^2
&=2n\sum_i\|q_i\|^2
  -2\left\|\sum_iq_i\right\|^2\\
&=2n\operatorname{tr}B.
\end{aligned}
$$

去掉对角零项后，每个无序对恰好计两次，故得所求等式。把 $\Delta$ 乘 $s$ 会把 $B$ 乘 $s$，点坐标可取 $\sqrt{s}\,q_i$。当 $s>0$ 时秩保持，当 $s=0$ 时点全重合且最小维数归零。等式两边都乘 $s$，包括 $s=0$ 时的两个零值。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**解 1.5。** 零和子空间的一组基为 $a=(1,0,-1)^{\mathsf T}$ 与 $b=(1,-2,1)^{\mathsf T}$。直接乘矩阵可得

$$
a^{\mathsf T}\Delta a=-2t,\qquad
b^{\mathsf T}\Delta b=2(t-4),\qquad
a^{\mathsf T}\Delta b=0.
$$

所以零和检验恰在 $0\le t\le4$ 成立。坐标和方向被 $B$ 消去。在零和子空间上，$B$ 对应同一对角二次型乘 $-1/2$，故它的秩是两项 $t,4-t$ 中严格为正的项数。$0<t<4$ 时需要二维，两个端点各需要一维。

对可实现的 $t$，依次取

$$
p_1=(-\sqrt t/2,0),\quad
p_2=(0,\sqrt{1-t/4}),\quad
p_3=(\sqrt t/2,0).
$$

第一、三点的平方距离为 $t$，第二点到其余两点的平方距离均为 $t/4+(1-t/4)=1$。$t=0$ 时第一、三点重合，$t=4$ 时三点同在横轴上。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**解 2.1。** 从原点到任一基向量的平方距离为一，任意两个不同的基向量之间的平方距离为二。因此 $G$ 的对角元为一，非对角元为 $(1+1-2)/2=0$，故 $G=I_3$。定理 2.1 给出体积 $1/3!=1/6$，并给出 $\det C=(-1)^4 2^3\det G=8$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**解 2.2。** 取 $(0,0)$ 为参考点，$G=\operatorname{diag}(4,4)$。当三个读数相同时，另两个分量都是 $(\rho_0+4-\rho_i)/2=2$，所以 $b=(2,2)^{\mathsf T}$，$c=(1/2,1/2)^{\mathsf T}$，$u=(1,1)$，且 $b^{\mathsf T}c=2$。读数为五时 $h^2=3$。平面中的正交补维数为零，无法实现。三维中的正交补是 $z$ 轴，解为 $(1,1,\sqrt3)$ 和 $(1,1,-\sqrt3)$。读数为二时 $h^2=0$，故两种环境中都只有一个解，分别是 $(1,1)$ 和 $(1,1,0)$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**解 2.3。** 这里只有 $p_0$，故 $r=0$、$L=\{0\}$，$u=0$，且 $h^2=\rho_0$。当 $\rho_0=0$ 时三个环境中的解都只有 $p_0$。当 $\rho_0=9$ 时，$\mathbb R^0$ 无解，$\mathbb R^1$ 中的解是 $p_0-3$ 和 $p_0+3$，$\mathbb R^2$ 中的解是 $\{p_0+3(\cos\theta,\sin\theta):0\le\theta<2\pi\}$。空 Gram 矩阵只意味着没有线性投影坐标需要求，最后仍须在真正的环境空间内解范数方程。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**解 2.4。** 两个点到两锚点的平方距离分别成对相等，所以它们在锚点直线上的投影都为中点，投影到参考锚点的平方距离为一。由定理 2.2，两个正交高度的长度分别为 $\sqrt{2-1}=1$ 和 $\sqrt{5-1}=2$。

在平面内法向是一维的。同向时两点的距离是 $2-1=1$，反向时是 $2+1=3$，所以平方距离的可能值是 $1,9$，两种符号选择都能实现。在三维内，正交补为二维。取一组正交单位基 $e,f$，可令两个正交向量分别为 $e$ 与 $2(\cos\theta\,e+\sin\theta\,f)$。平方距离为 $5-4\cos\theta$，取遍 $[1,9]$。任意两条长度为一、二的正交分量的差的平方都可写成该式，因为它们的夹角余弦落在 $[-1,1]$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**解 2.5。** 对 $r>0$，把边向量 $x-p_0$ 放在原来的 $r$ 个边向量之后。新的 Gram 矩阵为

$$
\begin{pmatrix}G&b\\ b^{\mathsf T}&\rho_0\end{pmatrix},
$$

因为 $(x-p_0)\cdot v_i=b_i$。从最后一列减去前 $r$ 列按 $c=G^{-1}b$ 的线性组合，保持行列式。最后一列的前 $r$ 项变为零，末项为 $\rho_0-b^{\mathsf T}c=h^2$。展开得行列式为 $\det G\cdot h^2$。由定理 2.1，

$$
W_{r+1}=\frac{\sqrt{\det G\cdot h^2}}{(r+1)!}
=\frac{\sqrt{\det G}\sqrt{h^2}}{(r+1)!}.
$$

当 $h^2=0$ 时，$x$ 在锚点的仿射张成空间内，体积为零，与公式一致。若只有一个锚点，新 Gram 矩阵为 $(\rho_0)$，新单形是线段，长度为 $\sqrt{\rho_0}$。此时 $\det G=1$、$h^2=\rho_0$，仍得同一式子。

</div>
