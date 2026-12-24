# 第三十四章　基本稳定子怎样生成全部返回：取对数后的离散算术

上一章把固定实二次无理数的矩阵写成一个 Pell 型方程的整数解，看起来仍可能有许多互不关联的解。但每个这样的矩阵在较大根线上的特征值相乘时完全遵循矩阵乘法，取绝对值和对数就把稳定子乘法变成实数加法。整数条件保证在有限长度的对数区间内只出现有限多个值，这种离散性迫使它们由一个最小的正数生成。于是所有返回矩阵都只是一个生成元的幂（再允许整体变号），而连分数周期给出一个可实际搜索的有限上界。

## 34.1 根线特征值的对数形成离散子群

设 $\alpha=(-B+\sqrt D)/(2A)$ 如[上一章](33_quadratic_form_stabilizers_and_discriminant_pell_equations.md)，记其单模稳定子群为 $\mathcal S_\alpha$。对 $M\in\mathcal S_\alpha$，在该根线的特征值记为 $\lambda(M)$。定义
$$
 \ell(M)=\log|\lambda(M)| .
$$
因为矩阵都作用在同一条根线上，所以特征值相乘，从而 $\ell$ 为加法群同态。核恰为 $\{I,-I\}$：若绝对值为一，则 $\lambda=(t+u\sqrt D)/2=\pm1$，非平方性强制 $u=0$，再由上章公式得 $M=\pm I$。

若 $|\ell(M)|\le R$，则 $e^{-R}\le|\lambda(M)|\le e^R$。共轭特征值满足 $\lambda\lambda'=\det M=\pm1$，故 $|\lambda'|\le e^R$。于是
$$
 |t|=|\lambda+\lambda'|\le2e^R,\qquad
 |u|=|\lambda-\lambda'|/\sqrt D\le2e^R/\sqrt D.
$$
$t,u$ 都是整数，只有有限多个候选，所以这个对数像在任何有界区间内均只有有限多个不同的值。

还需保证像不平凡。由[二次无理数周期定理](31_reduced_quadratic_irrationals_and_lagrange_periodicity.md)，先用整数单模前缀变换将 $\alpha$ 联系到一个约化纯周期全商 $\beta>1$。它的周期矩阵 $\begin{bmatrix}U&V\\W&T\end{bmatrix}$ 固定 $\beta$，在该根线上特征值为 $W\beta+T>1$，因为 $W\ge1,T\ge0$。用前缀变换共轭得到固定 $\alpha$ 的矩阵，不改变指定根线的特征值。因此对数像含正数。

## 34.2 全部稳定子由一个基本矩阵生成

**定理。** 存在唯一稳定子矩阵 $M_0$，它在指定根线上的特征值 $\lambda_0>1$ 是可能的最小正值（严格大于一）。全部稳定子恰为
$$
 \mathcal S_\alpha=\{\pm M_0^n:n\in\mathbb Z\}.
$$

**证明。** 对数像是非平凡加法子群，且有界区间内有限。取其中一个正数 $R$，在 $(0,R]$ 内的有限非空像集取最小值 $\ell_0>0$。对任一像中的数 $\ell$，写 $\ell=n\ell_0+r$，其中 $n=\lfloor\ell/\ell_0\rfloor$、$0\le r<\ell_0$。差仍在像中，极小性迫使 $r=0$，故像为 $\ell_0\mathbb Z$。取一个原像并在必要时整体变号，使特征值为 $\lambda_0=e^{\ell_0}>1$。由核的描述，该正特征值唯一对应一个矩阵。任意稳定子与恰当的 $M_0^n$ 之商在核中，结论成立。

记 $\epsilon=\det M_0$。行列式为一且保持二次型的矩阵，若 $\epsilon=1$，便是全部 $\pm M_0^n$；若 $\epsilon=-1$，则只允许偶数幂，成为 $\{\pm M_0^{2n}:n\in\mathbb Z\}$。这就解释了为什么有时最早返回的单位有负范数，而保持原二次型所需的最早返回却必须平方一次。

而且基本特征值 $\lambda_0$ 只依赖本原判别式 $D$，不依赖约化周期的具体选择：上一章的全部允许值正是 $(t+u\sqrt D)/2$，其中 $t^2-Du^2=\pm4$，奇偶性只取决于 $B\bmod2$；所有同判别式的本原二次型有相同的 $B\bmod2$。因此即使不同约化圈不单模等价，也能具有相同的基本返回特征值。这不是说两个二次型的矩阵生成元一定相同。

## 34.3 有限搜索和递推生成

设由纯周期和前缀共轭已找到一个固定根线、特征值为 $\Lambda>1$ 的矩阵。若 $1<\lambda\le\Lambda$，共轭特征值满足 $|\lambda'|<1$，因此其参数满足
$$
 0<t\le\Lambda+1,\qquad 0<u\le(\Lambda+1)/\sqrt D .
$$
下界来自 $\lambda>1>|\lambda'|$。在这两个有限整数范围中枚举 Pell 型方程，保留奇偶合法且 $1<(t+u\sqrt D)/2\le\Lambda$ 的值，取最小者便得到基本矩阵。这里不必先证明最短连分数周期矩阵已经是最小的单位，周期只承担提供搜索上界的任务。

例如判别式五时，$t=u=1$ 给 $\lambda=(1+\sqrt5)/2=\varphi$，其范数负一。如果有更小的 $\lambda>1$，那么
$$
 0<u=\frac{\lambda-\lambda'}{\sqrt5}
 \le\frac{\lambda+1/\lambda}{\sqrt5}
 <\frac{\varphi+1/\varphi}{\sqrt5}=1,
$$
其中严格不等式来自 $\lambda+1/\lambda$ 在大于一处严格递增。整数 $u$ 不可能如此，故 $\varphi$ 就是基本值。

得到基本矩阵以后，全部 Pell 参数可以递推而不必重新枚举。若 $t_n,u_n$ 是 $M_0^n$ 对应的参数，Cayley–Hamilton 恒等式给
$$
 t_{n+1}=t_1t_n-\epsilon t_{n-1},\qquad
 u_{n+1}=t_1u_n-\epsilon u_{n-1}.
$$
初值分别为 $t_0=2,u_0=0$ 和基本矩阵的 $t_1,u_1$。第一式从矩阵恒等式取迹，第二式从左下角除以 $A$ 得到。由此可以连续得到高次返回，同时每一级自动满足 $t_n^2-Du_n^2=4\epsilon^n$。

## 习题

<div data-mb-exercise="ch34-ex01">

对 $F=X^2-XY-Y^2$，求基本矩阵及保持原二次型的基本正特征值。解释为什么它不是 $\varphi$ 本身。

</div>

<div data-mb-exercise="ch34-ex02">

对判别式八，验证 $1+\sqrt2$ 是最小的大于一的合法特征值，并给出固定 $\sqrt2$ 与保持 $X^2-2Y^2$ 的两个基本矩阵。

</div>

<div data-mb-exercise="ch34-ex03">

固定 $\sqrt3$，原二次型取 $X^2-3Y^2$。证明 $2+\sqrt3$ 是基本特征值，并判断其范数符号。此时保持者是否还需要平方一次？

</div>

<div data-mb-exercise="ch34-ex04">

第32章中判别式四十有两个不同的约化周期。分别为它们构造参数 $t=6,u=1$ 的矩阵，证明它们的基本特征值相等，但具体矩阵不同。

</div>

<div data-mb-exercise="ch34-ex05">

对判别式五，使用 $t_1=u_1=1,\epsilon=-1$ 的递推，求第2、3、4次幂对应的参数，并逐次核对广义 Pell 方程的符号。

</div>
