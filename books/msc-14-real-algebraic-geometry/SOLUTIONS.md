# 习题解答

## 第一章　多项式的符号怎样截出一条曲线分支

<div data-mb-solution="rag-sign-blocks-answer" data-mb-for="rag-sign-blocks">

**解答 1.1。** $P=(x+1)(x-1)$ 的根是 $-1,1$，$Q=x(x-1)$ 的根是 $0,1$，所以分割点是 $-1,0,1$。在每个区间上分别相乘两个因子的符号，在分割点直接代入，得到下表。

| 区间或点 | $P$ 的符号 | $Q$ 的符号 |
| --- | --- | --- |
| $(-\infty,-1)$ | $+$ | $+$ |
| $\{-1\}$ | $0$ | $+$ |
| $(-1,0)$ | $-$ | $+$ |
| $\{0\}$ | $-$ | $0$ |
| $(0,1)$ | $-$ | $-$ |
| $\{1\}$ | $0$ | $0$ |
| $(1,\infty)$ | $+$ | $+$ |

$(-\infty,-1)$ 和 $(1,\infty)$ 有相同的符号对，合成一个符号块。其余各行的符号对互不相同，也与 $(+,+)$ 不同，所以各自给出一个符号块。

</div>

<div data-mb-solution="rag-equations-union-answer" data-mb-for="rag-equations-union">

**解答 1.2。** 令 $P=\sum_{i=1}^r p_i^2$，$Q=\sum_{j=1}^s q_j^2$，约定空和为零。因为每个平方非负，$P=0$ 与 $Q=0$ 分别定义 $A$ 与 $B$。$P+Q$ 的零点要求 $P=Q=0$，故 $A\cap B=Z(P+Q)$。实数乘积为零恰当至少一个因子为零，所以 $A\cup B=Z(PQ)$。这些公式在一边是全空间时仍成立，例如 $P=0$ 恒成立便给出 $Z(P+Q)=B$ 与 $Z(PQ)=\mathbb R^n$。在 $\mathbb R$ 中，$Z(x)=\{0\}$ 的补集 $\mathbb R\setminus\{0\}$ 不是实代数集。若有一组定义它的多项式，每个多项式都会有无穷多个根而恒等于零，这组方程就会同时包含 $0$。

</div>

<div data-mb-solution="rag-truncated-cusp-answer" data-mb-for="rag-truncated-cusp">

**解答 1.3。** 所求集合为

$$
\{(x,y)\in\mathbb R^2\mid y^2=x^3,\ -x\leq y\leq 2x\}.
$$

若 $(x,y)=\gamma(s)$ 且 $s\in[-1,2]$，有 $y=sx$，乘以非负量 $x=s^2$ 可得两个不等式。反过来，$y^2=x^3$ 给出 $x\geq 0$。当 $x=0$ 时，$y=0$ 对应 $s=0$。当 $x>0$ 时，$s=y/x$ 满足 $-1\leq s\leq 2$，并有 $s^2=x$ 及 $s^3=y$，所以该点在给定像内。若这个集合为实代数集，它含有无穷多个参数值的像，命题 1.3 便推出它包含 $\gamma(\mathbb R)$。然而 $\gamma(3)=(9,27)$ 不满足 $y\leq 2x$，故该集合不是实代数集。

</div>

<div data-mb-solution="rag-rational-sign-answer" data-mb-for="rag-rational-sign">

**解答 1.4。** 定义域要求 $y\ne 0$。在这个定义域，

$$
\frac{x}{y}\geq 1
\quad\Longleftrightarrow\quad
\frac{x-y}{y}\geq 0
\quad\Longleftrightarrow\quad
(x-y)y\geq 0,
$$

因为第二个等价是在不等式两边同乘严格正数 $y^2$。因此点集由 $y\ne 0$ 与 $(x-y)y\geq 0$ 给出，两者都是多项式符号条件。若 $y>0$，这个判据要求 $x\geq y$。若 $y<0$，它要求 $x\leq y$。例如 $(-2,-1)$ 满足 $x/y=2\geq 1$，却不满足 $x\geq y$。此外 $(x-y)y=0$ 在 $y=0$ 时恒成立，故仍需单列定义域条件。

</div>

<div data-mb-solution="rag-finite-boundary-answer" data-mb-for="rag-finite-boundary">

**解答 1.5。** 若 $A$ 半代数，定理 1.2 的每个开区间分量全在 $A$ 中或全在其补集中。该区间内部的点有一个邻域只遇到一方，所以边界只能落在有限个分割点中。

反过来，设 $E$ 是 $A$ 的有限边界。在 $\mathbb R\setminus E$ 的任意开区间分量 $I$ 上，每个点都有一个邻域全在 $A$ 内或全在 $A$ 外。因此 $I\cap A$ 与 $I\setminus A$ 都在 $I$ 中相对开。它们不交且并为 $I$，由区间连通性知必有一方为空。逐个选出全含于 $A$ 的开区间，再从 $E$ 中选出属于 $A$ 的单点，便得到 $A$ 的有限并表示。即使 $E=\varnothing$，也可将 $I$ 取为 $\mathbb R$，结论给出 $A=\varnothing$ 或 $A=\mathbb R$。定理 1.2 的反方向说明这些集合都是半代数集。

最后，$1/k$ 是所给集合的点。对任何 $\epsilon>0$，在 $1/(k+1)$ 与 $1/k$ 之间都可选到距 $1/k$ 小于 $\epsilon$ 的点，而该开间隔里没有任何 $1/j$，也没有 $0$。因此每个 $1/k$ 都是边界点。边界无限，所以所给集合不是半代数集。

</div>

## 第二章　投影怎样保留二次方程的退化纤维

<div data-mb-solution="rag-degenerate-parameter-answer" data-mb-for="rag-degenerate-parameter">

**解答 2.1。** $x=0$ 时方程每项都为零，纤维是 $\mathbb R$。$x\ne 0$ 时可约去 $x$，得到

$$
(x-1)t^2+t+(x-1)=0.
$$

当 $x=1$ 时，它退化为 $t=0$，故只有一个点。当 $x\ne 0,1$ 时，判别式为 $1-4(x-1)^2$。在 $\tfrac12<x<\tfrac32$ 且 $x\ne 1$ 时为正，故有两个点。在 $x=\tfrac12,\tfrac32$ 时为零，故各有一个点。对 $x\notin[\tfrac12,\tfrac32]$ 且 $x\ne 0$，判别式为负，故纤维为空。因此投影为 $\{0\}\cup[\tfrac12,\tfrac32]$。若把约去 $x$ 的结果也用在 $x=0$，会得到判别式 $-3$，从而漏掉实际为整条实直线的纤维及其投影点 $0$。

</div>

<div data-mb-solution="rag-monic-positive-roots-answer" data-mb-for="rag-monic-positive-roots">

**解答 2.2。** 代入命题 2.2 的 $a=1,b=u,c=v$。非负根的区域为

$$
\{v\leq 0\}\ \cup\ \{u<0,\ u^2-4v\geq 0\},
$$

正根的区域为

$$
\{v<0\}\ \cup\ \{u<0,\ u^2-4v\geq 0\}.
$$

这两个区域的差集只能落在 $v=0$ 上。在这条线上，$u^2-4v\geq 0$ 自动成立，且方程为 $t(t+u)=0$，根为 $0$ 与 $-u$。故差集恰为 $\{(u,v)\mid v=0,\ u\geq 0\}$，包括 $u=0$ 时的双零根。

</div>

<div data-mb-solution="rag-quadratic-positive-values-answer" data-mb-for="rag-quadratic-positive-values">

**解答 2.3。** 写 $\Delta=b^2-4ac$，把系数分为下面四种情况。

| 分支 | 存在 $t$ 使 $F(t)>0$ | 存在 $t$ 使 $F(t)\geq 0$ |
| --- | --- | --- |
| $a>0$ | 总是成立 | 总是成立 |
| $a<0$ | $\Delta>0$ | $\Delta\geq 0$ |
| $a=0,\ b\ne 0$ | 总是成立 | 总是成立 |
| $a=b=0$ | $c>0$ | $c\geq 0$ |

当二次系数 $a$ 非零时，配方得到

$$
F(t)=a\Bigl(t+\frac{b}{2a}\Bigr)^2-\frac{\Delta}{4a}.
$$

$a>0$ 时可让平方项任意大，所以有正值。当 $a<0$ 时，第一项至多为零，在 $t=-b/(2a)$ 时取零。因此最大值为 $-\Delta/(4a)$，其符号与 $\Delta$ 相同，严格和非严格两列分别由这个最大值的正与非负决定。当 $a=0,b\ne 0$ 时，取 $t=(1-c)/b$ 得 $F(t)=1$。当 $a=b=0$ 时，$F$ 恒为 $c$，故只需检查该常数。

</div>

<div data-mb-solution="rag-bounded-fiber-answer" data-mb-for="rag-bounded-fiber">

**解答 2.4。** 对固定 $u$，可行的 $v$ 是 $g_u(t)=2ut-t^2=u^2-(t-u)^2$ 在 $0\leq t\leq 1$ 上的值域。最大值在距 $u$ 最近的点处取得。若 $u\leq 0$，最近点是 $0$，最大值是 $0$。若 $0<u<1$，最近点是 $u$，最大值是 $u^2$。若 $u\geq 1$，最近点是 $1$，最大值为 $2u-1$。

对任意 $t\in[0,1]$，有 $|t-u|\leq (1-t)|u|+t|1-u|\leq\max(|u|,|1-u|)$，因此最远距离在某个端点取得，最小值是 $\min(0,2u-1)$。由连续函数的介值定理，在取得最小值和最大值的两个参数之间，每个中间值都被取到。因此投影由下列四行中的任意一行给出。

| $u$ 的范围 | 可行的 $v$ |
| --- | --- |
| $u\leq 0$ | $2u-1\leq v\leq 0$ |
| $0<u<1/2$ | $2u-1\leq v\leq u^2$ |
| $1/2\leq u<1$ | $0\leq v\leq u^2$ |
| $u\geq 1$ | $0\leq v\leq 2u-1$ |

</div>

<div data-mb-solution="rag-shared-witness-answer" data-mb-for="rag-shared-witness">

**解答 2.5。** $\pi(A)=\{(u,v)\mid u\geq 0\}$，因为存在实平方根恰当 $u\geq 0$。$\pi(B)=\{(u,v)\mid v\leq 0\}$，必要性由 $v\leq t\leq 0$ 得出，充分性可取 $t=0$。对于 $A\cap B$，同一个 $t$ 必须满足 $t^2=u$ 和 $t\leq 0$，故 $u\geq 0$ 且 $t=-\sqrt u$。于是可行性等价于 $v\leq -\sqrt u$。在 $u\geq 0$ 和 $v\leq 0$ 时，将这个不等式写成 $\sqrt u\leq -v$，两边非负，可以平方，得到 $u\leq v^2$。因此

$$
\pi(A\cap B)=\{(u,v)\mid v\leq 0,\ 0\leq u\leq v^2\}.
$$

例如 $(4,-1)$ 同时在 $\pi(A)$ 和 $\pi(B)$ 中，但是 $4>1=(-1)^2$。它唯一的非正平方根 $-2$ 落不到 $[-1,0]$ 之内。

</div>
