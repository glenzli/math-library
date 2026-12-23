# 第十三章　把不等式稍微放宽，为什么能找到正确的乘子

等式约束只允许沿切向移动；不等式却还要决定哪些边界真正会限制最优点。对于凸目标，一组符号正确的乘子能把局部的一阶式变成全局最优性证书。本章先证明何时一定找得到这样的证书，再说明为什么一个约束虽然取等，乘子仍然可能为零；也会见到一个没有严格可行点、最好的下界却永远不能由单个乘子取到的例子。

## 13.1 给约束和目标同时留出余量

令 $F=\{x\in\mathbb R^n:Ax=b\}$ 为非空仿射空间，允许没有等式，即 $F=\mathbb R^n$。在 $F$ 上最小化有限值的凸函数 $f(x)$，其中还要求 $g_i(x)\le0$（$i=1,\ldots,m$），并假设 $g_i:\mathbb R^n\to\mathbb R$ 凸。记原最优值为 $p_*=\inf\{f(x):x\in F,\ g(x)\le0\}$。不等式乘子的 Lagrange 函数与对偶值是
$$
L(x,\lambda)=f(x)+\sum_i\lambda_i g_i(x),\qquad
d(\lambda)=\inf_{x\in F}L(x,\lambda),\qquad \lambda\ge0 .
$$
对任意原可行点，$\lambda_i g_i(x)\le0$，故 $d(\lambda)\le p_*$。等式在 $F$ 内处理，此处没有给等式乘子施加非负条件。

**定理 13.1（严格可行给无间隙且取得的对偶）。** 若 $p_*$ 为有限实数，且存在 $\bar x\in F$ 使每个 $g_i(\bar x)<0$，则存在 $\lambda_*\ge0$ 满足 $d(\lambda_*)=p_*$。不要求原问题的下确界已经取到。

**证明。** 在 $\mathbb R^m\times\mathbb R$ 中取开集
$$
\mathcal U=\{(u,t):\exists x\in F,\quad g_i(x)<u_i\text{ 对每个 }i,\quad f(x)<t\}.
$$
每一个见证 $x$ 都给出一个开区域：所有坐标分别大于 $g_i(x)$ 和 $f(x)$。这些开区域的并就是 $\mathcal U$。取两点的各自见证 $x$，用 $F$ 的仿射性及全部函数的凸性，便可用见证的凸组合证明 $\mathcal U$ 凸。$(0,p_*)$ 不属于它，否则会有原可行点严格优于下确界。由有限维凸分离定理，有非零 $(\alpha,\mu)$ 使
$$
\langle\alpha,u\rangle+\mu(t-p_*)\ge0\qquad ((u,t)\in\mathcal U).
$$
因为每一坐标都可以单独向上任意增加，故 $\alpha\ge0,\mu\ge0$。对固定 $x\in F$，让 $u_i\downarrow g_i(x)$ 及 $t\downarrow f(x)$，得到 $\langle\alpha,g(x)\rangle+\mu(f(x)-p_*)\ge0$。若 $\mu=0$，则 $\alpha\ne0$，在 $x=\bar x$ 处左边严格为负，矛盾。因此 $\mu>0$。取 $\lambda_*=\alpha/\mu$ 后，所有 $x\in F$ 都有 $L(x,\lambda_*)\ge p_*$；配上弱对偶即得结论。

正是严格可行点让分离面的目标系数不为零，才可以将它归一成一个真实的对偶乘子。这一点和某个最优点是否在边界上，是两件不同的事。

## 13.2 从对偶取等读出 KKT 证书

**定理 13.2（光滑凸情形的 KKT）。** 额外假设 $f,g_i$ 可微。若 $x_*$ 是原可行点并且定理 13.1 的条件成立，则 $x_*$ 最优当且仅当存在 $\lambda\ge0$ 和自由符号的等式乘子 $\eta$，使
$$
\lambda_i g_i(x_*)=0\quad(1\le i\le m),\qquad
\nabla f(x_*)+\sum_i\lambda_i\nabla g_i(x_*)+A^\top\eta=0.
\tag{13.1}
$$
其中充分性不需要严格可行性。

**证明。** 若 $x_*$ 最优，取上一节的 $\lambda_*$。弱对偶的两道不等式在此成为
$$
p_*=d(\lambda_*)\le L(x_*,\lambda_*)\le f(x_*)=p_* .
$$
每一项 $\lambda_{*,i}g_i(x_*)$ 都非正，且总和为零，所以逐项取等。第一道取等说明 $x_*$ 最小化 $L(\cdot,\lambda_*)$ 于 $F$；其梯度与 $\ker A$ 正交，故负梯度在 $\operatorname{im}A^\top$，给某个 $\eta$。反过来，若 (13.1) 成立，凸性使
$L(x,\lambda)\ge L(x_*,\lambda)+\nabla_xL(x_*,\lambda)^\top(x-x_*)=f(x_*)$ 对所有 $x\in F$ 成立。若 $x$ 又原可行，则 $f(x)\ge L(x,\lambda)\ge f(x_*)$，证明最优性。

例如在 $x\le1$、$y\ge0$ 下最小化 $\tfrac12((x-2)^2+y^2)$，最优点是 $(1,0)$。它的两个不等式都取等；第一条乘子为一，第二条乘子为零。取等表示边界碰上了，不要求稍稍放宽边界就能降价。

## 13.3 下界相等还可以没有最优乘子

考虑 $\min x$ 且 $x^2\le0$。唯一可行点是 $0$，原最优值是零，但对 $\lambda>0$，配方给
$$
d(\lambda)=\inf_x(x+\lambda x^2)=-\frac{1}{4\lambda}<0.
$$
$\lambda=0$ 时下确界为 $-\infty$。因此 $\sup_{\lambda\ge0}d(\lambda)=0$，没有数值上的对偶间隙，却没有一个乘子取到这个上确界。不能把「没有间隙」直接换成「存在证书」；这正是严格可行性在定理里补上的信息。

## 习题

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 在 $x+y\le1,\ y\ge0$ 下最小化 $\tfrac12[(x-2)^2+(y-1)^2]$。找出一个严格可行点，再求原最优点与不等式乘子，说明哪个紧约束乘子为零。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 在 $x\le b$ 下最小化 $\tfrac12(x-2)^2$，其中 $b$ 是实参数。求最优值 $v(b)$、最优乘子及 $v'(b)$，比较二者符号。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 在 $x^2\le0$ 下改求最小化 $2x+1$。算出原最优值与对偶上确界，解释为什么在原点找不到有限 KKT 乘子。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 在 $x+y=2$、$x\le1/2$ 下最小化 $\tfrac12[(x-3)^2+(y-1)^2]$。同时求等式乘子、不等式乘子与最优值。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 若 $d(\lambda_*)=p_*$，把右端改为 $g_i(x)\le u_i$。证明新下确界 $v(u)\ge p_*-\langle\lambda_*,u\rangle$。用 $\min e^x$ 且 $-x\le0$ 核对这个界。

</div>

[本章习题解答](SOLUTIONS.md#第十三章)
