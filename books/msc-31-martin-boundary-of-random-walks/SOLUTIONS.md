# 习题解答

## 第一章　把同一目标的到达机会相除

<div data-mb-solution="martin-01-first-step-kernel-answer" data-mb-for="martin-01-first-step-kernel">

**1.1　目标点的源项。** 此时 $q=1/4$、$\rho=1/3$，对角 Green 值 $1/(p-q)=2$。$H(0,1)=H(1,1)=1$，而 $H(2,1)=1/3$，故 $G(0,1)=G(1,1)=2$，$G(2,1)=2/3$。归一化得到 $K_0(0,1)=K_0(1,1)=1$，$K_0(2,1)=1/3$，所以在 $x=1$ 处

$$
K_0(1,1)-pK_0(2,1)-qK_0(0,1)=1-\tfrac34\cdot\tfrac13-\tfrac14=\tfrac12=\frac{1}{G(0,1)}.
$$

</div>

<div data-mb-solution="martin-01-barriers-answer" data-mb-for="martin-01-barriers">

**1.2　有无右障碍的命中概率。** 由 $\rho=1/2$，在右端 $2$ 前命中左端 $-2$ 的概率为

$$
\frac{\rho^{0-(-2)}-\rho^{2-(-2)}}{1-\rho^{2-(-2)}}=\frac{1/4-1/16}{1-1/16}=\frac15.
$$

从 $0$ 最终命中 $-2$ 的概率为 $\rho^2=1/4$。有限区间几乎必然退出，所以先到 $2$ 的概率为 $4/5$。从 $2$ 重新出发到 $-2$ 的概率是 $\rho^4=1/16$。两段事件的合成概率为 $(4/5)(1/16)=1/20$，正等于 $1/4-1/5$。合成可对首次到 $2$ 的时间求和并用 Markov 性。

</div>

<div data-mb-solution="martin-01-reference-point-answer" data-mb-for="martin-01-reference-point">

**1.3　改换参考点。** 不可约性使两个分母均为正，故

$$
K_{o'}(x,y)=\frac{G(x,y)}{G(o',y)}=\frac{K_o(x,y)}{K_o(o',y)}.
$$

若 $K_o(x,y_j)\to h(x)$ 对每个 $x$ 成立，引理 1.2 的坐标下界给出 $h(o')>0$，所以 $K_{o'}(x,y_j)\to h(x)/h(o')$。有偏线的左端在 $o=0$ 归一化时是 $h(x)=\rho^x$，改用 $o'=2$ 得 $\rho^{x-2}$。

</div>

<div data-mb-solution="martin-01-two-harmonic-data-answer" data-mb-for="martin-01-two-harmonic-data">

**1.4　两处数据辨认两个方向。** 对 $p=3/4$ 有 $\rho=1/3$，正文的递推表明 $h(x)=A+B(1/3)^x$。代入两处数据得到 $A+B=5$ 与 $A+B/3=3$，相减为 $2B/3=2$，故 $B=3$、$A=2$。系数均非负。$h(-2)=2+3\cdot9=29$。

</div>

<div data-mb-solution="martin-01-symmetric-line-answer" data-mb-for="martin-01-symmetric-line">

**1.5　对称游走为何不能直接归一。** 在 $a<x<b$ 内，左先到概率满足 $2u(x)=u(x-1)+u(x+1)$，所以相邻差分常数。用 $u(a)=1$ 与 $u(b)=0$ 得 $u(x)=(b-x)/(b-a)$。$x>y$ 时令 $a=y$、$b\to\infty$，这个概率趋于 $1$。$x<y$ 时令 $b=y$、$a\to-\infty$，右先到概率 $(x-a)/(y-a)$ 亦趋于 $1$。两类事件都递增到最终命中，$x=y$ 时在零时刻已命中。离开 $y$ 后，任一邻点最终都以概率 $1$ 命中 $y$，故首次回返概率为 $1$。访问次数期望 $\sum_{k\ge0}1^k=\infty$。由首次命中分解，$G(o,y)$ 和 $G(x,y)$ 都无穷，不能用正文的有限 Green 值比定义 $K_o$。

</div>

## 第二章　树上的每一条射线怎样决定调和核

<div data-mb-solution="martin-02-regular-tree-kernel-answer" data-mb-for="martin-02-regular-tree-kernel">

**2.1　四度树上逐项算核。** 由命题 2.1，$d(x,y)=2$ 时 $G(x,y)=(3/2)3^{-2}=1/6$。对所给深度及公共路径长度，$d(x,y)=3+4-2=5$，故 $K_o(x,y)=3^{4-5}=1/3$。取给定的端 $\xi$ 时也有 $K_o(x,\xi)=3^{2-3}=1/3$。$x$ 不在 $\xi$ 的射线上，向父顶点一步时深度变为 $2$ 而公共长度仍为 $1$，核值为 $1$。三个子顶点深度为 $4$，公共长度仍为 $1$，各自的核值为 $1/9$。四个值的平均为 $(1+3/9)/4=1/3$。

</div>

<div data-mb-solution="martin-02-distinct-ends-answer" data-mb-for="martin-02-distinct-ends">

**2.2　在哪个坐标辨认分岔。** 在 $v$ 处分别有 $\ell(v,\xi)=n+1$ 与 $\ell(v,\zeta)=n$，故

$$
K_o(v,\xi)=b^{n+1},\qquad K_o(v,\zeta)=b^{n-1}.
$$

其比值为 $b^2>1$。若目标在 $\xi$ 或 $\zeta$ 上，且深度至少 $n+1$，则其在坐标 $v$ 的核值已和相应的边界核相同。交替选取深度趋于无穷的目标，得到两个不同的子列读数，故该坐标不收敛，也不能逐点收敛。

</div>

<div data-mb-solution="martin-02-constant-representing-measure-answer" data-mb-for="martin-02-constant-representing-measure">

**2.3　常值函数的边界质量。** 由圆柱质量公式，对 $|v|=n\ge1$，

$$
\nu_1(C(v))=\frac{1-b^{-1}}{b^n-b^{n-2}}=\frac{1}{(b+1)b^{n-1}}.
$$

深度一有 $b+1$ 个点，之后每点有 $b$ 个子点，故深度 $n$ 的顶点数是 $(b+1)b^{n-1}$。圆柱质量相加为 $1$。根的 $b+1$ 条分支等分总质量，每个非根圆柱的 $b$ 条直接子分支再等分父圆柱质量。

</div>

<div data-mb-solution="martin-02-two-end-mixture-answer" data-mb-for="martin-02-two-end-mixture">

**2.4　从两端的混合恢复质量。** 令 $h(x)=\frac13K_o(x,\xi)+\frac23K_o(x,\zeta)$。它是非负调和的且 $h(o)=1$。根邻点记作 $v_\xi,v_\zeta,v_*$，前两个在指定射线上，第三个在另一分支。核在所属的深度一分支取 $2$，在另两分支取 $1/2$，所以

$$
h(v_\xi)=\tfrac13\cdot2+\tfrac23\cdot\tfrac12=1,\qquad
h(v_\zeta)=\tfrac13\cdot\tfrac12+\tfrac23\cdot2=\tfrac32,\qquad h(v_*)=\tfrac12.
$$

这三值的平均正是 $1$。在 $\xi$ 上的深度二顶点 $w$，两核分别为 $4$ 与 $1/4$，所以 $h(w)=4/3+1/6=3/2$。因 $w^-=v_\xi$，质量公式给出 $\nu(C(w))=(3/2-(1/2)\cdot1)/(4-1)=1/3$。

</div>

<div data-mb-solution="martin-02-zero-cylinder-answer" data-mb-for="martin-02-zero-cylinder">

**2.5　边质量为零时的后代值。** 题设使 $\nu_h(C(v))=0$。每个后代 $w$ 的圆柱包含在 $C(v)$ 中，测度非负，所以也有 $\nu_h(C(w))=0$。圆柱公式给出 $h(w)=b^{-1}h(w^-)$。沿从 $v^-$ 到 $w$ 的路径反复使用该关系，过 $|w|-|v^-|$ 条边，得到所求等式。若 $\xi\notin C(v)$，它在到达 $v$ 之前已经与 $[o,v]$ 分开，所以 $\ell(w,\xi)=\ell(v^-,\xi)$。直接取核值之比为 $b^{2\ell(w,\xi)-|w|-(2\ell(v^-,\xi)-|v^-|)}=b^{-(|w|-|v^-|)}$，恰是上式。

</div>
