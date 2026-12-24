# 第七十三章　总形状大于一时 Dirichlet 密度的分数边界积分

上一章把任意高阶 Stieltjes 变换降低到普通 Cauchy 变换，但反演仍需要在复平面上方作一层正则化。对于 Dirichlet 均值，乘积边界又提供了额外结构：若每个单独形状小于一，则降阶积分经过节点奇性仍保持可积，可直接把复边界代入。得到的密度是带符号分数积分，其符号抵消也能解释一些中间节点处的连续性与尖峰行为。

## 73.1 复边界与直接积分的条件

设实节点 $x_1<\cdots<x_r$，$r\ge2$，$U$ 服从参数 $\beta_i>0$ 的 Dirichlet 分布，令 $X=\sum_iU_ix_i$、$B=\sum_i\beta_i>1$。本章进一步假定

$$
0<\beta_i<1\qquad(1\le i\le r).
$$

上一章给 $G_1(z)=(B-1)\int_0^\infty t^{B-2}\prod_i(z+t-x_i)^{-\beta_i}dt$。对实 $v$ 不等于节点，记

$$
b(v)=\sum_{x_i>v}\beta_i,\qquad
P(v)=\prod_i|v-x_i|^{-\beta_i},\qquad H(v)=\sin(\pi b(v))P(v).
$$

第70章的乘积边界式说明 $-\operatorname{Im}G_B(v+i0)=H(v)$。$H$ 在每个非节点区间连续，且节点附近绝对值被常数倍 $|v-x_i|^{-\beta_i}$ 控制，因此任意有界实区间上绝对可积。注意当 $b(v)>1$ 时正弦可能为负，不能将这个虚部直接视作概率密度。对 $v>x_r$，因 $b(v)=0$，所以 $H(v)=0$。

## 73.2 降阶积分的边界极限

固定真实 $y$ 不等于节点，取 $z=y+i\eta$（$\eta>0$）。由 $\eta$ 增加绝对距离，幂指数实正，乘积模满足

$$
\left|\prod_i(y+t+i\eta-x_i)^{-\beta_i}\right|\le P(y+t)
$$

对几乎处处 $t>0$ 成立。我们验证 $t^{B-2}P(y+t)$ 可积于 $(0,\infty)$：靠近 $t=0$，$y$ 不等于任何节点，所以 $P(y+t)$ 有界；而 $B-2>-1$，零端可积。若 $t_0>0$ 满足 $y+t_0=x_i$，在其邻域 $t^{B-2}$ 有界，其他节点因子有界，唯一奇性为 $|t-t_0|^{-\beta_i}$，可积。最后 $t\to\infty$ 时，$P(y+t)=O(t^{-B})$，整个乘积为 $O(t^{-2})$，亦可积。

因此对每个非节点 $y$，支配收敛给

$$
-\operatorname{Im}G_1(y+i0)
=(B-1)\int_0^\infty t^{B-2}H(y+t)dt.
$$

对不含节点的紧实区间 $J$，还可将极限移过对 $y$ 的区间积分：取 $\epsilon>0$ 小于 $J$ 到任一节点距离的一半；对 $t<\epsilon$，乘积统一有界，$t^{B-2}$ 可积。对充分大的 $t$，同样由一致 $O(t^{-2})$ 控制。中间 $t\in[\epsilon,T]$ 时，$t^{B-2}$ 有界，$\int_J\int_\epsilon^T P(y+t)dt\,dy$ 有限，因为各 $P$ 的奇性可积且内层涉及一个共同有界的 $v=y+t$ 区间。故可用支配收敛处理整个二重积分。

上一章的 Poisson 区间反演现在可用，且第70章已证明 $X$ 无原子。比较在任意不含节点的区间上的概率和得 $X$ 的密度为

$$
\boxed{f_\mu(y)=\frac{B-1}{\pi}\int_y^{x_r}(v-y)^{B-2}\sin(\pi b(v))\prod_i|v-x_i|^{-\beta_i}\,dv}
$$

对 $x_1<y<x_r$ 且非节点成立（作为一份密度代表）。在支撑之外将密度定义为零。这里右端可具有正负两部分，但积分值非负，源于普通 Cauchy 负虚部为非负的 Poisson 核以及逐点边界极限。节点本身的密度代表可任取（或由连续性补上），不会改变分布。当某个 $\beta_i\ge1$ 时，普通的逐点边界代入可能产生不可积奇性；此时仍可依上一章保留复正则化再作反演，而不能不加条件地使用本公式。

## 73.3 两点形状的精确核对

取节点 $a<b$、形状 $\alpha,\beta\in(0,1)$、$B=\alpha+\beta>1$。令 $x=y-a$、$D=b-a$，在 $a<y<b$ 的区间内，尾形状恰为 $\beta$。直接积分式为

$$
f_\mu(y)=\frac{(B-1)\sin(\pi\beta)}{\pi}
\int_y^b(v-y)^{B-2}(v-a)^{-\alpha}(b-v)^{-\beta}dv .
$$

令 $u=(v-y)/(b-y)$，积分化为

$$
(D-x)^{\alpha-1}x^{-\alpha}
\int_0^1u^{B-2}(1-u)^{-\beta}
\left(1+\frac{D-x}{x}u\right)^{-\alpha}du.
$$

注意 $(B-1)+(1-\beta)=\alpha$。由第62章的两坐标 Dirichlet 恒等式（或直接 Beta 变量的分式换元），该积分为

$$
\mathrm B(B-1,1-\beta)\left(\frac Dx\right)^{-(B-1)}.
$$

代回并化简常数，利用 Gamma 反射公式，

$$
\frac{(B-1)\sin(\pi\beta)}{\pi}\mathrm B(B-1,1-\beta)
=\frac{\Gamma(B)}{\Gamma(\alpha)\Gamma(\beta)}
=\frac1{\mathrm B(\alpha,\beta)}.
$$

最终得到

$$
f_\mu(y)=\frac{(y-a)^{\beta-1}(b-y)^{\alpha-1}}{(b-a)^{B-1}\mathrm B(\alpha,\beta)},
$$

确实与 $U_2\sim\operatorname{Beta}(\beta,\alpha)$ 的线性变量换元相符。这里总形状大于一，并不意味着原密度必然有界：两形状均小于一时，端点的 Beta 密度仍可能发散。

## 73.4 整数总形状的分段微分及尖峰

若总形状恰为整数 $B=k\ge2$、仍有 $\beta_i<1$，令 $H$ 如前，直接密度可写为

$$
f_\mu(y)=\frac{k-1}{\pi}\int_y^{x_r}(v-y)^{k-2}H(v)dv,\qquad x_1<y<x_r.
$$

$H$ 在整个节点区间绝对可积，所以这个表达在内部节点也有意义（可取为连续密度代表）。对指数 $\ell>0$ 的积分 $J_\ell(y)=\int_y^{x_r}(v-y)^\ell H(v)dv$，使用 Fubini 或差商直接验证 $J_\ell'(y)=-\ell J_{\ell-1}(y)$（当 $\ell$ 为正整数），且每个 $J_\ell$ 连续；$J_0$ 本身是连续的绝对连续积分函数，在非节点处有导数 $-H(y)$。于是 $f_\mu$ 至少具有直到 $k-2$ 阶的连续微分，并在非节点处满足

$$
f_\mu^{(k-1)}(y)=\frac{(-1)^{k-1}(k-1)!}{\pi}H(y).
$$

这条结论是一般情形下的统一光滑性保证，并不排除特殊参数的额外光滑性。比如 $k=2$ 保证连续密度，但斜率在节点处可能发散。

取 $x_1=0,x_2=1,x_3=2$，各形状 $\beta_i=2/3$，所以 $B=2$。在 $(0,1)$ 上尾形状 $4/3$ 的正弦为 $-\sqrt3/2$，在 $(1,2)$ 上尾形状 $2/3$ 的正弦为 $\sqrt3/2$。故连续密度满足

$$
f_\mu'(y)=
\begin{cases}
\frac{\sqrt3}{2\pi}|y(y-1)(y-2)|^{-2/3},&0<y<1,\\
-\frac{\sqrt3}{2\pi}|y(y-1)(y-2)|^{-2/3},&1<y<2.
\end{cases}
$$

密度在中点一达到唯一峰值，且由反射对称性两侧相同；在 $1$ 附近 $|y(y-2)|^{-2/3}\to1$，积分导数得

$$
f_\mu(1)-f_\mu(1\pm h)\sim \frac{3\sqrt3}{2\pi}h^{1/3}\qquad(h\downarrow0).
$$

因此中间节点处会产生连续但不可微的尖峰。这是分数形状的 Dirichlet 均值与整数形状分段多项式样条之间明显的定性区别。

## 73.5 习题

<div data-mb-exercise="ch73-ex01">

证明在每个单独形状小于一且总形状大于一时，对任意非节点 $y$，降阶积分的边界极限可逐点取出，明确零端、节点和无穷端的可积主控。

</div>

<div data-mb-exercise="ch73-ex02">

证明在不含节点的紧实区间上可把边界极限移入二重积分，并结合 Poisson 区间反演推出密度公式。说明为什么不能任意省略 $\beta_i<1$ 的条件。

</div>

<div data-mb-exercise="ch73-ex03">

对两点形状 $\alpha,\beta\in(0,1)$、$B=\alpha+\beta>1$ 严格核对密度公式还原 Beta 密度，给出变量换元及常数计算。

</div>

<div data-mb-exercise="ch73-ex04">

设 $B=k\ge2$ 为整数且各形状小于一，通过积分微分证明连续微分到 $k-2$ 阶，并计算非节点处第 $k-1$ 阶导数。

</div>

<div data-mb-exercise="ch73-ex05">

对节点 $0,1,2$、各形状 $2/3$，求连续密度的导数符号、峰值位置及中点两侧 $h^{1/3}$ 尖峰的精确系数；结合矩公式求均值方差。

</div>

[本章习题解答](SOLUTIONS.md#第七十三章)
