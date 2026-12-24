# 第七十章　单位总形状 Dirichlet 均值的 Cauchy 变换反演

第69章对整数形状的 Dirichlet 均值使用合流差商。一般实数形状无法通过复制有限个节点归约到这种形式。不过第62章的乘积恒等式还带来另一条道路：当总形状恰为一时，它给出随机均值的完整 Cauchy 变换，可以由复平面边界值直接恢复概率密度。本章建立此反演，下一章再讨论总形状小于一时的分数积分。

## 70.1 从正实数到复变换

设 $r\ge2$，$x_1<\cdots<x_r$ 为实数节点，形状参数 $\beta_i>0$、$B=\sum_i\beta_i$，$\boldsymbol U\sim\operatorname{Dirichlet}(\boldsymbol\beta)$。记 $X=\sum_i x_iU_i$，其分布为 $\mu$，支撑包含于 $[x_1,x_r]$。相同节点可按第62章合并。本章首先不限制 $B$。

用主值对数定义 $w^{-c}=\exp(-c\operatorname{Log}w)$ 于复平面去掉非正实轴的区域。对 $\Omega=\mathbb C\setminus(-\infty,x_r]$ 中的 $z$，定义

$$
G_B(z)=\int (z-x)^{-B}\,d\mu(x).
$$

这是解析函数：在 $\Omega$ 的任意紧子集上，$z-x$ 随 $x\in[x_1,x_r]$ 不靠近分支割线或零点，函数及各阶 $z$ 导数一致有界，故可在积分号内微分。乘积函数 $\prod_i(z-x_i)^{-\beta_i}$ 在同一区域解析。对于 $z>x_r$，第62章恒等式以 $a_i=z-x_i>0$ 代入给 $G_B(z)=\prod_i(z-x_i)^{-\beta_i}$。由恒等定理（$\Omega$ 连通），

$$
\boxed{G_B(z)=\prod_{i=1}^r(z-x_i)^{-\beta_i}\qquad(z\in\Omega).}
$$

对实数 $t$ 不等于节点，令

$$
b(t)=\sum_{i:x_i>t}\beta_i,\qquad P(t)=\prod_i|t-x_i|^{-\beta_i}.
$$

由上半平面趋向 $t$，每个负实因子的辐角趋于 $\pi$、每个正实因子辐角趋于零。所以

$$
G_B(t+i0)=e^{-i\pi b(t)}P(t).
$$

右侧在不含节点的任意紧实区间上一致为极限。下半平面的值则是它的复共轭。分支方向决定虚部符号，不能把所有实数因子一律当成正数。

## 70.2 不同节点下均值分布无原子

Dirichlet 权重在单纯形的 $r-1$ 个自由坐标上具有 Lebesgue 密度。记 $u_r=1-\sum_{i<r}u_i$，则

$$
X=x_r+\sum_{i=1}^{r-1}(x_i-x_r)u_i.
$$

系数 $x_1-x_r\ne0$。在固定其余自由坐标时，关于 $u_1$ 是非恒定的仿射函数，所以任一一维 Lebesgue 零集的逆像在这条坐标线上为零集。将权重密度在单纯形外延拓为零，对所有自由坐标应用 Tonelli 定理，得到 $X$ 的分布对一维 Lebesgue 测度绝对连续。特别地任何节点都没有正概率（尽管节点附近的密度可能发散）。

若全体节点本来相同，只剩一个节点，则 $X$ 恒定，必须保留单点原子；下文的密度公式不包括这种退化情况。

## 70.3 当 B=1 时的反演

取 $B=1$，此时 $G_1(z)=\int(z-x)^{-1}\,d\mu(x)$ 为 Cauchy 变换。对 $\eta>0$，

$$
-\frac1\pi\operatorname{Im}G_1(t+i\eta)=\int\frac{\eta}{\pi((t-x)^2+\eta^2)}\,d\mu(x).
$$

若实区间 $[a,b]$ 不含节点，由乘积边界公式，左侧一致趋于 $\pi^{-1}\sin(\pi b(t))P(t)$；此处 $b(t)$ 表示形状尾和，与区间端点 $b$ 不同。另一方面在 $[a,b]$ 上积分，再交换非负积分，

$$
\int_a^b-\frac1\pi\operatorname{Im}G_1(t+i\eta)\,dt
=\int\frac1\pi\left[\arctan\frac{b-x}{\eta}-\arctan\frac{a-x}{\eta}\right]d\mu(x).
$$

方括号除以 $\pi$ 在 $\eta\downarrow0$ 时趋于开区间指示函数（端点值为 $1/2$），且一致被一控制。因为 $\mu$ 无原子，支配收敛给极限 $\mu((a,b))$。与乘积极限比较可知，任一无节点区间上的概率均由下式积分：

$$
\boxed{f_\mu(t)=\frac{\sin(\pi b(t))}{\pi}\prod_i|t-x_i|^{-\beta_i},\qquad t\notin\{x_1,\ldots,x_r\}.}
$$

在最左节点之外 $b(t)=1$，在最右之外 $b(t)=0$，故密度为零；在每个相邻节点之间 $0<b(t)<1$，密度严格正。各 $\beta_i<1$，所以节点附近除可积的 $|t-x_i|^{-\beta_i}$ 奇性外其余因子均有界，逐段积分有意义。由区间反演和节点无原子，整个密度积分必为一。这里归一化并非外加，而由 Cauchy 变换的概率解释推出。

## 70.4 两点 Beta 检验及三点密度

对于 $x_1=a<x_2=b$、$\beta_1+\beta_2=1$，尾和在中间区间正好是 $\beta_2$，所以

$$
f_\mu(t)=\frac{\sin(\pi\beta_2)}{\pi}(t-a)^{-\beta_1}(b-t)^{-\beta_2},\qquad a<t<b.
$$

因为 $X=a+(b-a)U_2$，$U_2$ 服从 Beta$(\beta_2,\beta_1)$，其密度在变换到 $t$ 后为

$$
\frac{(t-a)^{\beta_2-1}(b-t)^{\beta_1-1}}
{(b-a)^{\beta_1+\beta_2-1}\mathrm B(\beta_2,\beta_1)}.
$$

利用总和一及 Gamma 反射公式 $\mathrm B(\beta_2,1-\beta_2)=\pi/\sin(\pi\beta_2)$，两式一致。特别地，$\beta_1=\beta_2=1/2$ 给著名的反正弦密度 $1/[\pi\sqrt{(t-a)(b-t)}]$。

例如三个节点 $0,1,2$、形状各为 $1/3$ 时，$t\in(0,1)$ 的尾和为 $2/3$，在 $(1,2)$ 则为 $1/3$。两段的正弦值相同，所以

$$
f_\mu(t)=\frac{\sqrt3}{2\pi}|t(t-1)(t-2)|^{-1/3},\qquad 0<t<2,\quad t\ne1.
$$

由节点和参数的反射对称性，分布关于 $1$ 对称。每侧质量为 $1/2$，均值为 $1$；由第62章的矩公式，方差为 $(1/3+0+1/3)/2=1/3$。此例直观显示中间节点处也可出现可积奇性，而不是均匀单纯形情形的分段多项式。

## 70.5 习题

<div data-mb-exercise="ch70-ex01">

从正实乘积恒等式严格推出复变量公式，并确定上半平面趋向无节点实数 $t$ 的辐角和虚部。

</div>

<div data-mb-exercise="ch70-ex02">

用 Dirichlet 单纯形密度证明均值分布绝对连续，说明所有节点相等时为什么必须例外处理。

</div>

<div data-mb-exercise="ch70-ex03">

通过 Poisson 核积分证明总形状一的密度反演，处理节点处的可积奇性及密度归一化。

</div>

<div data-mb-exercise="ch70-ex04">

对于两点节点，用 Beta 密度独立核对反演公式；在各形状 $1/2$ 时，求 $\mathbb P(X\le t)$（$a<t<b$）。

</div>

<div data-mb-exercise="ch70-ex05">

计算节点 $0,1,2$、形状各 $1/3$ 的密度、两侧质量、均值和方差，说明中间节点是否产生原子。

</div>

[本章习题解答](SOLUTIONS.md#第七十章)
