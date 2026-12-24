# 第三十九章　近临界存活规模与多祖先复合 Poisson 极限

近临界分枝过程在一个与均值扰动相匹配的长时间窗内，单祖先存活概率很小。然而那些仍然存活的家系可能已经增长到与观察时间同阶的规模，从平均值本身看不出这种稀少而较大的群体。本章延续上一章的统一倒数时钟，从生成函数的小初值识别单家系的条件规模极限，再将许多独立初始家系合并，严格得到一个带灭绝原子和指数分量的复合 Poisson 分布。

## 39.1 用小初值追踪 Laplace 变换

沿用[上一章](38_near_critical_bounded_offspring_survival_clock.md)的有界后代三角数组，其中 $m_n=1+\lambda/n+o(1/n)$、$b_n\to b>0$，并记 $g_n(x)=1-f_n(1-x)$。单始祖生成函数是 $f_n$ 的逐代复合。对固定 $s>0$，定义

$$
 u_{n,j}(s)=1-\mathbb E e^{-sZ^{(n)}_j/n}.
$$

由生成函数递推，

$$
 u_{n,0}(s)=1-e^{-s/n},
 \qquad u_{n,j+1}(s)=g_n(u_{n,j}(s)).
$$

这与生存概率递推完全相同，区别在于初值为 $1-e^{-s/n}$ 而非一。

**定理 39.1（小初值时钟）。** 对固定 $s,t>0$，

$$
 n u_{n,\lfloor nt\rfloor}(s)\longrightarrow
 V_t(s)=\left(\frac{e^{-\lambda t}}s+bH_\lambda(t)\right)^{-1}.
 \tag{39.1}
$$

收敛对固定 $s$ 在 $t$ 的任意有界闭区间 $[0,T]$ 上一致成立（在 $t=0$ 令 $H_\lambda(0)=0$）。

**证明。** 所有 $u_{n,j}(s)>0$，且 $g_n(x)\le m_nx$，所以 $u_{n,j}(s)\le m_n^j(1-e^{-s/n})\le C_{T,s}/n$ 对 $j\le Tn$ 成立。用上一章（38.3）倒数化并迭代，得到

$$
 \begin{aligned}
 \frac1{u_{n,j}(s)}
 &=\frac{m_n^{-j}}{1-e^{-s/n}}
 +\frac{b_n}{m_n^2}\sum_{\ell=0}^{j-1}m_n^{-\ell}\\
 &\quad+\sum_{h=0}^{j-1}m_n^{-(j-1-h)}\varepsilon_n(u_{n,h}(s)).
 \end{aligned}
$$

所有指数权重一致有界，且每个余项都是 $O(1/n)$，因此最后一和为 $O(1)$，统一于 $j\le Tn$。将等式除以 $n$，第一项在 $j=\lfloor nt\rfloor$ 时一致趋向 $e^{-\lambda t}/s$，第二项由上一章的 Riemann 和论证一致趋向 $bH_\lambda(t)$。极限和在 $[0,T]$ 上有严格正下界，故可取倒数得到（39.1）。

## 39.2 存活家系的条件规模

设 $t>0$ 固定，定义

$$
 c_t=b e^{\lambda t}H_\lambda(t)
 =\begin{cases} b(e^{\lambda t}-1)/\lambda,&\lambda\ne0,\\ bt,&\lambda=0.\end{cases}
 \tag{39.2}
$$

此量严格正，无论近临界参数取什么符号。

**定理 39.2（近临界条件指数极限）。** 从一个祖先开始，以第 $\lfloor nt\rfloor$ 代仍非空为条件，

$$
 \mathcal L(Z^{(n)}_{\lfloor nt\rfloor}/n\mid Z^{(n)}_{\lfloor nt\rfloor}>0)
 \ \Longrightarrow\ \operatorname{Exp}(\text{均值 }c_t).
 \tag{39.3}
$$

**证明。** 写 $j=\lfloor nt\rfloor$、$q=q_{n,j}$。在灭绝事件上 $Z^{(n)}_j=0$，所以任意 $s>0$ 满足

$$
 \mathbb E[e^{-sZ^{(n)}_j/n}\mid Z^{(n)}_j>0]
 =1-\frac{u_{n,j}(s)}{q_{n,j}}.
$$

由上一章的生存极限 $nq_{n,j}\to1/(bH_\lambda(t))$ 和（39.1），该式趋向

$$
 1-bH_\lambda(t)V_t(s)
 =\frac1{1+s b e^{\lambda t}H_\lambda(t)}
 =\frac1{1+sc_t}.
$$

这是均值 $c_t$ 的指数概率分布的 Laplace 变换，在零处连续且取值一。由非负随机变量的 Laplace 变换连续性定理，得到弱收敛（39.3）。

## 39.3 一阶及二阶矩的独立核对

条件分布的收敛本身不能自动保证矩收敛。在这一有界后代模型里，可以直接利用分枝矩递推检查它。

**命题 39.3（条件矩极限）。** 仍从一个祖先出发，对固定 $t>0$，条件于第 $j=\lfloor nt\rfloor$ 代非空，有

$$
 \lim_n\mathbb E(Z^{(n)}_j/n\mid Z^{(n)}_j>0)=c_t,\qquad
 \lim_n\mathbb E[(Z^{(n)}_j/n)^2\mid Z^{(n)}_j>0]=2c_t^2 .
 \tag{39.4}
$$

**证明。** 分枝条件均值给 $\mathbb EZ^{(n)}_j=m_n^j$。记 $B_{n,j}=\mathbb E[Z^{(n)}_j(Z^{(n)}_j-1)]$。对 $k$ 个个体的后代总数取二阶阶乘矩，来自相同父个体的项为 $2b_nk$，来自不同父个体的项为 $m_n^2 k(k-1)$。故

$$
 B_{n,j+1}=m_n^2B_{n,j}+2b_nm_n^j,\quad B_{n,0}=0.
$$

将递推展开可得

$$
 B_{n,j}=2b_nm_n^{2j-2}
       \sum_{\ell=0}^{j-1}m_n^{-\ell}
       \quad (j\ge1).
$$

当 $j=\lfloor nt\rfloor$，有 $m_n^j\to e^{\lambda t}$、$B_{n,j}/n\to 2b e^{2\lambda t}H_\lambda(t)$。在灭绝事件上 $Z^{(n)}_j$ 及其平方均为零，因此条件一阶矩是 $m_n^j/(nq_{n,j})$，趋向 $b e^{\lambda t}H_\lambda(t)=c_t$。条件二阶矩是

$$
 \frac{B_{n,j}+m_n^j}{n^2 q_{n,j}}
 \longrightarrow 2b^2e^{2\lambda t}H_\lambda(t)^2=2c_t^2.
$$

这与刚得到的指数分布的矩一致，故不仅有分布收敛，也有这两个矩的实际收敛。

## 39.4 与观察尺度同阶的初始群体

考虑第 $n$ 行从 $k_n$ 个祖先开始的过程，$k_n/n\to x\ge0$，记其第 $j$ 代总个体数为 $S^{(n)}_j$。不同祖先的家系独立，因此它是 $k_n$ 个单始祖过程的和。

**定理 39.4（多祖先时的复合 Poisson 极限）。** 对固定 $t>0$、$j=\lfloor nt\rfloor$，$S^{(n)}_j/n$ 收敛分布到

$$
 W_t=\sum_{i=1}^{J_t} E_i,\qquad
 J_t\sim\operatorname{Poisson}\left(\frac{x}{bH_\lambda(t)}\right),
 \tag{39.5}
$$

其中 $E_i$ 独立同分布为均值 $c_t$ 的指数分布、独立于 $J_t$。空和为零。当 $x=0$ 时极限退化为零。并且实际灭绝概率满足

$$
 \lim_nP(S^{(n)}_j=0)=\exp[-x/(bH_\lambda(t))].
 \tag{39.6}
$$

**证明。** 由祖先家系独立，对任意 $s>0$，

$$
 \mathbb E e^{-sS^{(n)}_j/n}=(1-u_{n,j}(s))^{k_n}.
$$

利用（39.1），$u_{n,j}(s)=O(1/n)$，故 $k_n\log(1-u_{n,j}(s))=-k_nu_{n,j}(s)+O(k_nu_{n,j}(s)^2)\to-xV_t(s)$，其中平方误差趋零。因此总规模的 Laplace 变换趋于 $\exp[-xV_t(s)]$。注意

$$
 V_t(s)=\frac1{bH_\lambda(t)}
              \left(1-\frac1{1+sc_t}\right).
$$

若令 $J_t$ 为（39.5）的 Poisson 变量，条件于 $J_t$ 时复合和的变换为 $(1+sc_t)^{-J_t}$；再用 Poisson 生成函数，恰得 $\exp[-xV_t(s)]$。由 Laplace 变换连续性定理，得到所述弱收敛。

所有始祖家系共同灭绝的概率为 $(1-q_{n,j})^{k_n}$。由上一章 $nq_{n,j}\to1/(bH_\lambda(t))$，同样展开对数，直接得到（39.6）。这个结论不是直接从弱收敛推出的，因为零点恰为极限分布的一个原子。

**例题 39.5（临界的有限规模始祖群）。** 若 $\lambda=0,b=1/2,t=2$ 且 $k_n/n\to3$，则 $bH_\lambda(t)=1,c_t=1$。极限为三个期望存活家系的 Poisson 和，每个家系规模为单位均值指数分布；其实际灭绝概率趋向 $e^{-3}$。由复合 Poisson 分布的条件均值、条件方差，极限均值为三、方差为六。它们也是 $\lambda=0$ 时许多独立家系稀少存活与较大规模共同造成的波动。

## 39.5 小结：稀少存活与指数质量极限

原始生存概率由初值一的生成函数倒数递推确定；使用初值 $1-e^{-s/n}$ 则得到 Laplace 变换的非线性湮灭量。将二者取比，精确识别单家系存活条件下的指数规模极限，再用阶乘矩公式独立核对前两阶矩。当初始家系数增长到 $n$ 阶时，稀少存活的家系数量出现 Poisson 极限，每个存活家系带一个指数规模，从而总规模是复合 Poisson 分布。

## 习题

[查看本章题解](SOLUTIONS.md#第三十九章)

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** $\lambda=0,b=1,t=3$。求条件规模极限的均值、方差及生存概率乘 $n$ 的极限。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 取 $\lambda=\log2,b=1/2,t=1$，计算 $c_t$、单始祖生存系数和条件规模 Laplace 变换。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 对固定一行后代均值 $m=1$、二阶阶乘矩 $2b$，由命题 39.3 的递推计算任意代数 $j$ 的方差。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 在 $\lambda=0,b=1/2,t=1$ 时，从 $k_n/n\to2$ 的许多祖先出发，求极限家系数分布、每个家系质量分布、总量极限的均值、方差及灭绝原子。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 若 $k_n$ 趋于无穷但 $k_n/n\to0$，证明第 $\lfloor nt\rfloor$ 代有至少一个存活家系的概率趋零，并说明总规模除以 $n$ 的分布极限。

</div>
