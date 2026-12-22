# 第十三章　Crofton 公式：平均每条直线穿过几次

测一条复杂曲线的长度，不一定要沿着它走。可以用一把平行的直线从一侧扫到另一侧，数每条线穿过曲线几次，再把扫描方向转一整圈的无向角度。单一方向只看见曲线沿该方向变化的分量；把所有方向平均，正好补回这个损失。关键是按截线交点的数目计权，而不是只量投影集有多长。

## 13.1 一个方向只能量到切线的投影

设 $E\subset\mathbb R^2$ 是 Borel 可数一维整流集，并且长度局部有限。取 $0\le\theta<\pi$，记
$$
u_\theta=(\cos\theta,\sin\theta),\quad
p_\theta(x)=u_\theta\cdot x,\quad
L_{\theta,t}=\{x:p_\theta(x)=t\}.
$$
$\theta$ 是截线的法向角，并不是它的切向角；$t$ 有符号，同一无向直线只在这样一个半圈中记录一次。记 $N_E(\theta,t)=\#(E\cap L_{\theta,t})$，允许为无穷。由第十一章，在 $\mathscr H^1$ 几乎每个 $x\in E$ 有近似切线，取其任一单位方向为 $\tau_E(x)$；公式中只用绝对点积，不依赖正反选择。

**命题 13.1（单个方向的计数公式）。** 对每个固定 $\theta$，
$$
\int_{\mathbb R}N_E(\theta,t)\,dt
=\int_E |u_\theta\cdot\tau_E(x)|\,d\mathscr H^1(x).
\tag{13.1}
$$

**证明。** 按第十一章定理 11.3 的分解，将 $E$ 去掉一份零长集 $Z$ 后，写成不交的 Borel 块 $G_i=\gamma_i(A_i)$，各 $\gamma_i$ 在有界区间上 Lipschitz，在 Borel 子集 $A_i$ 上双 Lipschitz、可微且速度非零。此处可取 $\tau_E(\gamma_i(s))=\gamma_i'(s)/|\gamma_i'(s)|$，除一个零长例外外，它与近似切线一致；导数的 Borel 性与这些块的可逆性也给可测代表。

对实值曲线 $p_\theta\circ\gamma_i$ 应用第十章带重数的面积公式，得到
$$
\int_{\mathbb R}\#(G_i\cap L_{\theta,t})\,dt
=\int_{A_i}|u_\theta\cdot\gamma_i'(s)|\,ds.
$$
左边可以按图形交点计数，因为 $\gamma_i$ 在 $A_i$ 上单射。右边再用同一章的单射块带权公式，就是 $\int_{G_i}|u_\theta\cdot\tau_E|\,d\mathscr H^1$。$p_\theta(Z)$ 是零测集，因为投影 $1$-Lipschitz，所以几乎每个 $t$ 看不到遗漏的 $Z$。对不交块相加就得结论。方向与切线垂直的部分可以投影到零测值，即使少数截线上会积累无穷多个交点。

## 13.2 为什么能把不同方向的计数加起来

**定理 13.2（平面 Crofton 长度公式）。** 在上述假设下，
$$
\mathscr H^1(E)=\frac12\int_0^\pi\int_{\mathbb R}
           N_E(\theta,t)\,dt\,d\theta .
\tag{13.2}
$$
交点计数在二元参数 $(\theta,t)$ 中 Lebesgue 可测（取乘积测度的完备化），允许两边为无穷。

**证明。** 先补上联合可测性，不能只从每个方向的可测性推出。若 $K\subset E$ 紧，给正整数 $m$，条件 $N_K(\theta,t)\ge m$ 等价于存在 $m$ 个在 $K$ 中的截线交点，它们两两相距至少 $1/r$，其中 $r$ 可以在正整数中任取其一。对固定 $r$，把这些点作为附加变量：条件在 $\theta\in[0,\pi]$、$t$ 的一个包含 $p_\theta(K)$ 的闭有界区间以及 $K^m$ 的乘积里是闭的。因此投到 $(\theta,t)$ 后仍是紧集；对 $r$ 取可数并，再限于半开角区间，给出 Borel 集。由此 $N_K$ 可测。

第十一章引理 11.2 中的紧近似应用到前述各双 Lipschitz 块：在每个有界 Borel 参数集内用 Lebesgue 内正则性取紧集，送到 $E$ 内，遗漏部分的长度为零。将得到的所有紧集列为 $K_j\subset E$，取前 $j$ 个的有限并 $Q_j$，使 $Q_j$ 紧且递增。于是 $N_{\bigcup_j Q_j}=\sup_j N_{Q_j}$，是可测函数。对余下的零长集 $Z=E\setminus\bigcup_j Q_j$，为每个整数 $r\ge1$ 用球 $B(x_i,r_i)$ 覆盖它且 $\sum_i r_i<2^{-r}$。遇到哪个球，截线参数就满足 $|t-p_\theta(x_i)|\le r_i$。这些 Borel 带的并在乘积空间的测度不超过 $2\pi\,2^{-r}$，由对每个角度量出各带的 $t$ 长度得到。遇到 $Z$ 的参数同时在所有这些并里，故包含于同一个乘积零测集。这样 $N_E$ 在完备乘积测度下可测。

现在用命题 13.1 与 Tonelli（右侧被积函数可由逐块选择的 $\tau_E$ 写出一个非负联合可测代表）：
$$
\begin{aligned}
\int_0^\pi\int_{\mathbb R} N_E(\theta,t)\,dt\,d\theta
&=\int_E\left(\int_0^\pi |u_\theta\cdot\tau_E(x)|\,d\theta\right)d\mathscr H^1(x)\\
&=2\,\mathscr H^1(E).
\end{aligned}
$$
最后一步因为对任一单位切向，内积分平移角度后仍是半圈上的 $|\cos|$ 积分，等于 $2$。公式没有对倒向作第二次计数；若改用 $[0,2\pi)$ 的有向法向角，前因子会变成 $1/4$。这一按直线计量的思想起源于 [Crofton 的原论文](https://doi.org/10.1098/rstl.1868.0008)。

## 13.3 凸边界只需量投影宽度

**推论 13.3（平面凸集的 Cauchy 周长公式）。** 若 $K\subset\mathbb R^2$ 为有非空内部的紧凸集，且其边界一维整流、长度局部有限（例如凸多边形或具有 $C^1$ 边界者），定义
$$
w_K(\theta)=\max_{x\in K}p_\theta(x)-\min_{x\in K}p_\theta(x).
$$
则 $\mathscr H^1(\partial K)=\int_0^\pi w_K(\theta)\,d\theta$。

**证明。** 固定 $\theta$，若 $t$ 严格在两个极值之间，截线遇到 $K$ 的内点。理由是 $\operatorname{int}K$ 为凸开集且在 $K$ 内稠密（从任一内点沿线逼近任意边界点），其投影正是极值间的开区间。此时 $K\cap L_{\theta,t}$ 是正长度闭区间，其中只有两个端点在 $\partial K$：截段上介于一个内点与任一端点之间的非端点仍是 $K$ 的内点，因为把内点处的小球和端点作相同凸组合会得到一个更小的球。故这批 $t$ 的交点数为 $2$，极值之外为 $0$。两个极值处即使遇到整条边也不改变积分，于是对固定 $\theta$ 的内积分为 $2w_K(\theta)$，代入式 (13.2) 即得。

**例题 13.4（从宽度复算矩形周长）。** 对边长 $a,b>0$ 的轴对齐矩形，$w_K(\theta)=a|\cos\theta|+b|\sin\theta|$，因为极大、极小可逐坐标选择角点。每个绝对值在 $[0,\pi]$ 上的积分都是 $2$，故周长为 $2a+2b$。这个宽度方法依赖凸性来保证内部截线只有两个边界交点；遇到非凸边界，不可把多出来的交点先丢掉。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 在平面取 $E=([-1,1]\times\{0\})\cup(\{0\}\times[-1,1])$。对每个固定 $\theta$ 算 $\int_{\mathbb R}N_E(\theta,t)\,dt$，并由 Crofton 公式复算总长度。为什么公共原点与某条线段留在整条截线中的情况都不改变积分？

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 对半轴 $a,b>0$ 的轴对齐椭圆，证明宽度是 $2\sqrt{a^2\cos^2\theta+b^2\sin^2\theta}$。由推论 13.3 写出周长积分，再与通常的椭圆参数速度积分核对两者相等。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 令 $\gamma(s)=(1-|s-1|,0)$，$0\le s\le2$。分别用图形交点数、以及满足 $\gamma(s)\in L_{\theta,t}$ 的参数点数，写出 Crofton 积分的结果。在哪个方向上单条截线可能有无穷多个参数点？

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 在定理 13.2 的条件下，设 $g:E\to[0,\infty]$ Borel。证明将 $N_E(\theta,t)$ 换成 $\sum_{x\in E\cap L_{\theta,t}}g(x)$ 后，式 (13.2) 左边变为 $\int_E g\,d\mathscr H^1$。无穷集合上的非负和按有限子集和的上确界理解。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 取两个同心圆的并 $E$，半径为 $R>r>0$。对每个固定角度算出截线交点数随 $t$ 的变化，并用公式求总长度。说明若只量投影集的宽度，会漏掉哪一项。

</div>
