# 第七十九章　Stieltjes 反演：复平面上的读数，怎样还原实轴上的质量

Stieltjes 变换将实轴上的有限正测度表示为非实复平面上的全纯函数。其上半平面虚部由 Poisson 核积分给出，而逐点边界极限一般不能恢复测度的原子部分及其他奇异部分。通过先对指定区间积分，再取虚部参数趋零的极限，可以恢复区间质量，并单独确定任一点的原子质量。本章证明这些反演公式及连续试函数下的测度恢复。

## 79.1 虚部是一份归一化的 Poisson 平均

令 $\mu$ 为实轴上的有限正 Borel 测度。对 $z\notin\mathbb R$ 定义
$$
                           m_\mu(z)=\int_{\mathbb R}\frac{d\mu(t)}{t-z}.
 \tag{79.1}
$$
分母次序与 [上一章](78_cauchy_boundary_values_and_plemelj_jumps.md) 相同，但这里不乘 $1/(2\pi i)$。非实复平面的任意紧子集与实轴具有正距离，因此核及其关于 $z$ 的导数在该紧集上一致有界；由于 $\mu$ 有限，可在积分号内求复导数，所得 Stieltjes 变换在上下半平面分别全纯。当 $y>0$，
$$
 \frac1\pi\operatorname{Im}m_\mu(x+i y)
  =\int_{\mathbb R}P_y(x-t)\,d\mu(t),\qquad
 P_y(s)=\frac1\pi\frac{y}{s^2+y^2}.
 \tag{79.2}
$$
右端非负，并且对 $x$ 在整个实轴上积分，由 Tonelli 定理及 $\int_{\mathbb R}P_y=1$ 得到 $\mu(\mathbb R)$。因此高度参数 $y$ 下的 Poisson 平滑保持测度总质量；按照本章的符号约定，有限正测度的 Stieltjes 变换在上半平面具有非负虚部。

## 79.2 区间反演：端点各收到一半

**定理 79.1（Stieltjes 反演）。** 对固定的实数 $a<b$，
$$
 \lim_{y\downarrow0}\frac1\pi\int_a^b\operatorname{Im}m_\mu(x+i y)\,dx
 =\mu((a,b))+\tfrac12\mu(\{a\})+\tfrac12\mu(\{b\}).
 \tag{79.3}
$$

**证明。** 固定 $t$，先对核函数关于区间变量积分，得到
$$
 K_y(t)=\int_a^b P_y(x-t)\,dx
 =\frac1\pi\left[
       \arctan\frac{b-t}{y}-\arctan\frac{a-t}{y}
             \right].
$$
由 Poisson 核的积分归一化，有 $0\le K_y\le1$。当 $y\to0$ 时，由反正切函数的极限知，$t$ 分别属于开区间、闭区间之外及两个端点时，对应极限为 $1,0,1/2$。根据式（79.2）交换积分顺序，再对 $t$ 应用支配收敛定理，即得式（79.3）。

该反演公式不要求测度绝对连续，因而亦适用于奇异质量。端点的半权来自对称 Poisson 核在相应半区间中的极限积分值。

## 79.3 一个点的原子，与邻近的连续密度如何区分

**命题 79.2（点原子读数）。** 固定 $x$，则
$$
 \lim_{y\downarrow0}y\operatorname{Im}m_\mu(x+iy)=\mu(\{x\}).
 \tag{79.4}
$$
实际上整个复数满足 $y m_\mu(x+iy)\to i\,\mu(\{x\})$。

**证明。** 对虚部而言，所积分的核为 $y^2/((t-x)^2+y^2)$，由常数 $1$ 支配，逐点趋于 $\mathbf1_{\{x\}}$。复数核 $y/(t-x-iy)$ 的模也不超过 $1$，在 $t=x$ 时取值 $i$，在其余各点趋于零。由有限测度下的支配收敛定理，即得两式。

例如当 $\mu=\delta_0$ 时，有 $m_\mu(z)=-1/z$，其虚部为 $y/(x^2+y^2)$，对任意固定 $x\ne0$ 均趋于零。故几乎处处的逐点虚部极限不足以判断原子质量，而式（79.3）与式（79.4）均可恢复该质量。

若 $\mu$ 在 $x$ 的某个邻域内绝对连续，且其密度 $g$ 有一个在 $x$ 连续的代表，则式（79.2）的竖直边界极限为 $g(x)$。固定一个充分小的 $\delta>0$，将积分分成 $|t-x|<\delta$ 与 $|t-x|\ge\delta$ 两部分。在第一部分用 $g(t)-g(x)$ 在该邻域中绝对值的上界控制误差，并利用 Poisson 核的总积分为一；在第二部分，$P_y(x-t)\le y/(\pi\delta^2)$，故其对有限测度的积分趋于零，同时 $g(x)$ 倍的核尾积分亦趋于零。先令 $y\downarrow0$，再令 $\delta\downarrow0$，即得所述极限。该密度读数不乘高度参数 $y$，而原子读数（79.4）不同。

## 79.4 以连续试函数复核恢复过程

对有界一致连续 $\varphi$，
$$
 \int_{\mathbb R}\varphi(x)\frac{\operatorname{Im}m_\mu(x+iy)}\pi\,dx
        \longrightarrow\int_{\mathbb R}\varphi(t)\,d\mu(t).
 \tag{79.5}
$$
交换积分后，括号里的内层是 $P_y$ 对 $\varphi$ 的平均。固定 $\delta>0$，在 $|x-t|<\delta$ 用一致连续性控制 $\varphi(x)-\varphi(t)$，其余区间只需用
$$
        \int_{|s|\ge\delta}P_y(s)\,ds\le\frac{2y}{\pi\delta}.
$$
依次令 $y\to0$ 与 $\delta\to0$，内层 Poisson 平均一致趋于 $\varphi(t)$。由于测度有限，积分极限即为式（79.5）的右端。该式提供了区间反演之外的另一种测度恢复方式；积分意义下的边界数据能够区分有限测度，而仅凭几乎处处的逐点极限一般不能做到这一点。

## 习题

<div data-mb-exercise="ch79-ex01">

**79.1** 取 $\mu=c\delta_{t_0}$，$c>0$。直接求 $m_\mu(z)$ 和式（79.4）的极限，再分别说明 $t_0$ 位于 $(a,b)$、在 $a$、或在 $[a,b]$ 之外时式（79.3）给什么。

</div>

<div data-mb-exercise="ch79-ex02">

**79.2** 对 $g(t)=\tfrac12\mathbf1_{[-1,1]}(t)$ 所给的概率测度，直接算 $\operatorname{Im}m_\mu(iy)$，并用式（79.3）计算在 $x\in[0,2]$ 对归一化虚部积分的极限。

</div>

<div data-mb-exercise="ch79-ex03">

**79.3** 令 $\mu=2\delta_0+\mathbf1_{[-1,1]}(t)dt$。求 $\operatorname{Im}m_\mu(iy)$，以及将它乘 $y$ 后的极限。再求式（79.3）在 $a=0,b=1$ 的值，指出其中原子贡献多少。

</div>

<div data-mb-exercise="ch79-ex04">

**79.4** 对有界且 Lipschitz 的 $\varphi$，用式（79.5）的分段估计给出具体的 $O(\sqrt y)$ 收敛上界。只需要测试函数的统一界、Lipschitz 常数和测度总质量。

</div>

<div data-mb-exercise="ch79-ex05">

**79.5** 设两份有限正测度 $\mu,\nu$ 在某列高度 $y_j\downarrow0$ 上，对每个实 $x$ 有 $\operatorname{Im}m_\mu(x+i y_j)=\operatorname{Im}m_\nu(x+i y_j)$。证明 $\mu=\nu$。若只知道两份上半平面虚部趋向实轴的逐点极限几乎处处相同，这个结论是否还成立？

</div>

[本章习题解答](SOLUTIONS.md#第七十九章)
