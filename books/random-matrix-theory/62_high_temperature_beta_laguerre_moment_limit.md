# 第六十二章　双对角 Gram 的高温极限：慢变的 Gamma 链

Hermite 模型的高温极限来自随机路径的平均。双对角 Laguerre 模型也可以这样处理，但停留权与相邻边权不再独立：它们来自同一个双对角因子。若误把这些权视作独立，求到第三阶谱矩就会漏掉贡献。下面始终从独立的原始 Gamma 变量展开，在保证 Gram 半正定结构的同时，建立该高温尺度的极限谱测度。

## 62.1　保留同一条边与顶点的共享变量

设整数 $m\ge p=p_m\ge1$，$p_m/m\to\gamma\in(0,1]$，并令 $m\beta_m\to2\alpha$，其中 $\alpha>0$。采用第五十三章的双对角模型 $S_m=B_m^\mathsf T B_m$，设 $x_j,y_j$ 是对角与上连接元。它们的平方独立且分别具有分布
$$
x_j^2\sim\operatorname{Gamma}\left(\frac{\beta_m(m-j+1)}2,\frac2{m\beta_m}\right),\qquad
y_j^2\sim\operatorname{Gamma}\left(\frac{\beta_m(p_m-j)}2,\frac2{m\beta_m}\right)
$$
（前者 $1\le j\le p$，后者 $1\le j<p$）。在位置参数 $u\in[0,\gamma]$ 下，为有限路径引入彼此独立的变量 $X_i,Y_i$，其分布为
$$
X_i\sim\operatorname{Gamma}(\alpha(1-u),1/\alpha),
\qquad
Y_i\sim\operatorname{Gamma}(\alpha(\gamma-u),1/\alpha).
\tag{62.1}
$$
这里的 $X,Y$ 已代表平方权，因此非负；形状为零的边界情况约定为恒零。位置 $i$ 的停留权与连接 $i,i+1$ 的步权分别定义为
$$
A_i=X_i+Y_{i-1},\qquad C_i=\sqrt{X_iY_i}.
$$
这正是 $B_m^\mathsf T B_m$ 的三对角局部结构。停留与跨边可以共享 $X_i$ 或 $Y_i$。

使用第六十章的长度 $k$ 回原点路径集合 $\mathcal W_k$，用 $d_i,e_i$ 记录各顶点停留、各边穿越次数。令
$$
\begin{aligned}
H_k(\alpha,\gamma,u)&=\sum_{w\in\mathcal W_k}
\mathbb E\left[\prod_i A_i^{d_i}\prod_i C_i^{e_i}\right],\\
h_k(\alpha,\gamma)&=\frac1\gamma\int_0^\gamma H_k(\alpha,\gamma,u)\,du.
\end{aligned}
\tag{62.2}
$$
每条边的穿越次数为偶数，所以展开停留权后，式中只需使用 $X,Y$ 的非负整数次矩。空路径的值为一。

**命题 62.1（期望路径矩）。** 对每个固定整数 $k\ge0$，
$$
\frac1{p_m}\mathbb E\operatorname{Tr}S_m^k\longrightarrow h_k(\alpha,\gamma).
\tag{62.3}
$$

**证明。** 令 $\alpha_m=m\beta_m/2$ 与 $\gamma_m=p_m/m$。对离端点超过 $k+1$ 个位置的起点 $j$，所有相关原始变量的下标只有距 $j$ 至多 $k+1$ 的变化，且不会访问例外的第一行对角。令 $t=j/p_m$；这一区域的 Gamma 形状与 $\alpha(1-\gamma t)$、$\alpha(\gamma-\gamma t)$ 的差一致趋零，尺度趋于 $1/\alpha$。对每条闭路，先把每个停留权的幂作有限二项展开，再把使用同一原始变量的幂合并。Gamma 的 $r$ 阶矩为尺度的 $r$ 次方乘形状的上升阶乘，所以在形状零处（约定恒零）也连续。由独立性，每条路的期望是一组这样的矩的乘积，因而与 (62.2) 在 $u=\gamma t$ 处的对应项一致接近。

所有固定阶的原始变量矩统一有界，因为 $\alpha_m$ 最终在正紧区间内，形状有统一上界。有限路径的期望权也统一有界；端点特殊的 $O(k)$ 个起点的贡献除以 $p_m$ 后趋零。其余起点的 Riemann 和趋到 $\int_0^1H_k(\alpha,\gamma,\gamma t)\,dt$，换元即 (62.3)。证毕。

## 62.2　谱的存在性与无穷矩的唯一性

**定理 62.2（高温 Laguerre 极限）。** 在上述条件下，存在唯一的 $[0,\infty)$ 上的概率测度 $\nu_{\alpha,\gamma}$，其全部矩为 $h_k(\alpha,\gamma)$。经验谱几乎必然弱收敛到该测度，各阶矩也几乎必然收敛。不同 $m$ 的模型不必相互独立。

**证明。** 对固定 $k\ge1$，中心化的局部迹项 $(S_m^k)_{jj}-\mathbb E(S_m^k)_{jj}$ 只使用距 $j$ 至多 $k+1$ 个位置的原始 $x_i^2,y_i^2$。它们具有统一第四矩：按有限路径展开、合并所有相邻相关权并用原始变量的高阶矩即可。依照引理 60.2 的四下标连通分量计数，四因子中存在独立孤立项时贡献为零；留下的 $O(p_m^2)$ 项由 Hölder 统一有界。因此
$$
\mathbb E\left|p_m^{-1}\operatorname{Tr}S_m^k-p_m^{-1}\mathbb E\operatorname{Tr}S_m^k\right|^4=O(p_m^{-2}).
$$
因 $p_m/m\to\gamma>0$，此上界对 $m$ 可求和。利用 Markov 不等式与 Borel–Cantelli，并对可数个阶次和阈值取交，得所有经验矩同时几乎必然收敛。矩阵为半正定，第一矩一致有界给谱测度的紧性；更高阶矩控制任意固定阶的尾部积分，故每个弱极限均具有所列全部矩。

为证明唯一性，先求矩的增长上界。对 $0\le u\le\gamma$，原始 $X_i,Y_i$ 的形状分别不超过 $\alpha$、$\alpha\gamma$；它们的 $k$ 次矩取 $k$ 次根均不超过 $C_\alpha k$，由 Gamma 上升阶乘的每个因子不超过 $\alpha+k$ 得出。利用 $C_i\le(X_i+Y_i)/2$ 和停留权的和式，$A_i,C_i$ 的 $L^k$ 范数也不超过 $C_\alpha' k$。对每条长为 $k$ 的路径权用 Hölder，整个乘积的期望至多 $(C_\alpha' k)^k$，路径数至多 $3^k$。从而 $h_k(\alpha,\gamma)\le(C_\alpha'' k)^k$。

任何具有这些矩的非负支撑测度 $\mu$，满足 $\int e^{c x}\,d\mu(x)<\infty$ 对某个 $c>0$ 成立，因为 $k!\ge(k/e)^k$ 且可通过非负项单调收敛展开指数。其 Laplace 变换 $\int e^{-zx}\,d\mu(x)$ 在半平面 $\operatorname{Re}z>-c$ 解析（在较小紧子域用指数矩控制各阶导数）；在 $|z|<c$ 内由矩唯一确定 Taylor 级数。两个具有相同矩的测度的变换在这个开圆盘一致，由解析恒等定理在整个半平面一致，特别是在虚轴的特征函数一致，故测度相同。结合紧性与子序列极限的存在性，证明命题。证毕。

与高温 Hermite 不同，这里的路径权不是中心的：不存在奇数矩自然为零的现象。下一章从这些路径直接读出三个低阶矩，并分析当 $\alpha$ 趋向两个端点时，谱律的变化。

## 习题

[查看本章题解](SOLUTIONS.md#第六十二章)

<div data-mb-exercise="ch62-ex01">

固定位置 $u\in[0,\gamma]$。用 (62.1) 求 $A_i$ 的均值、方差及 $C_i^2$ 的均值。为何不能把 $C_i^2$ 与 $A_i$ 一并视为独立的平方和？

</div>

<div data-mb-exercise="ch62-ex02">

取 $u=\gamma$，分别讨论 $0<\gamma<1$ 和 $\gamma=1$。求这两种情况下的局部路径矩 $H_k(\alpha,\gamma,\gamma)$，解释该位置的退化是否等于整个极限谱退化。

</div>

<div data-mb-exercise="ch62-ex03">

在任意有限 $m,p$ 的双对角模型中令 $\alpha_m=m\beta_m/2$，利用原始 Gamma 变量有相同尺度，精确计算 $\operatorname{Tr}S_m$ 的分布，以及其归一化为 $p^{-1}\operatorname{Tr}S_m$ 后的均值与方差。

</div>

<div data-mb-exercise="ch62-ex04">

设 $u<\gamma$。独立求出 $\operatorname{Cov}(A_i,C_i^2)$。当 $u$ 取右端点 $\gamma$ 时，可否使用同一个表达式？请由共享原始变量解释。

</div>

<div data-mb-exercise="ch62-ex05">

若概率测度 $\mu$ 支撑在 $[0,\infty)$，且 $\int x^k\,d\mu(x)\le(Ck)^k$ 对每个整数 $k\ge1$ 成立，证明其尾概率有一个指数上界；并指出定理 60.3 中的平方指数矩为什么不能直接由这个矩界推出。

</div>
