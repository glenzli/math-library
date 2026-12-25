# 第一百零六章 信赖域验收比、半径更新与全序列一阶收敛

上一章给出球内二次模型的精确解及 Cauchy 下降量。现在把它嵌入真实非线性最优化：每个试探步先预测减少量，再计算真实减少量，以两者比例决定是否接受，并据此扩大或缩小下一次搜索半径。本章证明只要试探步有统一的 Cauchy 型下降，即可在非凸目标上得到全迭代序列的梯度趋零，并给出到达一阶容差的次数估计。

## 106.1 模型、假设及迭代规则

设 $f:\mathbb R^d\to\mathbb R$ 连续可微，全空间梯度具 Lipschitz 常数 $L>0$，且 $f$ 有有限下界 $f_{\inf}=\inf f>-\infty$。给定 $\Delta_{\max}>0$，初始半径 $0<\Delta_0\le\Delta_{\max}$。每步写
$$
g_k=\nabla f(x_k),\quad m_k(p)=g_k^Tp+\tfrac12p^TB_kp,\quad
\|B_k\|\le M
$$
其中 $M>0$ 为对全部实对称模型矩阵的固定上界。$B_k$ 不必等于真实 Hessian。若 $g_k=0$，算法可停止（这里只认证一阶驻点）。否则取可行步 $\|p_k\|\le\Delta_k$，且满足给定 $\kappa\in(0,1/2]$ 的下降证书
$$
D_k=-m_k(p_k)\ge\kappa\|g_k\|\min(\Delta_k,\|g_k\|/M)>0 .
$$
上一章的 Cauchy 步、正定 Dogleg 步及精确全局最优步均满足这个条件。

定义实际与预测减少量的比例
$$
\rho_k=\frac{f(x_k)-f(x_k+p_k)}{D_k}.
$$
选择参数 $0<\eta_1<\eta_2<1$、$0<\gamma_-<1<\gamma_+$，采用以下明确更新规则：

- 若 $\rho_k<\eta_1$，拒绝，$x_{k+1}=x_k$、$\Delta_{k+1}=\gamma_-\Delta_k$；
- 若 $\eta_1\le\rho_k<\eta_2$，接受，$x_{k+1}=x_k+p_k$、$\Delta_{k+1}=\Delta_k$；
- 若 $\rho_k\ge\eta_2$，接受且 $\Delta_{k+1}=\min(\gamma_+\Delta_k,\Delta_{\max})$。

这是便于分析的信赖域规则之一；有的实际实现仅在高质量步靠近球面时扩大，其计数必须按具体更新式另证。本章严格采用上面的规则。所有被接受步令 $f$ 下降至少 $\eta_1D_k$，试探失败则不改变 $x_k$。

## 106.2 真实函数与模型偏差

由梯度 Lipschitz 及沿线积分，
$$
|f(x_k+p)-f(x_k)-g_k^Tp|\le\tfrac L2\|p\|^2.
$$
二次模型附加项绝对值至多 $M\|p\|^2/2$，故
$$
|\rho_k-1|\le\frac{(L+M)\Delta_k^2}{2D_k}.
$$
如果 $\Delta_k\le\|g_k\|/M$，下降证书成为 $D_k\ge\kappa\|g_k\|\Delta_k$，从而
$$
|\rho_k-1|\le\frac{L+M}{2\kappa}\frac{\Delta_k}{\|g_k\|}.
$$
特别令
$$
a=\min\left(\frac1M,\frac{2\kappa(1-\eta_2)}{L+M}\right)>0,
$$
则只要 $\Delta_k\le a\|g_k\|$，试探必有 $\rho_k\ge\eta_2$，一定接受且半径不会缩小。若某固定迭代点 $x_k$ 的梯度非零，即使连续拒绝，几何缩小的半径终会达到上述条件；故不能在同一非驻点无限拒绝。

## 106.3 有限一阶容差的函数评价上界

给定 $0<\varepsilon$，考虑首次满足 $\|g_k\|\le\varepsilon$ 之前的所有迭代。设
$$
\delta_\varepsilon=\min(\Delta_0,\gamma_-a\varepsilon)>0 .
$$
对这些尚未达标的迭代，半径始终不小于 $\delta_\varepsilon$：初始成立；若接受，半径不缩；若拒绝，由上一节必有 $\Delta_k>a\|g_k\|>a\varepsilon$，所以 $\Delta_{k+1}=\gamma_-\Delta_k>\gamma_-a\varepsilon$。

又 $\delta_\varepsilon\le\gamma_-a\varepsilon\le\varepsilon/M$，故对每个达标前的接受步，目标减少至少 $\eta_1\kappa\varepsilon\delta_\varepsilon$。写 $F=f(x_0)-f_{\inf}$，若前 $K$ 个试探均发生于尚未达标的点，则其中接受步数 $A_K$ 满足
$$
A_K\le F/(\eta_1\kappa\varepsilon\delta_\varepsilon).
$$
记拒绝次数为 $R_K$。接受时半径至多乘 $\gamma_+$，拒绝时恰乘 $\gamma_-$，所以
$$
\delta_\varepsilon\le\Delta_K\le\Delta_0\gamma_+^{A_K}\gamma_-^{R_K},
$$
取对数整理，
$$
R_K\le\frac{\log(\Delta_0/\delta_\varepsilon)+A_K\log\gamma_+}{-\log\gamma_-}.
$$
上述右端均有限，因此算法不能永远在 $\|\nabla f\|>\varepsilon$ 的点执行。对足够小的 $\varepsilon$，固定 $\Delta_0$ 时 $\delta_\varepsilon=\gamma_-a\varepsilon$，得首次达到容差前的试探总数为 $O(\varepsilon^{-2}+\log(1/\varepsilon))=O(\varepsilon^{-2})$。每次试探评价一次试探点函数值（当前函数值可缓存），拒绝时当前梯度也可缓存。该界没有把求解二次模型的内层代价计入，因此它是外层试探次数/函数评价次数界，而非总体算术成本。

## 106.4 全序列梯度趋零

若算法有限停止，梯度为零；以下考虑无限迭代。上一节已保证 $\liminf_{k\to\infty}\|g_k\|=0$：若从某步起始终 $\|g_k\|>\varepsilon$，从该步及其半径重新应用次数证明便矛盾。

要把下极限提升为整个极限，还要控制梯度在两个较大和较小范数之间反复移动的费用。对任意 $b>0$，若某接受步满足 $\|g_k\|\ge b$，因 $\Delta_k\le\Delta_{\max}$，有
$$
\begin{aligned}
f(x_k)-f(x_{k+1})
&\ge\eta_1\kappa b\min(\Delta_k,b/M)\\
&\ge\eta_1\kappa b\min(1,b/(M\Delta_{\max}))\|x_{k+1}-x_k\| .
\end{aligned}
$$
第二行因为 $\min(\Delta_k,b/M)\ge\min(1,b/(M\Delta_{\max}))\Delta_k$，且接受步长度至多 $\Delta_k$。若拒绝，则位移和目标减少均为零，同一不等式仍成立。由目标下降总量有限，求和得
$$
\sum_{k:\|g_k\|\ge b}\|x_{k+1}-x_k\|<\infty.
$$

反设 $\limsup\|g_k\|>0$，可取 $\varepsilon>0$ 使无穷多指标有 $\|g_k\|\ge2\varepsilon$。由下极限零，能选择无穷多个两两不交指标区间 $[s_j,t_j)$，其中 $\|g_{s_j}\|\ge2\varepsilon$，$t_j>s_j$ 为首次 $\|g_{t_j}\|<\varepsilon$ 的指标。因此从 $s_j$ 至 $t_j-1$ 的梯度都 $\ge\varepsilon$，且 Lipschitz 梯度给
$$
\varepsilon<\|g_{s_j}\|-\|g_{t_j}\|
\le L\|x_{s_j}-x_{t_j}\|
\le L\sum_{k=s_j}^{t_j-1}\|x_{k+1}-x_k\|.
$$
这些无穷多个不交区间使上一节有限位移和发散，矛盾。故
$$
\boxed{\lim_{k\to\infty}\|\nabla f(x_k)\|=0.}
$$
这个结论不保证 $x_k$ 本身收敛或只有一个聚点；若存在聚点，连续性给每个聚点为一阶驻点。若要排除鞍点或证明二阶驻点，需要另行要求模型捕获真实负曲率、试探步具有相应下降量，不能从一阶 Cauchy 保证自动得到。

## 106.5 例：严格二次模型

对 $f(x)=b^Tx+x^TAx/2$、$A\succ0$，选 $B_k=A$，则真实减少与预测减少完全相等，故 $\rho_k=1$。每一步都接受并扩大半径，直到达到半径上限。若当前无约束 Newton 步长度不超过半径，并使用精确解或正定 Dogleg 步，则直接到全局最小点。即使半径上限较小，下降证书及前面的通用证明仍确保梯度趋零。这个例子展示验收比考察的是局部模型与真实目标的一致程度，而不是单纯根据步长大小判定接受。

## 习题

<div data-mb-exercise="ch106-ex01">

由梯度 Lipschitz 和统一模型范数上界推导验收比偏差；给出保证高质量接受的半径阈值。

</div>
<div data-mb-exercise="ch106-ex02">

当梯度尚大于给定容差时，证明半径有统一正下界，并证明在固定非驻点处不会无限拒绝。

</div>
<div data-mb-exercise="ch106-ex03">

证明接受步数和拒绝步数的显式累计上界，并推导首次达到一阶容差的试探次数阶。

</div>
<div data-mb-exercise="ch106-ex04">

从 $\liminf\|g_k\|=0$ 出发，借助大梯度处的位移预算证明全列梯度趋零。

</div>
<div data-mb-exercise="ch106-ex05">

对一维目标 $f(x)=x^2/2$，选模型 $B_k=1$、精确试探步，计算给定半径下的更新和验收比。若 $\Delta_0=1/4$，$\gamma_+=2$，$\Delta_{\max}=1$，$x_0=1$，求到达最小点的迭代过程。

</div>

[本章习题解答](SOLUTIONS.md#第一百零六章)
