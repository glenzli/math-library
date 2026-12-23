# 第十五章　一张灰度图的变差，可以分给所有黑白轮廓

一张灰度图可以用无数个阈值切成黑白图：从阈值零开始逐渐升高，留下的是一层层超水平集。若一个像素从零跳到三，三个单位的阈值都经过这条跳跃；只从一跳到二，则只穿过一个单位的阈值。上一章用测试场量出跳跃的总变差。本章证明，无论原函数是否光滑，这个总量正等于所有阈值对应周长的积分，并用这个等式把有限周长集近似为光滑区域。

## 15.1　先把每个亮度写成层的叠加

本章取 $u\ge0$、$u\in L^1(\mathbb R^d)$，记 $E_t=\{x:u(x)>t\}$，$t>0$。逐点有 $u(x)=\int_0^\infty\mathbf1_{E_t}(x)\,dt$，这是层饼恒等式。固定测试场 $\phi$，Fubini 公式给
$$
\int u\,\operatorname{div}\phi
=\int_0^\infty\int_{E_t}\operatorname{div}\phi\,dx\,dt
\le\int_0^\infty P(E_t)\,dt.
$$
右边不依赖测试场，所以已得到变差不大于周长积分。反向不是分别选择每一层的最佳测试场就能完成，因为最佳测试场可以随阈值改变。

为说明周长在 $t$ 上可测，可在定义中把测试场缩成可数个。按紧立方体穷尽 $\mathbb R^d$，对每个立方体上满足支撑和模长条件的 $C^1$ 场取 $C^1$ 范数的可数稠密子集。可分性可由把场及其一阶偏导嵌入有限个 $C(K)$ 空间的乘积得到；这些空间在紧度量 $K$ 上可分。固定支撑时积分随 $C^1$ 范数连续，所以不改上确界。每个测试场的积分对 $t$ 可测，取可数上确界仍可测。

## 15.2　从光滑余面积传到总变差

**定理 15.1。** 对上述 $u$，
$$
\operatorname{Var}_{\mathbb R^d}(u)=\int_0^\infty P(E_t)\,dt.
$$
特别地，若 $u$ 变差有限，几乎所有正阈值都得到有限周长集。

**证明。** 上一节已证一个方向；若变差为无穷，两边必同为无穷。现在设变差有限，取 $u_\epsilon=\rho_\epsilon*u\ge0$。每个固定 $\epsilon$ 下，$u_\epsilon$ 光滑且趋于零当 $|x|\to\infty$：它在 $x$ 的值至多是 $\|\rho_\epsilon\|_\infty$ 乘以 $u$ 在 $B(x,\epsilon)$ 上的积分，而这个积分受 $L^1$ 尾部控制。因此正的超水平集有界。由 Sard 定理，几乎所有 $t>0$ 是正则值；对这些 $t$，$\{u_\epsilon>t\}$ 的紧边界正是光滑水平集 $\{u_\epsilon=t\}$（允许空集）。命题 14.2 与第 9 章标量余面积公式给
$$
\int_0^\infty P(\{u_\epsilon>t\})\,dt=\int|\nabla u_\epsilon|.
$$

任意两个非负数 $a,b$，从 $0$ 到 $\infty$ 积分 $|\mathbf1_{a>t}-\mathbf1_{b>t}|$ 恰为 $|a-b|$。先对 $x$ 积分，得
$$
\int_0^\infty\|\mathbf1_{\{u_\epsilon>t\}}-\mathbf1_{E_t}\|_1\,dt
=\|u_\epsilon-u\|_1.
$$
取一列 $\epsilon_j\downarrow0$ 使右端的和有限；则对几乎所有 $t$，层指示函数在 $L^1$ 收敛。周长的下半连续性和 Fatou 引理给
$$
\int_0^\infty P(E_t)\,dt
\le \liminf_j\int_0^\infty P(\{u_{\epsilon_j}>t\})\,dt
=\operatorname{Var}_{\mathbb R^d}(u),
$$
最后用定理 14.3。合并两方向即得结论。$\square$

## 15.3　选择一个阈值，同时保面积与周长

**命题 15.2。** 若 $0\le u\le1$、$u\in BV(\mathbb R^d)$，且 $E$ 有限测度，设 $e=\|u-\mathbf1_E\|_1$。对 $0<\delta<1/2$，任意 $t\in[\delta,1-\delta]$ 都满足 $|\{u>t\}\triangle E|\le e/\delta$；并且可选 $t$ 使
$$
P(\{u>t\})\le\frac{\operatorname{Var}_{\mathbb R^d}(u)}{1-2\delta}.
$$

**证明。** 在漏取的 $E$ 中有 $u\le t$，所以 $1-u\ge\delta$；在误取的补集有 $u>t$，所以 $u\ge\delta$。因此误取或漏取的每一点至少贡献 $\delta$ 的误差，得第一式。另由定理 15.1，$t$ 在此区间上平均周长不超过右端，所以至少有一个阈值达到不超过该上界；也可在去除任意零测坏阈值后选取。$\square$

**推论 15.3。** 若 $|E|<\infty$ 且 $P(E)<\infty$，存在有界光滑开集 $E_j$，满足 $|E_j\triangle E|\to0$ 且 $P(E_j)\to P(E)$。

**证明。** 取 $u_j=\rho_{\epsilon_j}*\mathbf1_E$，它介于零与一，且 $e_j=\|u_j-\mathbf1_E\|_1\to0$。例如取 $\delta_j=\sqrt{e_j}+1/j$，忽略有限个使 $\delta_j\ge1/2$ 的项。用命题 15.2 选阈值，并按 Sard 定理避开临界值，得到有界光滑开集 $E_j$。对称差至多 $e_j/\delta_j\to0$，而 $P(E_j)\le P(E)/(1-2\delta_j)$；周长的下半连续性给反向下界，故周长也收敛。$\square$

## 15.4　习题

<div data-mb-exercise="ch15-ex01">

**1.** 对平面圆锥形函数 $u(x)=(1-|x|)_+$，用周长积分求总变差，并与其非零梯度的区域作比较。

</div>

<div data-mb-exercise="ch15-ex02">

**2.** 同心圆盘 $B_r\subset B_R$，$0<r<R$，令 $u=2\mathbf1_{B_r}+\mathbf1_{B_R}$。列出所有正阈值区间对应的集合，计算总变差。

</div>

<div data-mb-exercise="ch15-ex03">

**3.** 在四个单位方格组成的 $2\times2$ 正方形上，依行给 $u$ 赋值 $\begin{pmatrix}3&1\\2&0\end{pmatrix}$，正方形外置零。分别用超水平集和「每条格边乘两边差值」计算变差，并证明两种算法何以一致。

</div>

<div data-mb-exercise="ch15-ex04">

**4.** 若 $0\le u\le1$ 且距一个集合指示函数的 $L^1$ 误差不超过 $0.02$，保证某个 $t\in[1/4,3/4]$ 同时给出怎样的对称差与周长界？能否仅凭误差很小断言阈值周长也很小？

</div>

<div data-mb-exercise="ch15-ex05">

**5.** 在实直线上取 $E=(0,1)\cup(2,4)$，用非负磨光核，$0<\epsilon<1/2$。证明对任意 $0<t<1$，每个原跳跃的邻域内恰贡献一个新的阈值跳跃（允许磨光函数在阈值处有平台）；求新集合周长并估计对称差。

</div>

[查看本章题解](SOLUTIONS.md#第十五章)
