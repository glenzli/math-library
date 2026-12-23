# 第十五章　不知道 Lipschitz 常数时，怎样让试探自己决定步长

上一章用全域 Lipschitz 常数规定步长；即便这个数能算出来，也可能被很远处或当前完全没有触及的变化主导。一步估计实际上只比较了两个已经算出的方向，可以直接检查它们的差值。一个困难随之出现：连续算子不一定有统一的 Lipschitz 常数，步长可能越来越小。此时通过的试探点本身未必能证明极限是解，反而是上一档被拒绝的试探提供了缺少的证据。

## 15.1 一条可以实际核对的测试

取非空闭凸集 $K\subset\mathbb R^d$，设 $F:\mathbb R^d\to\mathbb R^d$ 连续且在 $K$ 上单调。令 $\bar\tau>0$、$0<\beta<1$、$0<\eta<1$。在当前点 $x$，从大到小试候选步长 $\tau=\bar\tau\beta^j$（$j=0,1,\ldots$），每次重新算 $y_\tau=P_K(x-\tau F(x))$，接受第一个满足
$$
\tau\|F(x)-F(y_\tau)\|\le\eta\|x-y_\tau\|
\tag{15.1}
$$
的候选。若 $y_\tau=x$，这个点已可行且由投影刻画就是解，可停止；否则使用该试探点、步长和上一章的半空间（14.1）更新。这里每次**试探**可能用到一次 $K$ 投影，不把整轮回溯说成只投影一次；被替换的仍是接受之后的第二个投影。

**引理 15.1（连续性已保证一轮结束）。** 对每个 $x$，上述候选搜索会在有限次试探后找到满足（15.1）的步长。

**证明。** 若 $x\notin K$，当 $\tau\downarrow0$ 时 $y_\tau\to P_Kx\ne x$，左侧趋零而右侧趋于正数。若 $x$ 是解，则 $y_\tau=x$ 对每个 $\tau>0$ 成立，立即接受。剩下 $x\in K$ 但不是解。选 $v\in K$ 使 $\langle F(x),v-x\rangle<0$，且 $y_\tau\to x$。投影刻画给
$$
\left\langle \frac{x-y_\tau}{\tau},v-y_\tau\right\rangle
\le\langle F(x),v-y_\tau\rangle .
$$
右侧在足够小的 $\tau$ 时小于某个固定负数，所以 $\|x-y_\tau\|/\tau$ 有正下界（用 Cauchy–Schwarz 和 $\|v-y_\tau\|$ 有界）。而 $\|F(x)-F(y_\tau)\|\to0$，故（15.1）对充分小的 $\tau$ 成立。三种情形覆盖所有输入点。

## 15.2 一条被拒的试探，补上极限证明

**定理 15.2（只要求连续的有限维收敛）。** 若变分不等式有解，则或者算法找到一个解并停止，或者主迭代 $x_k$ 与接受的试探 $y_k$ 收敛到同一个解。对每个解 $u$，任意前 $N$ 轮还满足
$$
(1-\eta)\sum_{k=0}^{N-1}\bigl(\|x_k-y_k\|^2+\|x_{k+1}-y_k\|^2\bigr)
\le\|x_0-u\|^2.
\tag{15.2}
$$

**证明。** 用（15.1）估计（14.3）的交叉项：至多为 $2\eta\|x_k-y_k\|\|x_{k+1}-y_k\|$，再由平方和放缩。取 $v=u$，单调性给左侧非负，得到
$$
\|x_{k+1}-u\|^2+(1-\eta)\bigl(\|x_k-y_k\|^2+\|x_{k+1}-y_k\|^2\bigr)
\le\|x_k-u\|^2.
$$
求和即得（15.2），也得到有界性和 $\|x_k-y_k\|\to0$。在有限维抽取任意一条范数收敛子列 $x_{k_j}\to p$，于是 $y_{k_j}\to p\in K$。接受步长在 $(0,\bar\tau]$ 内，再抽子列使它有极限。

如果步长极限正，则用接受试探的投影不等式，对任意 $v\in K$ 有
$$
\langle F(x_{k_j}),v-y_{k_j}\rangle
\ge
\left\langle \frac{x_{k_j}-y_{k_j}}{\tau_{k_j}},v-y_{k_j}\right\rangle .
$$
右端趋零、左端趋于 $\langle F(p),v-p\rangle$，故 $p$ 是解。

若接受步长 $\tau_{k_j}\to0$，仍可使用上一档 $\sigma_j=\tau_{k_j}/\beta$；对充分大的 $j$，它确实在网格上且被拒过。令 $\widehat y_j=P_K(x_{k_j}-\sigma_jF(x_{k_j}))$，由连续性知 $\widehat y_j\to p$。被拒意味着
$$
\frac{\|x_{k_j}-\widehat y_j\|}{\sigma_j}
<\frac{\|F(x_{k_j})-F(\widehat y_j)\|}{\eta}\longrightarrow0.
\tag{15.3}
$$
把刚才的投影不等式换成这一档的 $\widehat y_j,\sigma_j$，仍得 $\langle F(p),v-p\rangle\ge0$。所以即使接受的步长趋零，极限也是解。最后，到这个解 $p$ 的距离非增，并有子列趋零，故整列都趋于 $p$；$y_k$ 的极限相同。

（15.3）的要点是除过步长之后的**位移比**仍趋零。只知道通过的那档位移趋零，不能在步长也趋零时作此除法；也因此不能任意选一档很小的通过步长来代替「第一档通过者」。

## 15.3 有局部 Lipschitz 界时，可以再多报什么

设 $F$ 在每个有界球上都有 Lipschitz 常数。算法不需要知道这个常数，但分析可用它。选一个解 $u$；由（15.2）知 $x_k$ 有界，故 $F(x_k)$ 也有界（在有限维由连续性即可）。所有候选满足 $\tau\le\bar\tau$，而投影不放大距离且 $P_Ku=u$，所以
$$
\|y_\tau-u\|\le\|x_k-u-\tau F(x_k)\|;
$$
全部试探点因而落在一个共同的有界球中。取覆盖主迭代与试探点的球内 Lipschitz 常数 $L_*>0$。当 $\tau\le\eta/L_*$ 时（15.1）一定通过。若接受 $\bar\tau$，无需回溯；否则上一档 $\tau_k/\beta$ 被拒，必大于 $\eta/L_*$。因此
$$
\tau_k\ge \min\{\bar\tau,\beta\eta/L_*\}>0.
\tag{15.4}
$$
如果 $F$ 在这个球上为常值，所有候选自然直接接受第一档。由此可知，有限维的局部 Lipschitz 条件已足够：取略大的闭球，用局部邻域构成有限覆盖并取一个 Lebesgue 数，再沿直线分割任意两点之间的线段，把共同局部界累加，便在球上得到一个常数。

把（14.3）用于任意固定 $v\in K$，用（15.1）删去右侧非正项，再由单调性将 $F(y_k)$ 换为 $F(v)$，得到 $2\tau_k\langle F(v),y_k-v\rangle\le\|x_k-v\|^2-\|x_{k+1}-v\|^2$。所以对任何非空有界 $E\subset K$，
$$
g_E\!\left(\frac{\sum_{k=0}^{N-1}\tau_k y_k}{\sum_{k=0}^{N-1}\tau_k}\right)
\le\frac{\sup_{v\in E}\|x_0-v\|^2}{2\sum_{k=0}^{N-1}\tau_k}.
\tag{15.5}
$$
有（15.4）时，量化出 $O(N^{-1})$ 的加权可行均值间隙。只有连续性时（15.5）仍是每段有限运行的证书，但不能用（15.4）把分母换成 $N$ 乘一个固定正数。这里给出的是间隙和位移，不把它们误称为最后一点到解的距离。

## 继续阅读

- [Weak and strong convergence Bregman extragradient schemes for solving pseudo-monotone and non-Lipschitz variational inequalities](https://doi.org/10.1186/s13660-020-02462-1) 研究更一般的 Bregman 几何与回溯。这里的证明只使用有限维欧氏投影与单调性。

## 习题

[本章习题解答](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 令 $K=\mathbb R$、$F(x)=x^3$、$x=1$，取 $\bar\tau=1$、$\beta=\eta=1/2$。列出第一档通过之前的试探，再算接受步长和实际输出 $x^+$。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 令 $K=\mathbb R$、$F(x)=\operatorname{sgn}(x)\sqrt{|x|}$（$F(0)=0$）。对 $x>0$，证明候选步长通过（15.1）当且仅当 $\tau\le(2\eta-\eta^2)\sqrt{x}$。这是否与定理 15.2 的收敛结论冲突？

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 令 $K=\mathbb R^2$、$F(x)=(x_1,10x_2)$，取 $x=(1,0)$、$\eta=7/10$、$\bar\tau=1/2$。求第一档是否通过及实际输出；与只用全域 Lipschitz 常数保证通过的阈值比较。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 假如允许随意选择一档已通过的步长。取 $K=\mathbb R$、$F(x)=x$、$\bar\tau=1/2$、$\beta=\eta=1/2$，每轮专选 $\tau_k=2^{-(k+2)}$。证明从 $x_0>0$ 出发，每轮通过但迭代趋于非解。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 令 $K=[-1,1]^2$、$F(x_1,x_2)=(-x_2,x_1)$、$x_0=(1,0)$，取 $\bar\tau=1$、$\beta=1/2$、$\eta=3/4$。算首轮的 $y_0,x_1$ 与 $g_K(y_0)$，并在未停止的轮次上写出（15.5）给出的全约束间隙上界。

</div>
