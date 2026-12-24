# 第八十九章 前向–反射–后向法与单次新映射评价的分裂迭代

第88章的前向–后向–前向法每轮需要两次单调映射评价。若评价本身昂贵，能否将前一轮结果作为本轮斜率修正，只重新计算一次映射？本章介绍前向–反射–后向法（forward-reflected-backward，简称 FRB）。它并不要求单调映射具有光滑凸势函数，而通过包含相邻两次迭代信息的势函数获得收敛。

## 89.1 算法与真实包含残差

继续考虑 $f:\mathbb R^d\to(-\infty,\infty]$ 为恰当下半连续凸函数，$B:\mathbb R^d\to\mathbb R^d$ 单调且 $L$-Lipschitz，$L>0$。假设解集

$$
\mathcal Z=\{x:0\in\partial f(x)+B(x)\}
$$

非空。取固定步长 $0<\gamma<1/(2L)$，从任意 $x_{-1},x_0$ 开始，迭代

$$
x_{k+1}=\operatorname{prox}_{\gamma f}
(x_k-\gamma B(x_k)-\gamma(B(x_k)-B(x_{k-1}))),\qquad k\ge0.
$$

记 $d_k=x_k-x_{k-1},\ u_k=B(x_k)-B(x_{k-1})$。近端子问题有唯一解，并给出显式次梯度

$$
a_{k+1}=-d_{k+1}/\gamma-B(x_k)-u_k\in\partial f(x_{k+1}).
$$

在计算下一轮所需的 $B(x_{k+1})$ 后，真实包含残差为

$$
r_{k+1}=a_{k+1}+B(x_{k+1})
=-d_{k+1}/\gamma+u_{k+1}-u_k,\qquad
\|r_{k+1}\|\le(\gamma^{-1}+L)\|d_{k+1}\|+L\|d_k\|.
$$

因此不只是迭代距离变小，算法还可以形成真正位于 $\partial f(x_{k+1})+B(x_{k+1})$ 的残差向量。每轮一次近端运算，初始化后只需一次新的 $B$ 评价，其余可缓存。虽然称为反射，这里的校正 $2B(x_k)-B(x_{k-1})$ 一般不等于 $B(2x_k-x_{k-1})$，两者只在特殊情况下重合（如仿射映射）。

## 89.2 含相邻差分的下降势函数

令 $\theta=\gamma L\in(0,1/2)$，对任意 $z\in\mathbb R^d$ 定义

$$
E_k(z)=\|x_k-z\|^2-2\gamma\langle u_k,x_k-z\rangle+\theta\|d_k\|^2.
$$

利用 $\|u_k\|\le L\|d_k\|$ 和 $2ab\le a^2+b^2$，得到

$$
(1-\theta)\|x_k-z\|^2\le E_k(z)
\le(1+\theta)\|x_k-z\|^2+2\theta\|d_k\|^2 .
$$

这使带符号交叉项的势函数仍能控制距离。

**定理（FRB 势函数下降）。** 对任意解 $x_*\in\mathcal Z$，

$$
E_{k+1}(x_*)+(1-2\theta)\|d_{k+1}\|^2\le E_k(x_*).
$$

**证明。** $\partial f$ 与 $B$ 单调，故它们之和也单调。由于零向量在解处属于该和，$\langle r_{k+1},x_{k+1}-x_*\rangle\ge0$。代入残差，

$$
2\langle d_{k+1},x_{k+1}-x_*\rangle
\le2\gamma\langle u_{k+1}-u_k,x_{k+1}-x_*\rangle .
$$

左侧为 $\|x_{k+1}-x_*\|^2-\|x_k-x_*\|^2+\|d_{k+1}\|^2$。将含 $u_{k+1}$ 项移左侧，再将含 $u_k$ 的内积分成关于 $x_k-x_*$ 与 $d_{k+1}$ 两部分，得

$$
\begin{aligned}
&\|x_{k+1}-x_*\|^2-2\gamma\langle u_{k+1},x_{k+1}-x_*\rangle
+\|d_{k+1}\|^2\\
&\quad\le\|x_k-x_*\|^2-2\gamma\langle u_k,x_k-x_*\rangle
-2\gamma\langle u_k,d_{k+1}\rangle.
\end{aligned}
$$

最后一项上界为 $\theta(\|d_k\|^2+\|d_{k+1}\|^2)$。加减势函数中的差分平方项并整理，得到所需不等式。

这里的步长限制保证系数 $1-2\theta$ 正。与普通前向–后向法不同，距离平方本身不是我们证明的下降量；保留一次映射差分产生了必要的交叉项。

## 89.3 全序列收敛及有限步残差证书

由势函数下界及下降性，$x_k$ 有界，且

$$
\sum_{k=0}^\infty\|d_{k+1}\|^2\le\frac{E_0(x_*)}{1-2\theta}.
$$

所以 $d_k,u_k,r_k\to0$。在有限维空间中存在聚点 $\bar x$，取子列 $x_{k_j}\to\bar x$（$k_j\ge1$）。由 $a_{k_j}=r_{k_j}-B(x_{k_j})\to-B(\bar x)$，以及凸次梯度的闭图性，得 $-B(\bar x)\in\partial f(\bar x)$，故 $\bar x\in\mathcal Z$。闭图性也可从近端算子的连续性看出：$a_{k_j}\in\partial f(x_{k_j})$ 等价于 $x_{k_j}=\operatorname{prox}_{f}(x_{k_j}+a_{k_j})$，取极限即得。

下降不等式可对任意解使用，尤其对 $\bar x$。由于沿子列 $d_{k_j},u_{k_j}\to0$，有 $E_{k_j}(\bar x)\to0$。非负单调势函数整体趋零，再由其下界知 $x_k\to\bar x$。这里没有要求解唯一。

另外，令 $Q=E_0(x_*)/(1-2\theta)$。对 $k=0,\ldots,N-1$，利用残差界及平方不等式，

$$
\sum_{k=0}^{N-1}\|r_{k+1}\|^2\le
2[(\gamma^{-1}+L)^2+L^2]Q+2L^2\|d_0\|^2.
$$

故在前 $N$ 个输出中，至少一个真实残差的范数不超过右侧常数除以 $N$ 的平方根。该上界是最小残差证书，不是无条件的末次迭代同阶界；实际执行时可按已算出的残差选择最小者。

## 89.4 强单调时的线性收敛

若复合算子 $\partial f+B$ 是 $\mu$-强单调，$\mu>0$，即其图上任意两点满足单调内积至少 $\mu$ 倍自变量距离平方，则解唯一。前述证明的第一步可加强为

$$
\langle r_{k+1},x_{k+1}-x_*\rangle\ge\mu\|x_{k+1}-x_*\|^2.
$$

因此势函数下降式加强成

$$
E_{k+1}(x_*)+(1-2\theta)\|d_{k+1}\|^2+
2\gamma\mu\|x_{k+1}-x_*\|^2\le E_k(x_*).
$$

记 $\rho=\min\{(1-2\theta)/(2\theta),\,2\gamma\mu/(1+\theta)\}>0$。由势函数上界，

$$
(1+\rho)E_{k+1}(x_*)\le E_k(x_*),\qquad
\|x_k-x_*\|^2\le\frac{E_0(x_*)}{1-\theta}(1+\rho)^{-k}.
$$

该速率只需整个复合算子强单调，不要求 $B$ 自身强单调。解的后验距离证书也由强单调性直接得到：$\mu\|x_{k+1}-x_*\|\le\|r_{k+1}\|$（相等点情形自动成立，否则由 Cauchy–Schwarz 除以距离）。下一章进一步研究不精确近端及映射评价下的残差预算，以及基于同一势函数的遍历差。

## 习题

<div data-mb-exercise="ch89-ex01">

对 $f=0,B(x)=Lx$ 的一维情形写出 FRB 的二阶线性递推并分析两个特征根，求其对所有初始值收敛到零的精确步长条件。对比正文的充分条件。

</div>
<div data-mb-exercise="ch89-ex02">

证明势函数的上下界，解释为什么 $E_k(z)$ 的交叉项不能简单删去而仍直接沿用正文的下降证明。

</div>
<div data-mb-exercise="ch89-ex03">

详细核对包含残差向量的归属与前 $N$ 步平方和界。若初始化 $x_{-1}=x_0$，简化该有限步证书。

</div>
<div data-mb-exercise="ch89-ex04">

当 $f$ 为 $\mu$-强凸函数而 $B$ 只有单调性时，证明 $\partial f+B$ 强单调，并导出由残差给出的后验解距离证书。

</div>
<div data-mb-exercise="ch89-ex05">

在 $L=2,\mu=1,\gamma=1/8$ 时明确计算 $\theta,\rho$ 及正文保证的距离平方收敛因子。若 $x_{-1}=x_0$ 且初始距离为3，写出第 $k$ 轮距离的显式上界。

</div>

[本章习题解答](SOLUTIONS.md#第八十九章)
