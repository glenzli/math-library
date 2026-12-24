# 第一百零二章 BFGS 的 Wolfe 条件、迹行列式势函数与全局线性率

上一章说明了 BFGS 的正定性及二次问题中的精确有限终止，但一般凸函数的 Hessian 不再固定，旧割线信息可能逐渐失效。为了不把有限终止性质误用于一般目标，本章给出不同的全局论证：用 Wolfe 线搜索保证步长下降和正曲率，再用矩阵迹及行列式的联合势函数控制搜索方向质量。即使无法给每一步的近似 Hessian 建立统一的谱界，也可以控制若干步的累计下降，并在全局强凸条件下得到明确的目标误差线性上界。

## 102.1 Wolfe 线搜索与下降预算

设 $f\in C^2(\mathbb R^d)$ 满足 $mI\preceq\nabla^2 f(x)\preceq LI$ 对所有 $x$，其中 $0<m\le L<\infty$。由强凸性和二次下界，$f$ 强制趋于无穷并有唯一极小点 $x_*$，$f_*=f(x_*)$。在 BFGS 第 $k$ 步，取 $B_k\succ0$、$g_k\ne0$、$p_k=-B_k^{-1}g_k$，选 $0<c_1<c_2<1$，要求
$$
f(x_k+\alpha_kp_k)\le f(x_k)+c_1\alpha_k g_k^Tp_k,
\qquad
\nabla f(x_k+\alpha_kp_k)^Tp_k\ge c_2 g_k^Tp_k.
$$
第一式称 Armijo 充分下降，第二式为弱 Wolfe 曲率条件。对当前下降方向，令 $\varphi(t)=f(x_k+tp_k)$，则 $\varphi'(0)<0$、$\varphi''(t)\ge m\|p_k\|^2>0$，故 $\varphi'$ 严格增长并最终为正。存在唯一 $\alpha>0$ 使 $\varphi'(\alpha)=c_2\varphi'(0)$；对于 $0\le t\le\alpha$，有 $\varphi'(t)\le c_2\varphi'(0)<c_1\varphi'(0)$。积分后 Armijo 同样成立。所以这样的步长确实存在，本章只要求每步选到某个满足两条件的步长，不限定具体搜索实现。

记 $s_k=\alpha_kp_k$，$y_k=g_{k+1}-g_k$，则 Hessian 路径积分给
$$
y_k=\mathcal A_k s_k,\qquad \mathcal A_k=\int_0^1\nabla^2 f(x_k+t s_k)dt,
\qquad mI\preceq \mathcal A_k\preceq LI.
$$
故 $s_k^Ty_k\ge m\|s_k\|^2>0$。同时由 $\mathcal A_k^2\preceq L\mathcal A_k$，
$$
\|y_k\|^2\le Ls_k^Ty_k .
$$
每步保正定并具这两个曲率界是后续矩阵势函数估计的全部 Hessian 输入。

定义下降角的余弦
$$
\gamma_k=\frac{-g_k^Tp_k}{\|g_k\|\|p_k\|}\in(0,1].
$$
曲率条件与 Lipschitz 梯度给 $(1-c_2)(-g_k^Tp_k)\le(g_{k+1}-g_k)^Tp_k\le L\alpha_k\|p_k\|^2$。由此得到 $\alpha_k\ge(1-c_2)(-g_k^Tp_k)/(L\|p_k\|^2)$，代入 Armijo，
$$
f(x_k)-f(x_{k+1})\ge\frac{c_1(1-c_2)}{L}\|g_k\|^2\gamma_k^2 .
$$
若每步角度都有统一正下界，此式即可直接给线性率。但 BFGS 更新的近似矩阵未必自然提供这样简单的逐步下界；下面控制长期的角度质量。

## 102.2 无量纲势函数与角度累计预算

令 $\widetilde B_k=B_k/m$、$\kappa=L/m\ge1$，定义
$$
\Psi_k=\operatorname{tr}(\widetilde B_k)-\log\det(\widetilde B_k)-d.
$$
$\Psi_k\ge0$，因为对每个正特征值 $t$ 有 $t-\log t-1\ge0$。这个归一化使真实 Hessian 的最小曲率为一。记当前步的正数
$$
a_k=\frac{\|\widetilde B_k s_k\|^2}{s_k^T\widetilde B_k s_k},\quad
q_k=\frac{s_k^T\widetilde B_k s_k}{\|s_k\|^2},\quad
r_k=\frac{y_k^Ts_k}{m\|s_k\|^2}\ge1 .
$$
由于 $\widetilde B_k s_k=-\alpha_k g_k/m$，角度满足
$$
\gamma_k^2=\frac{(s_k^T\widetilde B_k s_k)^2}{\|s_k\|^2\|\widetilde B_k s_k\|^2}
=\frac{q_k}{a_k}.
$$
第101章的迹与行列式比给
$$
\begin{aligned}
\Psi_{k+1}-\Psi_k
&=-a_k+\frac{\|y_k\|^2}{m\,y_k^Ts_k}
-\log(r_k/q_k)\\
&\le -a_k+\kappa+\log q_k
=\kappa+\log\gamma_k^2-a_k+\log a_k\\
&\le\kappa-1+\log\gamma_k^2 .
\end{aligned}
$$
其中使用曲率上界、$r_k\ge1$、以及 $\log a\le a-1$。求和后利用 $\Psi_N\ge0$，得到
$$
\boxed{\sum_{k=0}^{N-1}(-\log\gamma_k^2)\le\Psi_0+N(\kappa-1).}
$$
只要算法尚未到达解就适用此预算；若提前到达解，后续没有必要定义新的搜索角度。它说明长期偏离梯度方向的代价受控，而不是说每一步都必有同样大的余弦下界。由几何平均不超过算术平均，
$$
\frac1N\sum_{k=0}^{N-1}\gamma_k^2
\ge \exp\left(-\frac{\Psi_0}{N}-(\kappa-1)\right).
$$
这给出一个虽可能很保守、但严格正的平均下降角度平方。

## 102.3 目标误差与距离的全局线性上界

强凸性在任意 $x$ 给
$$
f(x_*)\ge f(x)+g(x)^T(x_*-x)+\frac m2\|x_*-x\|^2
\ge f(x)-\frac{\|g(x)\|^2}{2m}.
$$
所以 $\|g(x)\|^2\ge2m(f(x)-f_*)$。记 $\Delta_k=f(x_k)-f_*\ge0$，$\sigma=2mc_1(1-c_2)/L\in(0,1)$（由 $0<c_1<c_2<1$ 及 $m\le L$ 可见不超过 $1/2$）。第一节的下降预算给
$$
\Delta_{k+1}\le(1-\sigma\gamma_k^2)\Delta_k .
$$
连乘并用 $1-t\le e^{-t}$，再套入第二节的算术平均下界，得到
$$
\boxed{\Delta_N\le\Delta_0\exp\left[-\sigma N
   \exp\left(-\frac{\Psi_0}{N}-(\kappa-1)\right)\right] .}
$$
对所有未提前终止的 $N\ge1$ 成立；提前终止者 $\Delta_N=0$ 已满足结论（将迭代点保持在解处）。因为 $\Psi_0/N\le\Psi_0$，一个更简单的全局线性上界为
$$
\Delta_N\le\Delta_0 e^{-cN},\qquad c=\sigma e^{-\Psi_0-(\kappa-1)}>0.
$$
由强凸二次下界 $m\|x_k-x_*\|^2/2\le\Delta_k$，距离以 $e^{-cN/2}$ 上界衰减。因此全序列收敛到唯一解。这里的常数不是优化后的复杂度，尤其大条件数时 $e^{-(\kappa-1)}$ 很小；它的意义是由可明示的全局曲率假设和 BFGS 代数不变量，给出一个无需额外假设矩阵谱一致受控的严格收敛证明。没有同时证明超线性或其它更精细局部收敛率。

## 102.4 二次型检查与终止证书的区别

若 $f$ 为正定二次函数，精确线搜索满足曲率条件，因为新梯度与方向正交；Armijo 还要求 $c_1\le1/2$。事实上精确二次下降恰为 $-\alpha g^Tp/2$，比较 Armijo 即得这个参数限制。在第101章中不需要 Wolfe 参数，直接证明了精确线搜索下有限终止；本章允许不精确的满足 Wolfe 的步长，证明的是全局线性上界而非有限终止。强凸 Hessian 下可直接给可计算的事后误差
$$
f(x_k)-f_*\le\frac{\|g_k\|^2}{2m},\qquad
\|x_k-x_*\|\le\frac{\|g_k\|}{m}.
$$
第一式已经推导；第二式由 $\langle g_k-\nabla f(x_*),x_k-x_*\rangle\ge m\|x_k-x_*\|^2$ 和 Cauchy–Schwarz 得到。若需目标误差不超过 $\varepsilon$，检查 $\|g_k\|\le\sqrt{2m\varepsilon}$ 足够。这些终止证书需要可靠的 $m$ 与梯度评价，并不声称浮点梯度误差自动满足此界。

## 习题

<div data-mb-exercise="ch102-ex01">

证明在全局强凸 Hessian 条件下 Wolfe 步长存在，并导出曲率上界 $\|y_k\|^2\le Ls_k^Ty_k$ 及角度下降预算。

</div>
<div data-mb-exercise="ch102-ex02">

用第101章迹与行列式身份，严格推导无量纲势函数的单步不等式。

</div>
<div data-mb-exercise="ch102-ex03">

从势函数和算术几何平均证明平均角度平方的明确下界，再推导目标误差和距离的全局线性上界。

</div>
<div data-mb-exercise="ch102-ex04">

说明正定二次型的精确线搜索对任意 $0<c_1<c_2<1$ 不一定满足 Armijo，给出准确的 $c_1$ 条件，并解释它与有限步结论的关系。

</div>
<div data-mb-exercise="ch102-ex05">

证明梯度的目标误差与距离事后证书。若已知 $m=2$、$\|g_k\|=10^{-3}$，分别给出明确的数值上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百零二章)
