# 第十三章　近端更新只算到近似值，哪一项还能当成解的证书

若把点不断送入单调算子的预解算子，上一章的锚定法会找到离参考点最近的零点。但程序给出的“前后只差一点”究竟是在说哪个点满足包含式？若每个近端子问题都只算个近似解，小误差会不会积成一个与锚点无关的偏移？下面分别回答残差属于哪里、哪些误差能累加，以及什么情况下仍可把一个向量写进证书。

## 13.1 检验的是做完近端一步之后的点

设 $A$ 为 Hilbert 空间上的极大单调算子，零点集 $Z=\{z:0\in Az\}$ 非空，$\lambda>0$。第二、四章的结论给出 $J=(I+\lambda A)^{-1}$ 是全空间上定义的坚实非扩张映射，且其固定点正好是 $Z$。将上一章的 $T$ 取为 $J$，令 $p=P_Zu$、$R=\|u-p\|$。

**命题 13.1（两点和一份包含式证书）。** 对精确的锚定迭代，$x_n\to p$ 且 $y_n=Jx_n\to p$，并可构造
$$
v_n=\frac{x_n-y_n}{\lambda}\in A(y_n),\qquad
\|v_n\|\le \frac{8R}{\lambda(n+2)} .
\tag{13.1}
$$

**证明。** 按预解算子的定义，$x_n\in y_n+\lambda A(y_n)$，这就是第一个包含。由上一章定理，$x_n\to p$；$Jp=p$ 且非扩张，故 $y_n\to p$。将 $\|x_n-Jx_n\|$ 的逐点界 (12.2) 除以 $\lambda$，即得第二式。注意证书中的 $A$ 取值点是 $y_n$，不是送进预解算子以前的 $x_n$。

**例题 13.2（迭代点可能尚在可行域外）。** 设 $A=N_{[0,\infty)}$，是闭半轴的正规锥：在内点为 $\{0\}$，在零为 $(-\infty,0]$，半轴外为空。以 $u=-1$ 为锚点时，$J=P_{[0,\infty)}$。上一章的投影例给 $x_{n+1}=-\alpha_n<0$，$y_n=0$，故证书 $v_n=x_n/\lambda$ 的确属于 $A(0)$。若误写成 $v_n\in A(x_n)$，右端在每轮都为空；再小的残差也不能让一个域外点变成可行点。

## 13.2 有光滑项时，证书要补上梯度的变化

设 $f:H\to\mathbb R$ 凸且梯度以 $L>0$ 为 Lipschitz 常数，$g$ 为闭适当凸函数，并假定 $\Phi=f+g$ 有最小点。用
$$
T x=\operatorname{prox}_{\lambda g}(x-\lambda\nabla f(x)),\qquad 0<\lambda\le 2/L .
$$
第五章的梯度余强单调界给出 $I-\lambda\nabla f$ 非扩张：展开两点更新差的平方，新增项至多 $-(2\lambda/L-\lambda^2)\|\nabla f(x)-\nabla f(z)\|^2$，非正。近端算子也非扩张，所以复合仍非扩张，且由近端最优条件，它的固定点正好是 $\Phi$ 的最小点。

**命题 13.3（近端梯度的逐点证书）。** 对 (12.1) 使用上述 $T$，令 $y_n=Tx_n$。则
$$
v_n=\frac{x_n-y_n}{\lambda}+\nabla f(y_n)-\nabla f(x_n)\in\partial\Phi(y_n),\qquad
\|v_n\|\le(1/\lambda+L)\frac{8R}{n+2}.
\tag{13.2}
$$
若 $p$ 是锚点到最小点集的投影，则 $0\le\Phi(y_n)-\Phi(p)\le 8(1/\lambda+L)R^2/(n+2)$。

**证明。** 近端最优条件只直接给 $(x_n-y_n)/\lambda-\nabla f(x_n)\in\partial g(y_n)$。与 $f$ 在 $y_n$ 的梯度下界相加，得到 (13.2) 的包含；对同一个 $y_n$ 才能把两个仿射下界相加。两个梯度之差应用 Lipschitz 界，再用 (12.2)，得到范数上界。由次梯度不等式，$\Phi(y_n)-\Phi(p)\le\langle v_n,y_n-p\rangle$；非扩张性给 $\|y_n-p\|\le\|x_n-p\|\le R$，代入即得目标差界。一般情况下，仅将 $(x_n-y_n)/\lambda$ 叫作次梯度并不对。

## 13.3 子问题误差会在锚定权重下积多少

现在允许程序给出的近端或固定点更新有误差。设从同一个 $u$ 开始，近似序列为
$$
\widetilde x_{n+1}=\alpha_n u+(1-\alpha_n)(T\widetilde x_n+e_n),
\qquad \|e_n\|\le\epsilon_n .
$$
这里 $\epsilon_n$ 是一次映射值的范数误差，不是未经转换的内部目标误差；同样重要的是，有这个上界并不说明 $\widetilde y_n=T\widetilde x_n+e_n$ 本身满足任何指定包含式。

**定理 13.4（锚定步的加权误差预算）。** 令 $b_n=\|\widetilde x_n-x_n\|$，其中 $x_n$ 是从 $u$ 出发的理想迭代，则
$$
b_{n+1}\le\frac{\sum_{j=0}^n j(j+1)\epsilon_j}{(n+1)(n+2)}.
\tag{13.3}
$$
若 $\epsilon_n=o(1/(n+1))$，则 $\widetilde x_n$ 仍强收敛到 $P_Cu$；若 $\epsilon_n\le C_0/(n+1)^2$，则 $b_n=O(1/n)$，且 $\|\widetilde x_n-T\widetilde x_n\|=O(1/n)$。

**证明。** 相减后用非扩张性，得 $b_{n+1}\le n(b_n+\epsilon_n)/(n+2)$；乘 $(n+1)(n+2)$ 后逐轮求和，并用 $b_0=0$，即为 (13.3)。当 $(n+1)\epsilon_n\to0$ 时，给定 $\zeta>0$，足够晚的每项有 $j(j+1)\epsilon_j\le\zeta j$；有限前缀除以二次增大的分母趋零，尾部的上极限不超过 $\zeta/2$，令 $\zeta\downarrow0$ 得 $b_n\to0$。若 $\epsilon_j\le C_0/(j+1)^2$，分子至多 $C_0 n$，得到 $b_n=O(1/n)$。最后
$$
\|\widetilde x_n-T\widetilde x_n\|
\le 2b_n+\|x_n-Tx_n\|
$$
由两次三角不等式和非扩张性得出，结合 (12.2) 即可。

若只拿到 $\widetilde y_n$，可以用下面的界对照真固定点残差：
$$
\big|\,\|\widetilde x_n-\widetilde y_n\|-\|\widetilde x_n-T\widetilde x_n\|\,\big|\le\epsilon_n .
$$
若还想提交 (13.1) 或 (13.2) 这种**在报告点上的**包含式证书，需要让子问题求解器另给一个可验证的算子值或次梯度，再核对它。只靠 “离精确值不超过 $\epsilon_n$” 无法推导包含式，因为一个任意小的扰动就可能把报告点推到定义域之外。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 对 $A=\partial|x|$、$\lambda>0$，由包含式解出 $y=J_{\lambda A}x$，求 $v=(x-y)/\lambda$ 的取值和 $\|x-y\|$。接着说明无论锚点是哪一个实数，精确锚定迭代选出哪个零点。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 仍用 $A=N_{[0,\infty)}$。固定 $x=-1$，令报告的近似点为 $\widetilde y=-\epsilon$，其中 $\epsilon>0$ 任意小。说明范数误差可以任意小，而该点的包含式证书仍不存在。要写出一份精确证书，至少可以报告哪两个量？

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 取 $f(x)=(x+1)^2/2$、$g$ 为 $[0,\infty)$ 的指标函数，$\lambda=1/2$。在 $x=2$ 做一次近端梯度，求 $y$、$(x-y)/\lambda$ 及 (13.2) 的真实次梯度证书，并用证书估计 $\Phi(y)-\min\Phi$。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 取 $T=I$、$u=0$，误差为 $e_n=C_0v/(n+1)$，其中 $v$ 是固定单位向量。算出 $\widetilde x_{n+1}$ 的精确公式；说明误差为 $O(1/n)$ 时为什么还不能保证选择了与锚点最近的固定点。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 若 $\epsilon_j\le C_0/(j+1)^{1+\beta}$，$\beta>0$，据 (13.3) 分别对 $0<\beta<2,\beta=2,\beta>2$ 估计 $b_n$ 的阶。在哪些 $\beta$ 下，定理 13.4 的证明还能保住真实固定点残差的 $O(1/n)$？

</div>
